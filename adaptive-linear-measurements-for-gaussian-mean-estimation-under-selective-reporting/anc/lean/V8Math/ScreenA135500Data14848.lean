import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows14848_14880 : List CellEndpoint := [
  ⟨3117209,3439187⟩,
  ⟨3117167,3439150⟩,
  ⟨3117125,3439114⟩,
  ⟨3117083,3439077⟩,
  ⟨3117041,3439041⟩,
  ⟨3116999,3439005⟩,
  ⟨3116957,3438968⟩,
  ⟨3116915,3438932⟩,
  ⟨3116873,3438895⟩,
  ⟨3116831,3438859⟩,
  ⟨3116789,3438822⟩,
  ⟨3116746,3438786⟩,
  ⟨3116704,3438749⟩,
  ⟨3116662,3438713⟩,
  ⟨3116620,3438677⟩,
  ⟨3116578,3438640⟩,
  ⟨3116536,3438604⟩,
  ⟨3116494,3438567⟩,
  ⟨3116452,3438531⟩,
  ⟨3116410,3438494⟩,
  ⟨3116368,3438458⟩,
  ⟨3116326,3438422⟩,
  ⟨3116284,3438385⟩,
  ⟨3116242,3438349⟩,
  ⟨3116200,3438312⟩,
  ⟨3116158,3438276⟩,
  ⟨3116116,3438240⟩,
  ⟨3116074,3438203⟩,
  ⟨3116032,3438167⟩,
  ⟨3115990,3438130⟩,
  ⟨3115948,3438094⟩,
  ⟨3115906,3438057⟩
]

theorem screenA135500Block14848_14880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14848 screenA135500Boundary14880 screenA135500Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14848 screenA135500Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14880_14912 : List CellEndpoint := [
  ⟨3115864,3438021⟩,
  ⟨3115822,3437985⟩,
  ⟨3115780,3437948⟩,
  ⟨3115738,3437912⟩,
  ⟨3115696,3437876⟩,
  ⟨3115654,3437839⟩,
  ⟨3115612,3437803⟩,
  ⟨3115570,3437766⟩,
  ⟨3115528,3437730⟩,
  ⟨3115486,3437694⟩,
  ⟨3115444,3437657⟩,
  ⟨3115402,3437621⟩,
  ⟨3115360,3437584⟩,
  ⟨3115318,3437548⟩,
  ⟨3115276,3437512⟩,
  ⟨3115234,3437475⟩,
  ⟨3115192,3437439⟩,
  ⟨3115150,3437403⟩,
  ⟨3115108,3437366⟩,
  ⟨3115066,3437330⟩,
  ⟨3115024,3437294⟩,
  ⟨3114982,3437257⟩,
  ⟨3114940,3437221⟩,
  ⟨3114898,3437185⟩,
  ⟨3114856,3437148⟩,
  ⟨3114814,3437112⟩,
  ⟨3114772,3437076⟩,
  ⟨3114730,3437039⟩,
  ⟨3114688,3437003⟩,
  ⟨3114646,3436967⟩,
  ⟨3114604,3436930⟩,
  ⟨3114562,3436894⟩
]

theorem screenA135500Block14880_14912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14880 screenA135500Boundary14912 screenA135500Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14880 screenA135500Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14912_14944 : List CellEndpoint := [
  ⟨3114520,3436858⟩,
  ⟨3114478,3436821⟩,
  ⟨3114436,3436785⟩,
  ⟨3114394,3436749⟩,
  ⟨3114352,3436712⟩,
  ⟨3114310,3436676⟩,
  ⟨3114268,3436640⟩,
  ⟨3114226,3436603⟩,
  ⟨3114184,3436567⟩,
  ⟨3114142,3436531⟩,
  ⟨3114101,3436494⟩,
  ⟨3114059,3436458⟩,
  ⟨3114017,3436422⟩,
  ⟨3113975,3436385⟩,
  ⟨3113933,3436349⟩,
  ⟨3113891,3436313⟩,
  ⟨3113849,3436277⟩,
  ⟨3113807,3436240⟩,
  ⟨3113765,3436204⟩,
  ⟨3113723,3436168⟩,
  ⟨3113681,3436131⟩,
  ⟨3113639,3436095⟩,
  ⟨3113597,3436059⟩,
  ⟨3113556,3436023⟩,
  ⟨3113514,3435986⟩,
  ⟨3113472,3435950⟩,
  ⟨3113430,3435914⟩,
  ⟨3113388,3435877⟩,
  ⟨3113346,3435841⟩,
  ⟨3113304,3435805⟩,
  ⟨3113262,3435769⟩,
  ⟨3113220,3435732⟩
]

theorem screenA135500Block14912_14944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14912 screenA135500Boundary14944 screenA135500Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14912 screenA135500Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14944_14976 : List CellEndpoint := [
  ⟨3113179,3435696⟩,
  ⟨3113137,3435660⟩,
  ⟨3113095,3435624⟩,
  ⟨3113053,3435587⟩,
  ⟨3113011,3435551⟩,
  ⟨3112969,3435515⟩,
  ⟨3112927,3435479⟩,
  ⟨3112885,3435442⟩,
  ⟨3112843,3435406⟩,
  ⟨3112802,3435370⟩,
  ⟨3112760,3435334⟩,
  ⟨3112718,3435297⟩,
  ⟨3112676,3435261⟩,
  ⟨3112634,3435225⟩,
  ⟨3112592,3435189⟩,
  ⟨3112550,3435152⟩,
  ⟨3112509,3435116⟩,
  ⟨3112467,3435080⟩,
  ⟨3112425,3435044⟩,
  ⟨3112383,3435007⟩,
  ⟨3112341,3434971⟩,
  ⟨3112299,3434935⟩,
  ⟨3112257,3434899⟩,
  ⟨3112216,3434863⟩,
  ⟨3112174,3434826⟩,
  ⟨3112132,3434790⟩,
  ⟨3112090,3434754⟩,
  ⟨3112048,3434718⟩,
  ⟨3112006,3434682⟩,
  ⟨3111965,3434645⟩,
  ⟨3111923,3434609⟩,
  ⟨3111881,3434573⟩
]

theorem screenA135500Block14944_14976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14944 screenA135500Boundary14976 screenA135500Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14944 screenA135500Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14976_15008 : List CellEndpoint := [
  ⟨3111839,3434537⟩,
  ⟨3111797,3434501⟩,
  ⟨3111755,3434464⟩,
  ⟨3111714,3434428⟩,
  ⟨3111672,3434392⟩,
  ⟨3111630,3434356⟩,
  ⟨3111588,3434320⟩,
  ⟨3111546,3434283⟩,
  ⟨3111505,3434247⟩,
  ⟨3111463,3434211⟩,
  ⟨3111421,3434175⟩,
  ⟨3111379,3434139⟩,
  ⟨3111337,3434103⟩,
  ⟨3111295,3434066⟩,
  ⟨3111254,3434030⟩,
  ⟨3111212,3433994⟩,
  ⟨3111170,3433958⟩,
  ⟨3111128,3433922⟩,
  ⟨3111087,3433886⟩,
  ⟨3111045,3433849⟩,
  ⟨3111003,3433813⟩,
  ⟨3110961,3433777⟩,
  ⟨3110919,3433741⟩,
  ⟨3110878,3433705⟩,
  ⟨3110836,3433669⟩,
  ⟨3110794,3433633⟩,
  ⟨3110752,3433596⟩,
  ⟨3110710,3433560⟩,
  ⟨3110669,3433524⟩,
  ⟨3110627,3433488⟩,
  ⟨3110585,3433452⟩,
  ⟨3110543,3433416⟩
]

theorem screenA135500Block14976_15008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14976 screenA135500Boundary15008 screenA135500Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14976 screenA135500Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15008_15040 : List CellEndpoint := [
  ⟨3110502,3433380⟩,
  ⟨3110460,3433343⟩,
  ⟨3110418,3433307⟩,
  ⟨3110376,3433271⟩,
  ⟨3110335,3433235⟩,
  ⟨3110293,3433199⟩,
  ⟨3110251,3433163⟩,
  ⟨3110209,3433127⟩,
  ⟨3110168,3433091⟩,
  ⟨3110126,3433055⟩,
  ⟨3110084,3433018⟩,
  ⟨3110042,3432982⟩,
  ⟨3110001,3432946⟩,
  ⟨3109959,3432910⟩,
  ⟨3109917,3432874⟩,
  ⟨3109875,3432838⟩,
  ⟨3109834,3432802⟩,
  ⟨3109792,3432766⟩,
  ⟨3109750,3432730⟩,
  ⟨3109709,3432694⟩,
  ⟨3109667,3432657⟩,
  ⟨3109625,3432621⟩,
  ⟨3109583,3432585⟩,
  ⟨3109542,3432549⟩,
  ⟨3109500,3432513⟩,
  ⟨3109458,3432477⟩,
  ⟨3109417,3432441⟩,
  ⟨3109375,3432405⟩,
  ⟨3109333,3432369⟩,
  ⟨3109291,3432333⟩,
  ⟨3109250,3432297⟩,
  ⟨3109208,3432261⟩
]

theorem screenA135500Block15008_15040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15008 screenA135500Boundary15040 screenA135500Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15008 screenA135500Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15040_15072 : List CellEndpoint := [
  ⟨3109166,3432225⟩,
  ⟨3109125,3432189⟩,
  ⟨3109083,3432152⟩,
  ⟨3109041,3432116⟩,
  ⟨3109000,3432080⟩,
  ⟨3108958,3432044⟩,
  ⟨3108916,3432008⟩,
  ⟨3108875,3431972⟩,
  ⟨3108833,3431936⟩,
  ⟨3108791,3431900⟩,
  ⟨3108750,3431864⟩,
  ⟨3108708,3431828⟩,
  ⟨3108666,3431792⟩,
  ⟨3108624,3431756⟩,
  ⟨3108583,3431720⟩,
  ⟨3108541,3431684⟩,
  ⟨3108499,3431648⟩,
  ⟨3108458,3431612⟩,
  ⟨3108416,3431576⟩,
  ⟨3108374,3431540⟩,
  ⟨3108333,3431504⟩,
  ⟨3108291,3431468⟩,
  ⟨3108249,3431432⟩,
  ⟨3108208,3431396⟩,
  ⟨3108166,3431360⟩,
  ⟨3108125,3431324⟩,
  ⟨3108083,3431288⟩,
  ⟨3108041,3431252⟩,
  ⟨3108000,3431216⟩,
  ⟨3107958,3431180⟩,
  ⟨3107916,3431144⟩,
  ⟨3107875,3431108⟩
]

theorem screenA135500Block15040_15072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15040 screenA135500Boundary15072 screenA135500Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15040 screenA135500Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15072_15104 : List CellEndpoint := [
  ⟨3107833,3431072⟩,
  ⟨3107791,3431036⟩,
  ⟨3107750,3431000⟩,
  ⟨3107708,3430964⟩,
  ⟨3107666,3430928⟩,
  ⟨3107625,3430892⟩,
  ⟨3107583,3430856⟩,
  ⟨3107542,3430820⟩,
  ⟨3107500,3430784⟩,
  ⟨3107458,3430748⟩,
  ⟨3107417,3430712⟩,
  ⟨3107375,3430676⟩,
  ⟨3107334,3430640⟩,
  ⟨3107292,3430604⟩,
  ⟨3107250,3430568⟩,
  ⟨3107209,3430532⟩,
  ⟨3107167,3430496⟩,
  ⟨3107125,3430460⟩,
  ⟨3107084,3430424⟩,
  ⟨3107042,3430388⟩,
  ⟨3107001,3430352⟩,
  ⟨3106959,3430316⟩,
  ⟨3106918,3430280⟩,
  ⟨3106876,3430244⟩,
  ⟨3106834,3430208⟩,
  ⟨3106793,3430172⟩,
  ⟨3106751,3430136⟩,
  ⟨3106710,3430101⟩,
  ⟨3106668,3430065⟩,
  ⟨3106626,3430029⟩,
  ⟨3106585,3429993⟩,
  ⟨3106543,3429957⟩
]

theorem screenA135500Block15072_15104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15072 screenA135500Boundary15104 screenA135500Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15072 screenA135500Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15104_15136 : List CellEndpoint := [
  ⟨3106502,3429921⟩,
  ⟨3106460,3429885⟩,
  ⟨3106419,3429849⟩,
  ⟨3106377,3429813⟩,
  ⟨3106335,3429777⟩,
  ⟨3106294,3429741⟩,
  ⟨3106252,3429705⟩,
  ⟨3106211,3429669⟩,
  ⟨3106169,3429633⟩,
  ⟨3106128,3429598⟩,
  ⟨3106086,3429562⟩,
  ⟨3106044,3429526⟩,
  ⟨3106003,3429490⟩,
  ⟨3105961,3429454⟩,
  ⟨3105920,3429418⟩,
  ⟨3105878,3429382⟩,
  ⟨3105837,3429346⟩,
  ⟨3105795,3429310⟩,
  ⟨3105754,3429274⟩,
  ⟨3105712,3429239⟩,
  ⟨3105671,3429203⟩,
  ⟨3105629,3429167⟩,
  ⟨3105588,3429131⟩,
  ⟨3105546,3429095⟩,
  ⟨3105504,3429059⟩,
  ⟨3105463,3429023⟩,
  ⟨3105421,3428987⟩,
  ⟨3105380,3428951⟩,
  ⟨3105338,3428916⟩,
  ⟨3105297,3428880⟩,
  ⟨3105255,3428844⟩,
  ⟨3105214,3428808⟩
]

theorem screenA135500Block15104_15136 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15104 screenA135500Boundary15136 screenA135500Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15104 screenA135500Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15136_15168 : List CellEndpoint := [
  ⟨3105172,3428772⟩,
  ⟨3105131,3428736⟩,
  ⟨3105089,3428700⟩,
  ⟨3105048,3428665⟩,
  ⟨3105006,3428629⟩,
  ⟨3104965,3428593⟩,
  ⟨3104923,3428557⟩,
  ⟨3104882,3428521⟩,
  ⟨3104840,3428485⟩,
  ⟨3104799,3428449⟩,
  ⟨3104757,3428414⟩,
  ⟨3104716,3428378⟩,
  ⟨3104674,3428342⟩,
  ⟨3104633,3428306⟩,
  ⟨3104591,3428270⟩,
  ⟨3104550,3428234⟩,
  ⟨3104508,3428199⟩,
  ⟨3104467,3428163⟩,
  ⟨3104425,3428127⟩,
  ⟨3104384,3428091⟩,
  ⟨3104343,3428055⟩,
  ⟨3104301,3428019⟩,
  ⟨3104260,3427984⟩,
  ⟨3104218,3427948⟩,
  ⟨3104177,3427912⟩,
  ⟨3104135,3427876⟩,
  ⟨3104094,3427840⟩,
  ⟨3104052,3427805⟩,
  ⟨3104011,3427769⟩,
  ⟨3103969,3427733⟩,
  ⟨3103928,3427697⟩,
  ⟨3103886,3427661⟩
]

theorem screenA135500Block15136_15168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15136 screenA135500Boundary15168 screenA135500Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15136 screenA135500Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15168_15200 : List CellEndpoint := [
  ⟨3103845,3427626⟩,
  ⟨3103804,3427590⟩,
  ⟨3103762,3427554⟩,
  ⟨3103721,3427518⟩,
  ⟨3103679,3427482⟩,
  ⟨3103638,3427447⟩,
  ⟨3103596,3427411⟩,
  ⟨3103555,3427375⟩,
  ⟨3103514,3427339⟩,
  ⟨3103472,3427303⟩,
  ⟨3103431,3427268⟩,
  ⟨3103389,3427232⟩,
  ⟨3103348,3427196⟩,
  ⟨3103306,3427160⟩,
  ⟨3103265,3427125⟩,
  ⟨3103224,3427089⟩,
  ⟨3103182,3427053⟩,
  ⟨3103141,3427017⟩,
  ⟨3103099,3426981⟩,
  ⟨3103058,3426946⟩,
  ⟨3103017,3426910⟩,
  ⟨3102975,3426874⟩,
  ⟨3102934,3426838⟩,
  ⟨3102892,3426803⟩,
  ⟨3102851,3426767⟩,
  ⟨3102810,3426731⟩,
  ⟨3102768,3426695⟩,
  ⟨3102727,3426660⟩,
  ⟨3102685,3426624⟩,
  ⟨3102644,3426588⟩,
  ⟨3102603,3426552⟩,
  ⟨3102561,3426517⟩
]

theorem screenA135500Block15168_15200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15168 screenA135500Boundary15200 screenA135500Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15168 screenA135500Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15200_15232 : List CellEndpoint := [
  ⟨3102520,3426481⟩,
  ⟨3102478,3426445⟩,
  ⟨3102437,3426410⟩,
  ⟨3102396,3426374⟩,
  ⟨3102354,3426338⟩,
  ⟨3102313,3426302⟩,
  ⟨3102272,3426267⟩,
  ⟨3102230,3426231⟩,
  ⟨3102189,3426195⟩,
  ⟨3102147,3426159⟩,
  ⟨3102106,3426124⟩,
  ⟨3102065,3426088⟩,
  ⟨3102023,3426052⟩,
  ⟨3101982,3426017⟩,
  ⟨3101941,3425981⟩,
  ⟨3101899,3425945⟩,
  ⟨3101858,3425909⟩,
  ⟨3101817,3425874⟩,
  ⟨3101775,3425838⟩,
  ⟨3101734,3425802⟩,
  ⟨3101693,3425767⟩,
  ⟨3101651,3425731⟩,
  ⟨3101610,3425695⟩,
  ⟨3101569,3425660⟩,
  ⟨3101527,3425624⟩,
  ⟨3101486,3425588⟩,
  ⟨3101445,3425553⟩,
  ⟨3101403,3425517⟩,
  ⟨3101362,3425481⟩,
  ⟨3101321,3425446⟩,
  ⟨3101279,3425410⟩,
  ⟨3101238,3425374⟩
]

theorem screenA135500Block15200_15232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15200 screenA135500Boundary15232 screenA135500Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15200 screenA135500Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15232_15264 : List CellEndpoint := [
  ⟨3101197,3425338⟩,
  ⟨3101155,3425303⟩,
  ⟨3101114,3425267⟩,
  ⟨3101073,3425231⟩,
  ⟨3101031,3425196⟩,
  ⟨3100990,3425160⟩,
  ⟨3100949,3425125⟩,
  ⟨3100907,3425089⟩,
  ⟨3100866,3425053⟩,
  ⟨3100825,3425018⟩,
  ⟨3100783,3424982⟩,
  ⟨3100742,3424946⟩,
  ⟨3100701,3424911⟩,
  ⟨3100659,3424875⟩,
  ⟨3100618,3424839⟩,
  ⟨3100577,3424804⟩,
  ⟨3100536,3424768⟩,
  ⟨3100494,3424732⟩,
  ⟨3100453,3424697⟩,
  ⟨3100412,3424661⟩,
  ⟨3100370,3424626⟩,
  ⟨3100329,3424590⟩,
  ⟨3100288,3424554⟩,
  ⟨3100247,3424519⟩,
  ⟨3100205,3424483⟩,
  ⟨3100164,3424447⟩,
  ⟨3100123,3424412⟩,
  ⟨3100081,3424376⟩,
  ⟨3100040,3424341⟩,
  ⟨3099999,3424305⟩,
  ⟨3099958,3424269⟩,
  ⟨3099916,3424234⟩
]

theorem screenA135500Block15232_15264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15232 screenA135500Boundary15264 screenA135500Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15232 screenA135500Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15264_15296 : List CellEndpoint := [
  ⟨3099875,3424198⟩,
  ⟨3099834,3424162⟩,
  ⟨3099793,3424127⟩,
  ⟨3099751,3424091⟩,
  ⟨3099710,3424056⟩,
  ⟨3099669,3424020⟩,
  ⟨3099628,3423984⟩,
  ⟨3099586,3423949⟩,
  ⟨3099545,3423913⟩,
  ⟨3099504,3423878⟩,
  ⟨3099463,3423842⟩,
  ⟨3099421,3423807⟩,
  ⟨3099380,3423771⟩,
  ⟨3099339,3423735⟩,
  ⟨3099298,3423700⟩,
  ⟨3099256,3423664⟩,
  ⟨3099215,3423629⟩,
  ⟨3099174,3423593⟩,
  ⟨3099133,3423558⟩,
  ⟨3099091,3423522⟩,
  ⟨3099050,3423486⟩,
  ⟨3099009,3423451⟩,
  ⟨3098968,3423415⟩,
  ⟨3098927,3423380⟩,
  ⟨3098885,3423344⟩,
  ⟨3098844,3423309⟩,
  ⟨3098803,3423273⟩,
  ⟨3098762,3423237⟩,
  ⟨3098721,3423202⟩,
  ⟨3098679,3423166⟩,
  ⟨3098638,3423131⟩,
  ⟨3098597,3423095⟩
]

theorem screenA135500Block15264_15296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15264 screenA135500Boundary15296 screenA135500Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15264 screenA135500Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15296_15328 : List CellEndpoint := [
  ⟨3098556,3423060⟩,
  ⟨3098514,3423024⟩,
  ⟨3098473,3422989⟩,
  ⟨3098432,3422953⟩,
  ⟨3098391,3422918⟩,
  ⟨3098350,3422882⟩,
  ⟨3098309,3422847⟩,
  ⟨3098267,3422811⟩,
  ⟨3098226,3422775⟩,
  ⟨3098185,3422740⟩,
  ⟨3098144,3422704⟩,
  ⟨3098103,3422669⟩,
  ⟨3098061,3422633⟩,
  ⟨3098020,3422598⟩,
  ⟨3097979,3422562⟩,
  ⟨3097938,3422527⟩,
  ⟨3097897,3422491⟩,
  ⟨3097856,3422456⟩,
  ⟨3097814,3422420⟩,
  ⟨3097773,3422385⟩,
  ⟨3097732,3422349⟩,
  ⟨3097691,3422314⟩,
  ⟨3097650,3422278⟩,
  ⟨3097609,3422243⟩,
  ⟨3097567,3422207⟩,
  ⟨3097526,3422172⟩,
  ⟨3097485,3422136⟩,
  ⟨3097444,3422101⟩,
  ⟨3097403,3422065⟩,
  ⟨3097362,3422030⟩,
  ⟨3097321,3421994⟩,
  ⟨3097279,3421959⟩
]

theorem screenA135500Block15296_15328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15296 screenA135500Boundary15328 screenA135500Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15296 screenA135500Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows15328_15360 : List CellEndpoint := [
  ⟨3097238,3421923⟩,
  ⟨3097197,3421888⟩,
  ⟨3097156,3421852⟩,
  ⟨3097115,3421817⟩,
  ⟨3097074,3421782⟩,
  ⟨3097033,3421746⟩,
  ⟨3096992,3421711⟩,
  ⟨3096950,3421675⟩,
  ⟨3096909,3421640⟩,
  ⟨3096868,3421604⟩,
  ⟨3096827,3421569⟩,
  ⟨3096786,3421533⟩,
  ⟨3096745,3421498⟩,
  ⟨3096704,3421462⟩,
  ⟨3096663,3421427⟩,
  ⟨3096622,3421392⟩,
  ⟨3096580,3421356⟩,
  ⟨3096539,3421321⟩,
  ⟨3096498,3421285⟩,
  ⟨3096457,3421250⟩,
  ⟨3096416,3421214⟩,
  ⟨3096375,3421179⟩,
  ⟨3096334,3421143⟩,
  ⟨3096293,3421108⟩,
  ⟨3096252,3421073⟩,
  ⟨3096211,3421037⟩,
  ⟨3096169,3421002⟩,
  ⟨3096128,3420966⟩,
  ⟨3096087,3420931⟩,
  ⟨3096046,3420895⟩,
  ⟨3096005,3420860⟩,
  ⟨3095964,3420825⟩
]

theorem screenA135500Block15328_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15328 screenA135500Boundary15360 screenA135500Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 15328 screenA135500Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14848_14912 : List CellEndpoint := screenA135500Rows14848_14880++screenA135500Rows14880_14912
theorem screenA135500Block14848_14912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14848 screenA135500Boundary14912 screenA135500Rows14848_14912 :=
  screenA135500Block14848_14880.append screenA135500Block14880_14912

def screenA135500Rows14912_14976 : List CellEndpoint := screenA135500Rows14912_14944++screenA135500Rows14944_14976
theorem screenA135500Block14912_14976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14912 screenA135500Boundary14976 screenA135500Rows14912_14976 :=
  screenA135500Block14912_14944.append screenA135500Block14944_14976

def screenA135500Rows14848_14976 : List CellEndpoint := screenA135500Rows14848_14912++screenA135500Rows14912_14976
theorem screenA135500Block14848_14976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14848 screenA135500Boundary14976 screenA135500Rows14848_14976 :=
  screenA135500Block14848_14912.append screenA135500Block14912_14976

def screenA135500Rows14976_15040 : List CellEndpoint := screenA135500Rows14976_15008++screenA135500Rows15008_15040
theorem screenA135500Block14976_15040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14976 screenA135500Boundary15040 screenA135500Rows14976_15040 :=
  screenA135500Block14976_15008.append screenA135500Block15008_15040

def screenA135500Rows15040_15104 : List CellEndpoint := screenA135500Rows15040_15072++screenA135500Rows15072_15104
theorem screenA135500Block15040_15104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15040 screenA135500Boundary15104 screenA135500Rows15040_15104 :=
  screenA135500Block15040_15072.append screenA135500Block15072_15104

def screenA135500Rows14976_15104 : List CellEndpoint := screenA135500Rows14976_15040++screenA135500Rows15040_15104
theorem screenA135500Block14976_15104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14976 screenA135500Boundary15104 screenA135500Rows14976_15104 :=
  screenA135500Block14976_15040.append screenA135500Block15040_15104

def screenA135500Rows14848_15104 : List CellEndpoint := screenA135500Rows14848_14976++screenA135500Rows14976_15104
theorem screenA135500Block14848_15104 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14848 screenA135500Boundary15104 screenA135500Rows14848_15104 :=
  screenA135500Block14848_14976.append screenA135500Block14976_15104

def screenA135500Rows15104_15168 : List CellEndpoint := screenA135500Rows15104_15136++screenA135500Rows15136_15168
theorem screenA135500Block15104_15168 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15104 screenA135500Boundary15168 screenA135500Rows15104_15168 :=
  screenA135500Block15104_15136.append screenA135500Block15136_15168

def screenA135500Rows15168_15232 : List CellEndpoint := screenA135500Rows15168_15200++screenA135500Rows15200_15232
theorem screenA135500Block15168_15232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15168 screenA135500Boundary15232 screenA135500Rows15168_15232 :=
  screenA135500Block15168_15200.append screenA135500Block15200_15232

def screenA135500Rows15104_15232 : List CellEndpoint := screenA135500Rows15104_15168++screenA135500Rows15168_15232
theorem screenA135500Block15104_15232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15104 screenA135500Boundary15232 screenA135500Rows15104_15232 :=
  screenA135500Block15104_15168.append screenA135500Block15168_15232

def screenA135500Rows15232_15296 : List CellEndpoint := screenA135500Rows15232_15264++screenA135500Rows15264_15296
theorem screenA135500Block15232_15296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15232 screenA135500Boundary15296 screenA135500Rows15232_15296 :=
  screenA135500Block15232_15264.append screenA135500Block15264_15296

def screenA135500Rows15296_15360 : List CellEndpoint := screenA135500Rows15296_15328++screenA135500Rows15328_15360
theorem screenA135500Block15296_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15296 screenA135500Boundary15360 screenA135500Rows15296_15360 :=
  screenA135500Block15296_15328.append screenA135500Block15328_15360

def screenA135500Rows15232_15360 : List CellEndpoint := screenA135500Rows15232_15296++screenA135500Rows15296_15360
theorem screenA135500Block15232_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15232 screenA135500Boundary15360 screenA135500Rows15232_15360 :=
  screenA135500Block15232_15296.append screenA135500Block15296_15360

def screenA135500Rows15104_15360 : List CellEndpoint := screenA135500Rows15104_15232++screenA135500Rows15232_15360
theorem screenA135500Block15104_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary15104 screenA135500Boundary15360 screenA135500Rows15104_15360 :=
  screenA135500Block15104_15232.append screenA135500Block15232_15360

def screenA135500Rows14848_15360 : List CellEndpoint := screenA135500Rows14848_15104++screenA135500Rows15104_15360
theorem screenA135500Block14848_15360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14848 screenA135500Boundary15360 screenA135500Rows14848_15360 :=
  screenA135500Block14848_15104.append screenA135500Block15104_15360

end V8.RealModel.ScreenGrid
