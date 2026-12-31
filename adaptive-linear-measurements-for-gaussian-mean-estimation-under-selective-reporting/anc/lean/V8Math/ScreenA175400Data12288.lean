import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows12288_12320 : List CellEndpoint := [
  ⟨3310580,3611711⟩,
  ⟨3310533,3611668⟩,
  ⟨3310485,3611626⟩,
  ⟨3310438,3611584⟩,
  ⟨3310391,3611542⟩,
  ⟨3310344,3611500⟩,
  ⟨3310297,3611458⟩,
  ⟨3310250,3611415⟩,
  ⟨3310203,3611373⟩,
  ⟨3310155,3611331⟩,
  ⟨3310108,3611289⟩,
  ⟨3310061,3611247⟩,
  ⟨3310014,3611204⟩,
  ⟨3309967,3611162⟩,
  ⟨3309920,3611120⟩,
  ⟨3309873,3611078⟩,
  ⟨3309826,3611036⟩,
  ⟨3309779,3610994⟩,
  ⟨3309732,3610952⟩,
  ⟨3309684,3610909⟩,
  ⟨3309637,3610867⟩,
  ⟨3309590,3610825⟩,
  ⟨3309543,3610783⟩,
  ⟨3309496,3610741⟩,
  ⟨3309449,3610699⟩,
  ⟨3309402,3610657⟩,
  ⟨3309355,3610614⟩,
  ⟨3309308,3610572⟩,
  ⟨3309261,3610530⟩,
  ⟨3309214,3610488⟩,
  ⟨3309167,3610446⟩,
  ⟨3309120,3610404⟩
]

theorem screenA175400Block12288_12320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary12320 screenA175400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12288 screenA175400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12320_12352 : List CellEndpoint := [
  ⟨3309073,3610362⟩,
  ⟨3309026,3610320⟩,
  ⟨3308978,3610278⟩,
  ⟨3308931,3610236⟩,
  ⟨3308884,3610193⟩,
  ⟨3308837,3610151⟩,
  ⟨3308790,3610109⟩,
  ⟨3308743,3610067⟩,
  ⟨3308696,3610025⟩,
  ⟨3308649,3609983⟩,
  ⟨3308602,3609941⟩,
  ⟨3308555,3609899⟩,
  ⟨3308508,3609857⟩,
  ⟨3308461,3609815⟩,
  ⟨3308414,3609773⟩,
  ⟨3308367,3609731⟩,
  ⟨3308320,3609689⟩,
  ⟨3308273,3609646⟩,
  ⟨3308226,3609604⟩,
  ⟨3308179,3609562⟩,
  ⟨3308132,3609520⟩,
  ⟨3308085,3609478⟩,
  ⟨3308038,3609436⟩,
  ⟨3307991,3609394⟩,
  ⟨3307944,3609352⟩,
  ⟨3307897,3609310⟩,
  ⟨3307850,3609268⟩,
  ⟨3307803,3609226⟩,
  ⟨3307756,3609184⟩,
  ⟨3307710,3609142⟩,
  ⟨3307663,3609100⟩,
  ⟨3307616,3609058⟩
]

theorem screenA175400Block12320_12352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12320 screenA175400Boundary12352 screenA175400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12320 screenA175400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12352_12384 : List CellEndpoint := [
  ⟨3307569,3609016⟩,
  ⟨3307522,3608974⟩,
  ⟨3307475,3608932⟩,
  ⟨3307428,3608890⟩,
  ⟨3307381,3608848⟩,
  ⟨3307334,3608806⟩,
  ⟨3307287,3608764⟩,
  ⟨3307240,3608722⟩,
  ⟨3307193,3608680⟩,
  ⟨3307146,3608638⟩,
  ⟨3307099,3608596⟩,
  ⟨3307052,3608554⟩,
  ⟨3307005,3608512⟩,
  ⟨3306959,3608470⟩,
  ⟨3306912,3608428⟩,
  ⟨3306865,3608386⟩,
  ⟨3306818,3608344⟩,
  ⟨3306771,3608302⟩,
  ⟨3306724,3608260⟩,
  ⟨3306677,3608218⟩,
  ⟨3306630,3608176⟩,
  ⟨3306583,3608134⟩,
  ⟨3306537,3608093⟩,
  ⟨3306490,3608051⟩,
  ⟨3306443,3608009⟩,
  ⟨3306396,3607967⟩,
  ⟨3306349,3607925⟩,
  ⟨3306302,3607883⟩,
  ⟨3306255,3607841⟩,
  ⟨3306208,3607799⟩,
  ⟨3306162,3607757⟩,
  ⟨3306115,3607715⟩
]

theorem screenA175400Block12352_12384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12352 screenA175400Boundary12384 screenA175400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12352 screenA175400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12384_12416 : List CellEndpoint := [
  ⟨3306068,3607673⟩,
  ⟨3306021,3607631⟩,
  ⟨3305974,3607589⟩,
  ⟨3305927,3607547⟩,
  ⟨3305880,3607506⟩,
  ⟨3305834,3607464⟩,
  ⟨3305787,3607422⟩,
  ⟨3305740,3607380⟩,
  ⟨3305693,3607338⟩,
  ⟨3305646,3607296⟩,
  ⟨3305599,3607254⟩,
  ⟨3305553,3607212⟩,
  ⟨3305506,3607170⟩,
  ⟨3305459,3607129⟩,
  ⟨3305412,3607087⟩,
  ⟨3305365,3607045⟩,
  ⟨3305318,3607003⟩,
  ⟨3305272,3606961⟩,
  ⟨3305225,3606919⟩,
  ⟨3305178,3606877⟩,
  ⟨3305131,3606836⟩,
  ⟨3305084,3606794⟩,
  ⟨3305038,3606752⟩,
  ⟨3304991,3606710⟩,
  ⟨3304944,3606668⟩,
  ⟨3304897,3606626⟩,
  ⟨3304850,3606584⟩,
  ⟨3304804,3606543⟩,
  ⟨3304757,3606501⟩,
  ⟨3304710,3606459⟩,
  ⟨3304663,3606417⟩,
  ⟨3304617,3606375⟩
]

theorem screenA175400Block12384_12416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12384 screenA175400Boundary12416 screenA175400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12384 screenA175400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12416_12448 : List CellEndpoint := [
  ⟨3304570,3606333⟩,
  ⟨3304523,3606292⟩,
  ⟨3304476,3606250⟩,
  ⟨3304429,3606208⟩,
  ⟨3304383,3606166⟩,
  ⟨3304336,3606124⟩,
  ⟨3304289,3606083⟩,
  ⟨3304242,3606041⟩,
  ⟨3304196,3605999⟩,
  ⟨3304149,3605957⟩,
  ⟨3304102,3605915⟩,
  ⟨3304055,3605874⟩,
  ⟨3304009,3605832⟩,
  ⟨3303962,3605790⟩,
  ⟨3303915,3605748⟩,
  ⟨3303869,3605706⟩,
  ⟨3303822,3605665⟩,
  ⟨3303775,3605623⟩,
  ⟨3303728,3605581⟩,
  ⟨3303682,3605539⟩,
  ⟨3303635,3605498⟩,
  ⟨3303588,3605456⟩,
  ⟨3303542,3605414⟩,
  ⟨3303495,3605372⟩,
  ⟨3303448,3605331⟩,
  ⟨3303401,3605289⟩,
  ⟨3303355,3605247⟩,
  ⟨3303308,3605205⟩,
  ⟨3303261,3605164⟩,
  ⟨3303215,3605122⟩,
  ⟨3303168,3605080⟩,
  ⟨3303121,3605038⟩
]

theorem screenA175400Block12416_12448 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12416 screenA175400Boundary12448 screenA175400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12416 screenA175400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12448_12480 : List CellEndpoint := [
  ⟨3303075,3604997⟩,
  ⟨3303028,3604955⟩,
  ⟨3302981,3604913⟩,
  ⟨3302935,3604872⟩,
  ⟨3302888,3604830⟩,
  ⟨3302841,3604788⟩,
  ⟨3302795,3604746⟩,
  ⟨3302748,3604705⟩,
  ⟨3302701,3604663⟩,
  ⟨3302655,3604621⟩,
  ⟨3302608,3604580⟩,
  ⟨3302561,3604538⟩,
  ⟨3302515,3604496⟩,
  ⟨3302468,3604455⟩,
  ⟨3302421,3604413⟩,
  ⟨3302375,3604371⟩,
  ⟨3302328,3604329⟩,
  ⟨3302282,3604288⟩,
  ⟨3302235,3604246⟩,
  ⟨3302188,3604204⟩,
  ⟨3302142,3604163⟩,
  ⟨3302095,3604121⟩,
  ⟨3302048,3604079⟩,
  ⟨3302002,3604038⟩,
  ⟨3301955,3603996⟩,
  ⟨3301909,3603954⟩,
  ⟨3301862,3603913⟩,
  ⟨3301815,3603871⟩,
  ⟨3301769,3603830⟩,
  ⟨3301722,3603788⟩,
  ⟨3301676,3603746⟩,
  ⟨3301629,3603705⟩
]

theorem screenA175400Block12448_12480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12448 screenA175400Boundary12480 screenA175400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12448 screenA175400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12480_12512 : List CellEndpoint := [
  ⟨3301582,3603663⟩,
  ⟨3301536,3603621⟩,
  ⟨3301489,3603580⟩,
  ⟨3301443,3603538⟩,
  ⟨3301396,3603496⟩,
  ⟨3301350,3603455⟩,
  ⟨3301303,3603413⟩,
  ⟨3301256,3603372⟩,
  ⟨3301210,3603330⟩,
  ⟨3301163,3603288⟩,
  ⟨3301117,3603247⟩,
  ⟨3301070,3603205⟩,
  ⟨3301024,3603164⟩,
  ⟨3300977,3603122⟩,
  ⟨3300931,3603080⟩,
  ⟨3300884,3603039⟩,
  ⟨3300837,3602997⟩,
  ⟨3300791,3602956⟩,
  ⟨3300744,3602914⟩,
  ⟨3300698,3602872⟩,
  ⟨3300651,3602831⟩,
  ⟨3300605,3602789⟩,
  ⟨3300558,3602748⟩,
  ⟨3300512,3602706⟩,
  ⟨3300465,3602665⟩,
  ⟨3300419,3602623⟩,
  ⟨3300372,3602582⟩,
  ⟨3300326,3602540⟩,
  ⟨3300279,3602498⟩,
  ⟨3300233,3602457⟩,
  ⟨3300186,3602415⟩,
  ⟨3300140,3602374⟩
]

theorem screenA175400Block12480_12512 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12480 screenA175400Boundary12512 screenA175400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12480 screenA175400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12512_12544 : List CellEndpoint := [
  ⟨3300093,3602332⟩,
  ⟨3300047,3602291⟩,
  ⟨3300000,3602249⟩,
  ⟨3299954,3602208⟩,
  ⟨3299907,3602166⟩,
  ⟨3299861,3602125⟩,
  ⟨3299814,3602083⟩,
  ⟨3299768,3602042⟩,
  ⟨3299721,3602000⟩,
  ⟨3299675,3601958⟩,
  ⟨3299628,3601917⟩,
  ⟨3299582,3601875⟩,
  ⟨3299535,3601834⟩,
  ⟨3299489,3601792⟩,
  ⟨3299442,3601751⟩,
  ⟨3299396,3601709⟩,
  ⟨3299350,3601668⟩,
  ⟨3299303,3601626⟩,
  ⟨3299257,3601585⟩,
  ⟨3299210,3601543⟩,
  ⟨3299164,3601502⟩,
  ⟨3299117,3601461⟩,
  ⟨3299071,3601419⟩,
  ⟨3299024,3601378⟩,
  ⟨3298978,3601336⟩,
  ⟨3298932,3601295⟩,
  ⟨3298885,3601253⟩,
  ⟨3298839,3601212⟩,
  ⟨3298792,3601170⟩,
  ⟨3298746,3601129⟩,
  ⟨3298700,3601087⟩,
  ⟨3298653,3601046⟩
]

theorem screenA175400Block12512_12544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12512 screenA175400Boundary12544 screenA175400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12512 screenA175400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12544_12576 : List CellEndpoint := [
  ⟨3298607,3601004⟩,
  ⟨3298560,3600963⟩,
  ⟨3298514,3600922⟩,
  ⟨3298468,3600880⟩,
  ⟨3298421,3600839⟩,
  ⟨3298375,3600797⟩,
  ⟨3298328,3600756⟩,
  ⟨3298282,3600714⟩,
  ⟨3298236,3600673⟩,
  ⟨3298189,3600632⟩,
  ⟨3298143,3600590⟩,
  ⟨3298096,3600549⟩,
  ⟨3298050,3600507⟩,
  ⟨3298004,3600466⟩,
  ⟨3297957,3600424⟩,
  ⟨3297911,3600383⟩,
  ⟨3297865,3600342⟩,
  ⟨3297818,3600300⟩,
  ⟨3297772,3600259⟩,
  ⟨3297726,3600217⟩,
  ⟨3297679,3600176⟩,
  ⟨3297633,3600135⟩,
  ⟨3297587,3600093⟩,
  ⟨3297540,3600052⟩,
  ⟨3297494,3600011⟩,
  ⟨3297448,3599969⟩,
  ⟨3297401,3599928⟩,
  ⟨3297355,3599886⟩,
  ⟨3297309,3599845⟩,
  ⟨3297262,3599804⟩,
  ⟨3297216,3599762⟩,
  ⟨3297170,3599721⟩
]

theorem screenA175400Block12544_12576 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12544 screenA175400Boundary12576 screenA175400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12544 screenA175400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12576_12608 : List CellEndpoint := [
  ⟨3297123,3599680⟩,
  ⟨3297077,3599638⟩,
  ⟨3297031,3599597⟩,
  ⟨3296984,3599556⟩,
  ⟨3296938,3599514⟩,
  ⟨3296892,3599473⟩,
  ⟨3296845,3599431⟩,
  ⟨3296799,3599390⟩,
  ⟨3296753,3599349⟩,
  ⟨3296706,3599307⟩,
  ⟨3296660,3599266⟩,
  ⟨3296614,3599225⟩,
  ⟨3296568,3599184⟩,
  ⟨3296521,3599142⟩,
  ⟨3296475,3599101⟩,
  ⟨3296429,3599060⟩,
  ⟨3296383,3599018⟩,
  ⟨3296336,3598977⟩,
  ⟨3296290,3598936⟩,
  ⟨3296244,3598894⟩,
  ⟨3296197,3598853⟩,
  ⟨3296151,3598812⟩,
  ⟨3296105,3598770⟩,
  ⟨3296059,3598729⟩,
  ⟨3296012,3598688⟩,
  ⟨3295966,3598647⟩,
  ⟨3295920,3598605⟩,
  ⟨3295874,3598564⟩,
  ⟨3295828,3598523⟩,
  ⟨3295781,3598481⟩,
  ⟨3295735,3598440⟩,
  ⟨3295689,3598399⟩
]

theorem screenA175400Block12576_12608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12576 screenA175400Boundary12608 screenA175400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12576 screenA175400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12608_12640 : List CellEndpoint := [
  ⟨3295643,3598358⟩,
  ⟨3295596,3598316⟩,
  ⟨3295550,3598275⟩,
  ⟨3295504,3598234⟩,
  ⟨3295458,3598193⟩,
  ⟨3295411,3598151⟩,
  ⟨3295365,3598110⟩,
  ⟨3295319,3598069⟩,
  ⟨3295273,3598028⟩,
  ⟨3295227,3597986⟩,
  ⟨3295180,3597945⟩,
  ⟨3295134,3597904⟩,
  ⟨3295088,3597863⟩,
  ⟨3295042,3597821⟩,
  ⟨3294996,3597780⟩,
  ⟨3294950,3597739⟩,
  ⟨3294903,3597698⟩,
  ⟨3294857,3597657⟩,
  ⟨3294811,3597615⟩,
  ⟨3294765,3597574⟩,
  ⟨3294719,3597533⟩,
  ⟨3294672,3597492⟩,
  ⟨3294626,3597451⟩,
  ⟨3294580,3597409⟩,
  ⟨3294534,3597368⟩,
  ⟨3294488,3597327⟩,
  ⟨3294442,3597286⟩,
  ⟨3294395,3597245⟩,
  ⟨3294349,3597203⟩,
  ⟨3294303,3597162⟩,
  ⟨3294257,3597121⟩,
  ⟨3294211,3597080⟩
]

theorem screenA175400Block12608_12640 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12608 screenA175400Boundary12640 screenA175400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12608 screenA175400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12640_12672 : List CellEndpoint := [
  ⟨3294165,3597039⟩,
  ⟨3294119,3596997⟩,
  ⟨3294072,3596956⟩,
  ⟨3294026,3596915⟩,
  ⟨3293980,3596874⟩,
  ⟨3293934,3596833⟩,
  ⟨3293888,3596792⟩,
  ⟨3293842,3596751⟩,
  ⟨3293796,3596709⟩,
  ⟨3293750,3596668⟩,
  ⟨3293703,3596627⟩,
  ⟨3293657,3596586⟩,
  ⟨3293611,3596545⟩,
  ⟨3293565,3596504⟩,
  ⟨3293519,3596463⟩,
  ⟨3293473,3596421⟩,
  ⟨3293427,3596380⟩,
  ⟨3293381,3596339⟩,
  ⟨3293335,3596298⟩,
  ⟨3293289,3596257⟩,
  ⟨3293243,3596216⟩,
  ⟨3293196,3596175⟩,
  ⟨3293150,3596134⟩,
  ⟨3293104,3596092⟩,
  ⟨3293058,3596051⟩,
  ⟨3293012,3596010⟩,
  ⟨3292966,3595969⟩,
  ⟨3292920,3595928⟩,
  ⟨3292874,3595887⟩,
  ⟨3292828,3595846⟩,
  ⟨3292782,3595805⟩,
  ⟨3292736,3595764⟩
]

theorem screenA175400Block12640_12672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12640 screenA175400Boundary12672 screenA175400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12640 screenA175400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12672_12704 : List CellEndpoint := [
  ⟨3292690,3595723⟩,
  ⟨3292644,3595682⟩,
  ⟨3292598,3595640⟩,
  ⟨3292552,3595599⟩,
  ⟨3292506,3595558⟩,
  ⟨3292460,3595517⟩,
  ⟨3292414,3595476⟩,
  ⟨3292367,3595435⟩,
  ⟨3292321,3595394⟩,
  ⟨3292275,3595353⟩,
  ⟨3292229,3595312⟩,
  ⟨3292183,3595271⟩,
  ⟨3292137,3595230⟩,
  ⟨3292091,3595189⟩,
  ⟨3292045,3595148⟩,
  ⟨3291999,3595107⟩,
  ⟨3291953,3595066⟩,
  ⟨3291907,3595025⟩,
  ⟨3291861,3594984⟩,
  ⟨3291815,3594943⟩,
  ⟨3291769,3594902⟩,
  ⟨3291723,3594860⟩,
  ⟨3291677,3594819⟩,
  ⟨3291631,3594778⟩,
  ⟨3291585,3594737⟩,
  ⟨3291539,3594696⟩,
  ⟨3291493,3594655⟩,
  ⟨3291447,3594614⟩,
  ⟨3291402,3594573⟩,
  ⟨3291356,3594532⟩,
  ⟨3291310,3594491⟩,
  ⟨3291264,3594450⟩
]

theorem screenA175400Block12672_12704 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12672 screenA175400Boundary12704 screenA175400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12672 screenA175400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12704_12736 : List CellEndpoint := [
  ⟨3291218,3594409⟩,
  ⟨3291172,3594368⟩,
  ⟨3291126,3594327⟩,
  ⟨3291080,3594286⟩,
  ⟨3291034,3594245⟩,
  ⟨3290988,3594204⟩,
  ⟨3290942,3594164⟩,
  ⟨3290896,3594123⟩,
  ⟨3290850,3594082⟩,
  ⟨3290804,3594041⟩,
  ⟨3290758,3594000⟩,
  ⟨3290712,3593959⟩,
  ⟨3290666,3593918⟩,
  ⟨3290620,3593877⟩,
  ⟨3290574,3593836⟩,
  ⟨3290528,3593795⟩,
  ⟨3290483,3593754⟩,
  ⟨3290437,3593713⟩,
  ⟨3290391,3593672⟩,
  ⟨3290345,3593631⟩,
  ⟨3290299,3593590⟩,
  ⟨3290253,3593549⟩,
  ⟨3290207,3593508⟩,
  ⟨3290161,3593467⟩,
  ⟨3290115,3593426⟩,
  ⟨3290069,3593385⟩,
  ⟨3290023,3593345⟩,
  ⟨3289978,3593304⟩,
  ⟨3289932,3593263⟩,
  ⟨3289886,3593222⟩,
  ⟨3289840,3593181⟩,
  ⟨3289794,3593140⟩
]

theorem screenA175400Block12704_12736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12704 screenA175400Boundary12736 screenA175400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12704 screenA175400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12736_12768 : List CellEndpoint := [
  ⟨3289748,3593099⟩,
  ⟨3289702,3593058⟩,
  ⟨3289656,3593017⟩,
  ⟨3289611,3592976⟩,
  ⟨3289565,3592936⟩,
  ⟨3289519,3592895⟩,
  ⟨3289473,3592854⟩,
  ⟨3289427,3592813⟩,
  ⟨3289381,3592772⟩,
  ⟨3289335,3592731⟩,
  ⟨3289290,3592690⟩,
  ⟨3289244,3592649⟩,
  ⟨3289198,3592608⟩,
  ⟨3289152,3592568⟩,
  ⟨3289106,3592527⟩,
  ⟨3289060,3592486⟩,
  ⟨3289015,3592445⟩,
  ⟨3288969,3592404⟩,
  ⟨3288923,3592363⟩,
  ⟨3288877,3592322⟩,
  ⟨3288831,3592282⟩,
  ⟨3288785,3592241⟩,
  ⟨3288740,3592200⟩,
  ⟨3288694,3592159⟩,
  ⟨3288648,3592118⟩,
  ⟨3288602,3592077⟩,
  ⟨3288556,3592037⟩,
  ⟨3288511,3591996⟩,
  ⟨3288465,3591955⟩,
  ⟨3288419,3591914⟩,
  ⟨3288373,3591873⟩,
  ⟨3288327,3591832⟩
]

theorem screenA175400Block12736_12768 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12736 screenA175400Boundary12768 screenA175400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12736 screenA175400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12768_12800 : List CellEndpoint := [
  ⟨3288282,3591792⟩,
  ⟨3288236,3591751⟩,
  ⟨3288190,3591710⟩,
  ⟨3288144,3591669⟩,
  ⟨3288098,3591628⟩,
  ⟨3288053,3591588⟩,
  ⟨3288007,3591547⟩,
  ⟨3287961,3591506⟩,
  ⟨3287915,3591465⟩,
  ⟨3287870,3591424⟩,
  ⟨3287824,3591384⟩,
  ⟨3287778,3591343⟩,
  ⟨3287732,3591302⟩,
  ⟨3287687,3591261⟩,
  ⟨3287641,3591221⟩,
  ⟨3287595,3591180⟩,
  ⟨3287549,3591139⟩,
  ⟨3287504,3591098⟩,
  ⟨3287458,3591057⟩,
  ⟨3287412,3591017⟩,
  ⟨3287366,3590976⟩,
  ⟨3287321,3590935⟩,
  ⟨3287275,3590894⟩,
  ⟨3287229,3590854⟩,
  ⟨3287183,3590813⟩,
  ⟨3287138,3590772⟩,
  ⟨3287092,3590731⟩,
  ⟨3287046,3590691⟩,
  ⟨3287001,3590650⟩,
  ⟨3286955,3590609⟩,
  ⟨3286909,3590569⟩,
  ⟨3286863,3590528⟩
]

theorem screenA175400Block12768_12800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12768 screenA175400Boundary12800 screenA175400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12768 screenA175400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12288_12352 : List CellEndpoint := screenA175400Rows12288_12320++screenA175400Rows12320_12352
theorem screenA175400Block12288_12352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary12352 screenA175400Rows12288_12352 :=
  screenA175400Block12288_12320.append screenA175400Block12320_12352

def screenA175400Rows12352_12416 : List CellEndpoint := screenA175400Rows12352_12384++screenA175400Rows12384_12416
theorem screenA175400Block12352_12416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12352 screenA175400Boundary12416 screenA175400Rows12352_12416 :=
  screenA175400Block12352_12384.append screenA175400Block12384_12416

def screenA175400Rows12288_12416 : List CellEndpoint := screenA175400Rows12288_12352++screenA175400Rows12352_12416
theorem screenA175400Block12288_12416 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary12416 screenA175400Rows12288_12416 :=
  screenA175400Block12288_12352.append screenA175400Block12352_12416

def screenA175400Rows12416_12480 : List CellEndpoint := screenA175400Rows12416_12448++screenA175400Rows12448_12480
theorem screenA175400Block12416_12480 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12416 screenA175400Boundary12480 screenA175400Rows12416_12480 :=
  screenA175400Block12416_12448.append screenA175400Block12448_12480

def screenA175400Rows12480_12544 : List CellEndpoint := screenA175400Rows12480_12512++screenA175400Rows12512_12544
theorem screenA175400Block12480_12544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12480 screenA175400Boundary12544 screenA175400Rows12480_12544 :=
  screenA175400Block12480_12512.append screenA175400Block12512_12544

def screenA175400Rows12416_12544 : List CellEndpoint := screenA175400Rows12416_12480++screenA175400Rows12480_12544
theorem screenA175400Block12416_12544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12416 screenA175400Boundary12544 screenA175400Rows12416_12544 :=
  screenA175400Block12416_12480.append screenA175400Block12480_12544

def screenA175400Rows12288_12544 : List CellEndpoint := screenA175400Rows12288_12416++screenA175400Rows12416_12544
theorem screenA175400Block12288_12544 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary12544 screenA175400Rows12288_12544 :=
  screenA175400Block12288_12416.append screenA175400Block12416_12544

def screenA175400Rows12544_12608 : List CellEndpoint := screenA175400Rows12544_12576++screenA175400Rows12576_12608
theorem screenA175400Block12544_12608 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12544 screenA175400Boundary12608 screenA175400Rows12544_12608 :=
  screenA175400Block12544_12576.append screenA175400Block12576_12608

def screenA175400Rows12608_12672 : List CellEndpoint := screenA175400Rows12608_12640++screenA175400Rows12640_12672
theorem screenA175400Block12608_12672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12608 screenA175400Boundary12672 screenA175400Rows12608_12672 :=
  screenA175400Block12608_12640.append screenA175400Block12640_12672

def screenA175400Rows12544_12672 : List CellEndpoint := screenA175400Rows12544_12608++screenA175400Rows12608_12672
theorem screenA175400Block12544_12672 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12544 screenA175400Boundary12672 screenA175400Rows12544_12672 :=
  screenA175400Block12544_12608.append screenA175400Block12608_12672

def screenA175400Rows12672_12736 : List CellEndpoint := screenA175400Rows12672_12704++screenA175400Rows12704_12736
theorem screenA175400Block12672_12736 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12672 screenA175400Boundary12736 screenA175400Rows12672_12736 :=
  screenA175400Block12672_12704.append screenA175400Block12704_12736

def screenA175400Rows12736_12800 : List CellEndpoint := screenA175400Rows12736_12768++screenA175400Rows12768_12800
theorem screenA175400Block12736_12800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12736 screenA175400Boundary12800 screenA175400Rows12736_12800 :=
  screenA175400Block12736_12768.append screenA175400Block12768_12800

def screenA175400Rows12672_12800 : List CellEndpoint := screenA175400Rows12672_12736++screenA175400Rows12736_12800
theorem screenA175400Block12672_12800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12672 screenA175400Boundary12800 screenA175400Rows12672_12800 :=
  screenA175400Block12672_12736.append screenA175400Block12736_12800

def screenA175400Rows12544_12800 : List CellEndpoint := screenA175400Rows12544_12672++screenA175400Rows12672_12800
theorem screenA175400Block12544_12800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12544 screenA175400Boundary12800 screenA175400Rows12544_12800 :=
  screenA175400Block12544_12672.append screenA175400Block12672_12800

def screenA175400Rows12288_12800 : List CellEndpoint := screenA175400Rows12288_12544++screenA175400Rows12544_12800
theorem screenA175400Block12288_12800 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12288 screenA175400Boundary12800 screenA175400Rows12288_12800 :=
  screenA175400Block12288_12544.append screenA175400Block12544_12800

end V8.RealModel.ScreenGrid
