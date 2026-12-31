import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows15360_15392 : List CellEndpoint := [
  ⟨3158700,3477844⟩,
  ⟨3158660,3477809⟩,
  ⟨3158620,3477774⟩,
  ⟨3158580,3477739⟩,
  ⟨3158539,3477704⟩,
  ⟨3158499,3477669⟩,
  ⟨3158459,3477634⟩,
  ⟨3158419,3477600⟩,
  ⟨3158378,3477565⟩,
  ⟨3158338,3477530⟩,
  ⟨3158298,3477495⟩,
  ⟨3158258,3477460⟩,
  ⟨3158217,3477425⟩,
  ⟨3158177,3477390⟩,
  ⟨3158137,3477355⟩,
  ⟨3158097,3477321⟩,
  ⟨3158056,3477286⟩,
  ⟨3158016,3477251⟩,
  ⟨3157976,3477216⟩,
  ⟨3157936,3477181⟩,
  ⟨3157895,3477146⟩,
  ⟨3157855,3477111⟩,
  ⟨3157815,3477076⟩,
  ⟨3157775,3477042⟩,
  ⟨3157735,3477007⟩,
  ⟨3157694,3476972⟩,
  ⟨3157654,3476937⟩,
  ⟨3157614,3476902⟩,
  ⟨3157574,3476867⟩,
  ⟨3157533,3476832⟩,
  ⟨3157493,3476798⟩,
  ⟨3157453,3476763⟩
]

theorem screenA165100Block15360_15392 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary15392 screenA165100Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15360 screenA165100Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15392_15424 : List CellEndpoint := [
  ⟨3157413,3476728⟩,
  ⟨3157373,3476693⟩,
  ⟨3157332,3476658⟩,
  ⟨3157292,3476623⟩,
  ⟨3157252,3476589⟩,
  ⟨3157212,3476554⟩,
  ⟨3157172,3476519⟩,
  ⟨3157131,3476484⟩,
  ⟨3157091,3476449⟩,
  ⟨3157051,3476414⟩,
  ⟨3157011,3476380⟩,
  ⟨3156971,3476345⟩,
  ⟨3156931,3476310⟩,
  ⟨3156890,3476275⟩,
  ⟨3156850,3476240⟩,
  ⟨3156810,3476206⟩,
  ⟨3156770,3476171⟩,
  ⟨3156730,3476136⟩,
  ⟨3156689,3476101⟩,
  ⟨3156649,3476066⟩,
  ⟨3156609,3476031⟩,
  ⟨3156569,3475997⟩,
  ⟨3156529,3475962⟩,
  ⟨3156489,3475927⟩,
  ⟨3156448,3475892⟩,
  ⟨3156408,3475858⟩,
  ⟨3156368,3475823⟩,
  ⟨3156328,3475788⟩,
  ⟨3156288,3475753⟩,
  ⟨3156248,3475718⟩,
  ⟨3156208,3475684⟩,
  ⟨3156167,3475649⟩
]

theorem screenA165100Block15392_15424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15392 screenA165100Boundary15424 screenA165100Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15392 screenA165100Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15424_15456 : List CellEndpoint := [
  ⟨3156127,3475614⟩,
  ⟨3156087,3475579⟩,
  ⟨3156047,3475544⟩,
  ⟨3156007,3475510⟩,
  ⟨3155967,3475475⟩,
  ⟨3155927,3475440⟩,
  ⟨3155886,3475405⟩,
  ⟨3155846,3475371⟩,
  ⟨3155806,3475336⟩,
  ⟨3155766,3475301⟩,
  ⟨3155726,3475266⟩,
  ⟨3155686,3475232⟩,
  ⟨3155646,3475197⟩,
  ⟨3155606,3475162⟩,
  ⟨3155565,3475127⟩,
  ⟨3155525,3475093⟩,
  ⟨3155485,3475058⟩,
  ⟨3155445,3475023⟩,
  ⟨3155405,3474988⟩,
  ⟨3155365,3474954⟩,
  ⟨3155325,3474919⟩,
  ⟨3155285,3474884⟩,
  ⟨3155245,3474849⟩,
  ⟨3155204,3474815⟩,
  ⟨3155164,3474780⟩,
  ⟨3155124,3474745⟩,
  ⟨3155084,3474710⟩,
  ⟨3155044,3474676⟩,
  ⟨3155004,3474641⟩,
  ⟨3154964,3474606⟩,
  ⟨3154924,3474572⟩,
  ⟨3154884,3474537⟩
]

theorem screenA165100Block15424_15456 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15424 screenA165100Boundary15456 screenA165100Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15424 screenA165100Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15456_15488 : List CellEndpoint := [
  ⟨3154844,3474502⟩,
  ⟨3154804,3474467⟩,
  ⟨3154763,3474433⟩,
  ⟨3154723,3474398⟩,
  ⟨3154683,3474363⟩,
  ⟨3154643,3474329⟩,
  ⟨3154603,3474294⟩,
  ⟨3154563,3474259⟩,
  ⟨3154523,3474224⟩,
  ⟨3154483,3474190⟩,
  ⟨3154443,3474155⟩,
  ⟨3154403,3474120⟩,
  ⟨3154363,3474086⟩,
  ⟨3154323,3474051⟩,
  ⟨3154283,3474016⟩,
  ⟨3154243,3473982⟩,
  ⟨3154203,3473947⟩,
  ⟨3154163,3473912⟩,
  ⟨3154122,3473878⟩,
  ⟨3154082,3473843⟩,
  ⟨3154042,3473808⟩,
  ⟨3154002,3473773⟩,
  ⟨3153962,3473739⟩,
  ⟨3153922,3473704⟩,
  ⟨3153882,3473669⟩,
  ⟨3153842,3473635⟩,
  ⟨3153802,3473600⟩,
  ⟨3153762,3473565⟩,
  ⟨3153722,3473531⟩,
  ⟨3153682,3473496⟩,
  ⟨3153642,3473461⟩,
  ⟨3153602,3473427⟩
]

theorem screenA165100Block15456_15488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15456 screenA165100Boundary15488 screenA165100Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15456 screenA165100Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15488_15520 : List CellEndpoint := [
  ⟨3153562,3473392⟩,
  ⟨3153522,3473358⟩,
  ⟨3153482,3473323⟩,
  ⟨3153442,3473288⟩,
  ⟨3153402,3473254⟩,
  ⟨3153362,3473219⟩,
  ⟨3153322,3473184⟩,
  ⟨3153282,3473150⟩,
  ⟨3153242,3473115⟩,
  ⟨3153202,3473080⟩,
  ⟨3153162,3473046⟩,
  ⟨3153122,3473011⟩,
  ⟨3153082,3472976⟩,
  ⟨3153042,3472942⟩,
  ⟨3153002,3472907⟩,
  ⟨3152962,3472873⟩,
  ⟨3152922,3472838⟩,
  ⟨3152882,3472803⟩,
  ⟨3152842,3472769⟩,
  ⟨3152802,3472734⟩,
  ⟨3152762,3472699⟩,
  ⟨3152722,3472665⟩,
  ⟨3152682,3472630⟩,
  ⟨3152642,3472596⟩,
  ⟨3152602,3472561⟩,
  ⟨3152562,3472526⟩,
  ⟨3152522,3472492⟩,
  ⟨3152482,3472457⟩,
  ⟨3152442,3472423⟩,
  ⟨3152402,3472388⟩,
  ⟨3152362,3472353⟩,
  ⟨3152322,3472319⟩
]

theorem screenA165100Block15488_15520 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15488 screenA165100Boundary15520 screenA165100Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15488 screenA165100Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15520_15552 : List CellEndpoint := [
  ⟨3152282,3472284⟩,
  ⟨3152242,3472250⟩,
  ⟨3152202,3472215⟩,
  ⟨3152162,3472180⟩,
  ⟨3152122,3472146⟩,
  ⟨3152083,3472111⟩,
  ⟨3152043,3472077⟩,
  ⟨3152003,3472042⟩,
  ⟨3151963,3472008⟩,
  ⟨3151923,3471973⟩,
  ⟨3151883,3471938⟩,
  ⟨3151843,3471904⟩,
  ⟨3151803,3471869⟩,
  ⟨3151763,3471835⟩,
  ⟨3151723,3471800⟩,
  ⟨3151683,3471766⟩,
  ⟨3151643,3471731⟩,
  ⟨3151603,3471696⟩,
  ⟨3151563,3471662⟩,
  ⟨3151523,3471627⟩,
  ⟨3151483,3471593⟩,
  ⟨3151443,3471558⟩,
  ⟨3151404,3471524⟩,
  ⟨3151364,3471489⟩,
  ⟨3151324,3471455⟩,
  ⟨3151284,3471420⟩,
  ⟨3151244,3471385⟩,
  ⟨3151204,3471351⟩,
  ⟨3151164,3471316⟩,
  ⟨3151124,3471282⟩,
  ⟨3151084,3471247⟩,
  ⟨3151044,3471213⟩
]

theorem screenA165100Block15520_15552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15520 screenA165100Boundary15552 screenA165100Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15520 screenA165100Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15552_15584 : List CellEndpoint := [
  ⟨3151004,3471178⟩,
  ⟨3150964,3471144⟩,
  ⟨3150925,3471109⟩,
  ⟨3150885,3471075⟩,
  ⟨3150845,3471040⟩,
  ⟨3150805,3471006⟩,
  ⟨3150765,3470971⟩,
  ⟨3150725,3470937⟩,
  ⟨3150685,3470902⟩,
  ⟨3150645,3470868⟩,
  ⟨3150605,3470833⟩,
  ⟨3150566,3470799⟩,
  ⟨3150526,3470764⟩,
  ⟨3150486,3470730⟩,
  ⟨3150446,3470695⟩,
  ⟨3150406,3470661⟩,
  ⟨3150366,3470626⟩,
  ⟨3150326,3470592⟩,
  ⟨3150286,3470557⟩,
  ⟨3150246,3470523⟩,
  ⟨3150207,3470488⟩,
  ⟨3150167,3470454⟩,
  ⟨3150127,3470419⟩,
  ⟨3150087,3470385⟩,
  ⟨3150047,3470350⟩,
  ⟨3150007,3470316⟩,
  ⟨3149967,3470281⟩,
  ⟨3149928,3470247⟩,
  ⟨3149888,3470212⟩,
  ⟨3149848,3470178⟩,
  ⟨3149808,3470143⟩,
  ⟨3149768,3470109⟩
]

theorem screenA165100Block15552_15584 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15552 screenA165100Boundary15584 screenA165100Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15552 screenA165100Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15584_15616 : List CellEndpoint := [
  ⟨3149728,3470074⟩,
  ⟨3149688,3470040⟩,
  ⟨3149649,3470005⟩,
  ⟨3149609,3469971⟩,
  ⟨3149569,3469936⟩,
  ⟨3149529,3469902⟩,
  ⟨3149489,3469867⟩,
  ⟨3149449,3469833⟩,
  ⟨3149410,3469799⟩,
  ⟨3149370,3469764⟩,
  ⟨3149330,3469730⟩,
  ⟨3149290,3469695⟩,
  ⟨3149250,3469661⟩,
  ⟨3149210,3469626⟩,
  ⟨3149171,3469592⟩,
  ⟨3149131,3469557⟩,
  ⟨3149091,3469523⟩,
  ⟨3149051,3469489⟩,
  ⟨3149011,3469454⟩,
  ⟨3148972,3469420⟩,
  ⟨3148932,3469385⟩,
  ⟨3148892,3469351⟩,
  ⟨3148852,3469316⟩,
  ⟨3148812,3469282⟩,
  ⟨3148773,3469248⟩,
  ⟨3148733,3469213⟩,
  ⟨3148693,3469179⟩,
  ⟨3148653,3469144⟩,
  ⟨3148613,3469110⟩,
  ⟨3148574,3469075⟩,
  ⟨3148534,3469041⟩,
  ⟨3148494,3469007⟩
]

theorem screenA165100Block15584_15616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15584 screenA165100Boundary15616 screenA165100Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15584 screenA165100Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15616_15648 : List CellEndpoint := [
  ⟨3148454,3468972⟩,
  ⟨3148414,3468938⟩,
  ⟨3148375,3468903⟩,
  ⟨3148335,3468869⟩,
  ⟨3148295,3468835⟩,
  ⟨3148255,3468800⟩,
  ⟨3148215,3468766⟩,
  ⟨3148176,3468731⟩,
  ⟨3148136,3468697⟩,
  ⟨3148096,3468663⟩,
  ⟨3148056,3468628⟩,
  ⟨3148017,3468594⟩,
  ⟨3147977,3468559⟩,
  ⟨3147937,3468525⟩,
  ⟨3147897,3468491⟩,
  ⟨3147858,3468456⟩,
  ⟨3147818,3468422⟩,
  ⟨3147778,3468388⟩,
  ⟨3147738,3468353⟩,
  ⟨3147699,3468319⟩,
  ⟨3147659,3468284⟩,
  ⟨3147619,3468250⟩,
  ⟨3147579,3468216⟩,
  ⟨3147540,3468181⟩,
  ⟨3147500,3468147⟩,
  ⟨3147460,3468113⟩,
  ⟨3147420,3468078⟩,
  ⟨3147381,3468044⟩,
  ⟨3147341,3468009⟩,
  ⟨3147301,3467975⟩,
  ⟨3147261,3467941⟩,
  ⟨3147222,3467906⟩
]

theorem screenA165100Block15616_15648 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15616 screenA165100Boundary15648 screenA165100Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15616 screenA165100Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15648_15680 : List CellEndpoint := [
  ⟨3147182,3467872⟩,
  ⟨3147142,3467838⟩,
  ⟨3147103,3467803⟩,
  ⟨3147063,3467769⟩,
  ⟨3147023,3467735⟩,
  ⟨3146983,3467700⟩,
  ⟨3146944,3467666⟩,
  ⟨3146904,3467632⟩,
  ⟨3146864,3467597⟩,
  ⟨3146825,3467563⟩,
  ⟨3146785,3467529⟩,
  ⟨3146745,3467494⟩,
  ⟨3146705,3467460⟩,
  ⟨3146666,3467426⟩,
  ⟨3146626,3467391⟩,
  ⟨3146586,3467357⟩,
  ⟨3146547,3467323⟩,
  ⟨3146507,3467288⟩,
  ⟨3146467,3467254⟩,
  ⟨3146428,3467220⟩,
  ⟨3146388,3467186⟩,
  ⟨3146348,3467151⟩,
  ⟨3146308,3467117⟩,
  ⟨3146269,3467083⟩,
  ⟨3146229,3467048⟩,
  ⟨3146189,3467014⟩,
  ⟨3146150,3466980⟩,
  ⟨3146110,3466945⟩,
  ⟨3146070,3466911⟩,
  ⟨3146031,3466877⟩,
  ⟨3145991,3466843⟩,
  ⟨3145951,3466808⟩
]

theorem screenA165100Block15648_15680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15648 screenA165100Boundary15680 screenA165100Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15648 screenA165100Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15680_15712 : List CellEndpoint := [
  ⟨3145912,3466774⟩,
  ⟨3145872,3466740⟩,
  ⟨3145832,3466705⟩,
  ⟨3145793,3466671⟩,
  ⟨3145753,3466637⟩,
  ⟨3145713,3466603⟩,
  ⟨3145674,3466568⟩,
  ⟨3145634,3466534⟩,
  ⟨3145594,3466500⟩,
  ⟨3145555,3466465⟩,
  ⟨3145515,3466431⟩,
  ⟨3145475,3466397⟩,
  ⟨3145436,3466363⟩,
  ⟨3145396,3466328⟩,
  ⟨3145357,3466294⟩,
  ⟨3145317,3466260⟩,
  ⟨3145277,3466226⟩,
  ⟨3145238,3466191⟩,
  ⟨3145198,3466157⟩,
  ⟨3145158,3466123⟩,
  ⟨3145119,3466089⟩,
  ⟨3145079,3466054⟩,
  ⟨3145039,3466020⟩,
  ⟨3145000,3465986⟩,
  ⟨3144960,3465952⟩,
  ⟨3144921,3465917⟩,
  ⟨3144881,3465883⟩,
  ⟨3144841,3465849⟩,
  ⟨3144802,3465815⟩,
  ⟨3144762,3465780⟩,
  ⟨3144722,3465746⟩,
  ⟨3144683,3465712⟩
]

theorem screenA165100Block15680_15712 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15680 screenA165100Boundary15712 screenA165100Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15680 screenA165100Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15712_15744 : List CellEndpoint := [
  ⟨3144643,3465678⟩,
  ⟨3144604,3465643⟩,
  ⟨3144564,3465609⟩,
  ⟨3144524,3465575⟩,
  ⟨3144485,3465541⟩,
  ⟨3144445,3465507⟩,
  ⟨3144406,3465472⟩,
  ⟨3144366,3465438⟩,
  ⟨3144326,3465404⟩,
  ⟨3144287,3465370⟩,
  ⟨3144247,3465336⟩,
  ⟨3144208,3465301⟩,
  ⟨3144168,3465267⟩,
  ⟨3144128,3465233⟩,
  ⟨3144089,3465199⟩,
  ⟨3144049,3465165⟩,
  ⟨3144010,3465130⟩,
  ⟨3143970,3465096⟩,
  ⟨3143930,3465062⟩,
  ⟨3143891,3465028⟩,
  ⟨3143851,3464994⟩,
  ⟨3143812,3464959⟩,
  ⟨3143772,3464925⟩,
  ⟨3143733,3464891⟩,
  ⟨3143693,3464857⟩,
  ⟨3143653,3464823⟩,
  ⟨3143614,3464788⟩,
  ⟨3143574,3464754⟩,
  ⟨3143535,3464720⟩,
  ⟨3143495,3464686⟩,
  ⟨3143456,3464652⟩,
  ⟨3143416,3464618⟩
]

theorem screenA165100Block15712_15744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15712 screenA165100Boundary15744 screenA165100Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15712 screenA165100Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15744_15776 : List CellEndpoint := [
  ⟨3143376,3464583⟩,
  ⟨3143337,3464549⟩,
  ⟨3143297,3464515⟩,
  ⟨3143258,3464481⟩,
  ⟨3143218,3464447⟩,
  ⟨3143179,3464413⟩,
  ⟨3143139,3464378⟩,
  ⟨3143100,3464344⟩,
  ⟨3143060,3464310⟩,
  ⟨3143021,3464276⟩,
  ⟨3142981,3464242⟩,
  ⟨3142941,3464208⟩,
  ⟨3142902,3464174⟩,
  ⟨3142862,3464139⟩,
  ⟨3142823,3464105⟩,
  ⟨3142783,3464071⟩,
  ⟨3142744,3464037⟩,
  ⟨3142704,3464003⟩,
  ⟨3142665,3463969⟩,
  ⟨3142625,3463935⟩,
  ⟨3142586,3463900⟩,
  ⟨3142546,3463866⟩,
  ⟨3142507,3463832⟩,
  ⟨3142467,3463798⟩,
  ⟨3142428,3463764⟩,
  ⟨3142388,3463730⟩,
  ⟨3142349,3463696⟩,
  ⟨3142309,3463662⟩,
  ⟨3142270,3463627⟩,
  ⟨3142230,3463593⟩,
  ⟨3142191,3463559⟩,
  ⟨3142151,3463525⟩
]

theorem screenA165100Block15744_15776 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15744 screenA165100Boundary15776 screenA165100Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15744 screenA165100Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15776_15808 : List CellEndpoint := [
  ⟨3142112,3463491⟩,
  ⟨3142072,3463457⟩,
  ⟨3142033,3463423⟩,
  ⟨3141993,3463389⟩,
  ⟨3141954,3463355⟩,
  ⟨3141914,3463321⟩,
  ⟨3141875,3463286⟩,
  ⟨3141835,3463252⟩,
  ⟨3141796,3463218⟩,
  ⟨3141756,3463184⟩,
  ⟨3141717,3463150⟩,
  ⟨3141677,3463116⟩,
  ⟨3141638,3463082⟩,
  ⟨3141598,3463048⟩,
  ⟨3141559,3463014⟩,
  ⟨3141519,3462980⟩,
  ⟨3141480,3462946⟩,
  ⟨3141440,3462911⟩,
  ⟨3141401,3462877⟩,
  ⟨3141362,3462843⟩,
  ⟨3141322,3462809⟩,
  ⟨3141283,3462775⟩,
  ⟨3141243,3462741⟩,
  ⟨3141204,3462707⟩,
  ⟨3141164,3462673⟩,
  ⟨3141125,3462639⟩,
  ⟨3141085,3462605⟩,
  ⟨3141046,3462571⟩,
  ⟨3141006,3462537⟩,
  ⟨3140967,3462503⟩,
  ⟨3140928,3462469⟩,
  ⟨3140888,3462435⟩
]

theorem screenA165100Block15776_15808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15776 screenA165100Boundary15808 screenA165100Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15776 screenA165100Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15808_15840 : List CellEndpoint := [
  ⟨3140849,3462401⟩,
  ⟨3140809,3462367⟩,
  ⟨3140770,3462332⟩,
  ⟨3140730,3462298⟩,
  ⟨3140691,3462264⟩,
  ⟨3140652,3462230⟩,
  ⟨3140612,3462196⟩,
  ⟨3140573,3462162⟩,
  ⟨3140533,3462128⟩,
  ⟨3140494,3462094⟩,
  ⟨3140454,3462060⟩,
  ⟨3140415,3462026⟩,
  ⟨3140376,3461992⟩,
  ⟨3140336,3461958⟩,
  ⟨3140297,3461924⟩,
  ⟨3140257,3461890⟩,
  ⟨3140218,3461856⟩,
  ⟨3140178,3461822⟩,
  ⟨3140139,3461788⟩,
  ⟨3140100,3461754⟩,
  ⟨3140060,3461720⟩,
  ⟨3140021,3461686⟩,
  ⟨3139981,3461652⟩,
  ⟨3139942,3461618⟩,
  ⟨3139903,3461584⟩,
  ⟨3139863,3461550⟩,
  ⟨3139824,3461516⟩,
  ⟨3139784,3461482⟩,
  ⟨3139745,3461448⟩,
  ⟨3139706,3461414⟩,
  ⟨3139666,3461380⟩,
  ⟨3139627,3461346⟩
]

theorem screenA165100Block15808_15840 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15808 screenA165100Boundary15840 screenA165100Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15808 screenA165100Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15840_15872 : List CellEndpoint := [
  ⟨3139588,3461312⟩,
  ⟨3139548,3461278⟩,
  ⟨3139509,3461244⟩,
  ⟨3139469,3461210⟩,
  ⟨3139430,3461176⟩,
  ⟨3139391,3461142⟩,
  ⟨3139351,3461108⟩,
  ⟨3139312,3461074⟩,
  ⟨3139273,3461040⟩,
  ⟨3139233,3461006⟩,
  ⟨3139194,3460972⟩,
  ⟨3139154,3460938⟩,
  ⟨3139115,3460904⟩,
  ⟨3139076,3460870⟩,
  ⟨3139036,3460836⟩,
  ⟨3138997,3460802⟩,
  ⟨3138958,3460768⟩,
  ⟨3138918,3460734⟩,
  ⟨3138879,3460701⟩,
  ⟨3138840,3460667⟩,
  ⟨3138800,3460633⟩,
  ⟨3138761,3460599⟩,
  ⟨3138722,3460565⟩,
  ⟨3138682,3460531⟩,
  ⟨3138643,3460497⟩,
  ⟨3138604,3460463⟩,
  ⟨3138564,3460429⟩,
  ⟨3138525,3460395⟩,
  ⟨3138486,3460361⟩,
  ⟨3138446,3460327⟩,
  ⟨3138407,3460293⟩,
  ⟨3138368,3460259⟩
]

theorem screenA165100Block15840_15872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15840 screenA165100Boundary15872 screenA165100Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 15840 screenA165100Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows15360_15424 : List CellEndpoint := screenA165100Rows15360_15392++screenA165100Rows15392_15424
theorem screenA165100Block15360_15424 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary15424 screenA165100Rows15360_15424 :=
  screenA165100Block15360_15392.append screenA165100Block15392_15424

def screenA165100Rows15424_15488 : List CellEndpoint := screenA165100Rows15424_15456++screenA165100Rows15456_15488
theorem screenA165100Block15424_15488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15424 screenA165100Boundary15488 screenA165100Rows15424_15488 :=
  screenA165100Block15424_15456.append screenA165100Block15456_15488

def screenA165100Rows15360_15488 : List CellEndpoint := screenA165100Rows15360_15424++screenA165100Rows15424_15488
theorem screenA165100Block15360_15488 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary15488 screenA165100Rows15360_15488 :=
  screenA165100Block15360_15424.append screenA165100Block15424_15488

def screenA165100Rows15488_15552 : List CellEndpoint := screenA165100Rows15488_15520++screenA165100Rows15520_15552
theorem screenA165100Block15488_15552 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15488 screenA165100Boundary15552 screenA165100Rows15488_15552 :=
  screenA165100Block15488_15520.append screenA165100Block15520_15552

def screenA165100Rows15552_15616 : List CellEndpoint := screenA165100Rows15552_15584++screenA165100Rows15584_15616
theorem screenA165100Block15552_15616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15552 screenA165100Boundary15616 screenA165100Rows15552_15616 :=
  screenA165100Block15552_15584.append screenA165100Block15584_15616

def screenA165100Rows15488_15616 : List CellEndpoint := screenA165100Rows15488_15552++screenA165100Rows15552_15616
theorem screenA165100Block15488_15616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15488 screenA165100Boundary15616 screenA165100Rows15488_15616 :=
  screenA165100Block15488_15552.append screenA165100Block15552_15616

def screenA165100Rows15360_15616 : List CellEndpoint := screenA165100Rows15360_15488++screenA165100Rows15488_15616
theorem screenA165100Block15360_15616 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary15616 screenA165100Rows15360_15616 :=
  screenA165100Block15360_15488.append screenA165100Block15488_15616

def screenA165100Rows15616_15680 : List CellEndpoint := screenA165100Rows15616_15648++screenA165100Rows15648_15680
theorem screenA165100Block15616_15680 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15616 screenA165100Boundary15680 screenA165100Rows15616_15680 :=
  screenA165100Block15616_15648.append screenA165100Block15648_15680

def screenA165100Rows15680_15744 : List CellEndpoint := screenA165100Rows15680_15712++screenA165100Rows15712_15744
theorem screenA165100Block15680_15744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15680 screenA165100Boundary15744 screenA165100Rows15680_15744 :=
  screenA165100Block15680_15712.append screenA165100Block15712_15744

def screenA165100Rows15616_15744 : List CellEndpoint := screenA165100Rows15616_15680++screenA165100Rows15680_15744
theorem screenA165100Block15616_15744 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15616 screenA165100Boundary15744 screenA165100Rows15616_15744 :=
  screenA165100Block15616_15680.append screenA165100Block15680_15744

def screenA165100Rows15744_15808 : List CellEndpoint := screenA165100Rows15744_15776++screenA165100Rows15776_15808
theorem screenA165100Block15744_15808 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15744 screenA165100Boundary15808 screenA165100Rows15744_15808 :=
  screenA165100Block15744_15776.append screenA165100Block15776_15808

def screenA165100Rows15808_15872 : List CellEndpoint := screenA165100Rows15808_15840++screenA165100Rows15840_15872
theorem screenA165100Block15808_15872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15808 screenA165100Boundary15872 screenA165100Rows15808_15872 :=
  screenA165100Block15808_15840.append screenA165100Block15840_15872

def screenA165100Rows15744_15872 : List CellEndpoint := screenA165100Rows15744_15808++screenA165100Rows15808_15872
theorem screenA165100Block15744_15872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15744 screenA165100Boundary15872 screenA165100Rows15744_15872 :=
  screenA165100Block15744_15808.append screenA165100Block15808_15872

def screenA165100Rows15616_15872 : List CellEndpoint := screenA165100Rows15616_15744++screenA165100Rows15744_15872
theorem screenA165100Block15616_15872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15616 screenA165100Boundary15872 screenA165100Rows15616_15872 :=
  screenA165100Block15616_15744.append screenA165100Block15744_15872

def screenA165100Rows15360_15872 : List CellEndpoint := screenA165100Rows15360_15616++screenA165100Rows15616_15872
theorem screenA165100Block15360_15872 : GridCertificateBlock screenA165100Parameters screenA165100Boundary15360 screenA165100Boundary15872 screenA165100Rows15360_15872 :=
  screenA165100Block15360_15616.append screenA165100Block15616_15872

end V8.RealModel.ScreenGrid
