import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows08704_08736 : List CellEndpoint := [
  ⟨3344422,3639959⟩,
  ⟨3344358,3639900⟩,
  ⟨3344293,3639841⟩,
  ⟨3344228,3639782⟩,
  ⟨3344163,3639723⟩,
  ⟨3344098,3639664⟩,
  ⟨3344033,3639604⟩,
  ⟨3343969,3639545⟩,
  ⟨3343904,3639486⟩,
  ⟨3343839,3639427⟩,
  ⟨3343774,3639368⟩,
  ⟨3343710,3639309⟩,
  ⟨3343645,3639250⟩,
  ⟨3343580,3639191⟩,
  ⟨3343515,3639132⟩,
  ⟨3343451,3639073⟩,
  ⟨3343386,3639013⟩,
  ⟨3343321,3638954⟩,
  ⟨3343256,3638895⟩,
  ⟨3343192,3638836⟩,
  ⟨3343127,3638777⟩,
  ⟨3343062,3638718⟩,
  ⟨3342997,3638659⟩,
  ⟨3342933,3638600⟩,
  ⟨3342868,3638541⟩,
  ⟨3342803,3638482⟩,
  ⟨3342739,3638423⟩,
  ⟨3342674,3638364⟩,
  ⟨3342609,3638305⟩,
  ⟨3342545,3638246⟩,
  ⟨3342480,3638187⟩,
  ⟨3342415,3638128⟩
]

theorem screenA101300Block08704_08736 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08704 screenA101300Boundary08736 screenA101300Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8704 screenA101300Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08736_08768 : List CellEndpoint := [
  ⟨3342351,3638069⟩,
  ⟨3342286,3638010⟩,
  ⟨3342221,3637951⟩,
  ⟨3342157,3637892⟩,
  ⟨3342092,3637833⟩,
  ⟨3342028,3637774⟩,
  ⟨3341963,3637715⟩,
  ⟨3341898,3637656⟩,
  ⟨3341834,3637597⟩,
  ⟨3341769,3637539⟩,
  ⟨3341704,3637480⟩,
  ⟨3341640,3637421⟩,
  ⟨3341575,3637362⟩,
  ⟨3341511,3637303⟩,
  ⟨3341446,3637244⟩,
  ⟨3341382,3637185⟩,
  ⟨3341317,3637126⟩,
  ⟨3341253,3637067⟩,
  ⟨3341188,3637008⟩,
  ⟨3341123,3636950⟩,
  ⟨3341059,3636891⟩,
  ⟨3340994,3636832⟩,
  ⟨3340930,3636773⟩,
  ⟨3340865,3636714⟩,
  ⟨3340801,3636655⟩,
  ⟨3340736,3636596⟩,
  ⟨3340672,3636538⟩,
  ⟨3340607,3636479⟩,
  ⟨3340543,3636420⟩,
  ⟨3340478,3636361⟩,
  ⟨3340414,3636302⟩,
  ⟨3340349,3636244⟩
]

theorem screenA101300Block08736_08768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08736 screenA101300Boundary08768 screenA101300Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8736 screenA101300Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08768_08800 : List CellEndpoint := [
  ⟨3340285,3636185⟩,
  ⟨3340221,3636126⟩,
  ⟨3340156,3636067⟩,
  ⟨3340092,3636008⟩,
  ⟨3340027,3635950⟩,
  ⟨3339963,3635891⟩,
  ⟨3339898,3635832⟩,
  ⟨3339834,3635773⟩,
  ⟨3339770,3635715⟩,
  ⟨3339705,3635656⟩,
  ⟨3339641,3635597⟩,
  ⟨3339576,3635538⟩,
  ⟨3339512,3635480⟩,
  ⟨3339448,3635421⟩,
  ⟨3339383,3635362⟩,
  ⟨3339319,3635304⟩,
  ⟨3339254,3635245⟩,
  ⟨3339190,3635186⟩,
  ⟨3339126,3635128⟩,
  ⟨3339061,3635069⟩,
  ⟨3338997,3635010⟩,
  ⟨3338933,3634952⟩,
  ⟨3338868,3634893⟩,
  ⟨3338804,3634834⟩,
  ⟨3338740,3634776⟩,
  ⟨3338675,3634717⟩,
  ⟨3338611,3634658⟩,
  ⟨3338547,3634600⟩,
  ⟨3338483,3634541⟩,
  ⟨3338418,3634482⟩,
  ⟨3338354,3634424⟩,
  ⟨3338290,3634365⟩
]

theorem screenA101300Block08768_08800 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08768 screenA101300Boundary08800 screenA101300Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8768 screenA101300Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08800_08832 : List CellEndpoint := [
  ⟨3338225,3634307⟩,
  ⟨3338161,3634248⟩,
  ⟨3338097,3634189⟩,
  ⟨3338033,3634131⟩,
  ⟨3337968,3634072⟩,
  ⟨3337904,3634014⟩,
  ⟨3337840,3633955⟩,
  ⟨3337776,3633897⟩,
  ⟨3337711,3633838⟩,
  ⟨3337647,3633779⟩,
  ⟨3337583,3633721⟩,
  ⟨3337519,3633662⟩,
  ⟨3337454,3633604⟩,
  ⟨3337390,3633545⟩,
  ⟨3337326,3633487⟩,
  ⟨3337262,3633428⟩,
  ⟨3337198,3633370⟩,
  ⟨3337133,3633311⟩,
  ⟨3337069,3633253⟩,
  ⟨3337005,3633194⟩,
  ⟨3336941,3633136⟩,
  ⟨3336877,3633077⟩,
  ⟨3336813,3633019⟩,
  ⟨3336748,3632960⟩,
  ⟨3336684,3632902⟩,
  ⟨3336620,3632843⟩,
  ⟨3336556,3632785⟩,
  ⟨3336492,3632726⟩,
  ⟨3336428,3632668⟩,
  ⟨3336364,3632610⟩,
  ⟨3336300,3632551⟩,
  ⟨3336236,3632493⟩
]

theorem screenA101300Block08800_08832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08800 screenA101300Boundary08832 screenA101300Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8800 screenA101300Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08832_08864 : List CellEndpoint := [
  ⟨3336171,3632434⟩,
  ⟨3336107,3632376⟩,
  ⟨3336043,3632317⟩,
  ⟨3335979,3632259⟩,
  ⟨3335915,3632201⟩,
  ⟨3335851,3632142⟩,
  ⟨3335787,3632084⟩,
  ⟨3335723,3632026⟩,
  ⟨3335659,3631967⟩,
  ⟨3335595,3631909⟩,
  ⟨3335531,3631850⟩,
  ⟨3335467,3631792⟩,
  ⟨3335403,3631734⟩,
  ⟨3335339,3631675⟩,
  ⟨3335275,3631617⟩,
  ⟨3335211,3631559⟩,
  ⟨3335147,3631500⟩,
  ⟨3335083,3631442⟩,
  ⟨3335019,3631384⟩,
  ⟨3334955,3631325⟩,
  ⟨3334891,3631267⟩,
  ⟨3334827,3631209⟩,
  ⟨3334763,3631151⟩,
  ⟨3334699,3631092⟩,
  ⟨3334635,3631034⟩,
  ⟨3334571,3630976⟩,
  ⟨3334507,3630917⟩,
  ⟨3334443,3630859⟩,
  ⟨3334379,3630801⟩,
  ⟨3334315,3630743⟩,
  ⟨3334251,3630684⟩,
  ⟨3334187,3630626⟩
]

theorem screenA101300Block08832_08864 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08832 screenA101300Boundary08864 screenA101300Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8832 screenA101300Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08864_08896 : List CellEndpoint := [
  ⟨3334123,3630568⟩,
  ⟨3334059,3630510⟩,
  ⟨3333996,3630451⟩,
  ⟨3333932,3630393⟩,
  ⟨3333868,3630335⟩,
  ⟨3333804,3630277⟩,
  ⟨3333740,3630219⟩,
  ⟨3333676,3630160⟩,
  ⟨3333612,3630102⟩,
  ⟨3333548,3630044⟩,
  ⟨3333485,3629986⟩,
  ⟨3333421,3629928⟩,
  ⟨3333357,3629870⟩,
  ⟨3333293,3629811⟩,
  ⟨3333229,3629753⟩,
  ⟨3333165,3629695⟩,
  ⟨3333102,3629637⟩,
  ⟨3333038,3629579⟩,
  ⟨3332974,3629521⟩,
  ⟨3332910,3629463⟩,
  ⟨3332846,3629404⟩,
  ⟨3332783,3629346⟩,
  ⟨3332719,3629288⟩,
  ⟨3332655,3629230⟩,
  ⟨3332591,3629172⟩,
  ⟨3332528,3629114⟩,
  ⟨3332464,3629056⟩,
  ⟨3332400,3628998⟩,
  ⟨3332336,3628940⟩,
  ⟨3332273,3628882⟩,
  ⟨3332209,3628824⟩,
  ⟨3332145,3628765⟩
]

theorem screenA101300Block08864_08896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08864 screenA101300Boundary08896 screenA101300Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8864 screenA101300Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08896_08928 : List CellEndpoint := [
  ⟨3332081,3628707⟩,
  ⟨3332018,3628649⟩,
  ⟨3331954,3628591⟩,
  ⟨3331890,3628533⟩,
  ⟨3331827,3628475⟩,
  ⟨3331763,3628417⟩,
  ⟨3331699,3628359⟩,
  ⟨3331635,3628301⟩,
  ⟨3331572,3628243⟩,
  ⟨3331508,3628185⟩,
  ⟨3331444,3628127⟩,
  ⟨3331381,3628069⟩,
  ⟨3331317,3628011⟩,
  ⟨3331253,3627953⟩,
  ⟨3331190,3627895⟩,
  ⟨3331126,3627837⟩,
  ⟨3331062,3627779⟩,
  ⟨3330999,3627721⟩,
  ⟨3330935,3627663⟩,
  ⟨3330872,3627606⟩,
  ⟨3330808,3627548⟩,
  ⟨3330744,3627490⟩,
  ⟨3330681,3627432⟩,
  ⟨3330617,3627374⟩,
  ⟨3330554,3627316⟩,
  ⟨3330490,3627258⟩,
  ⟨3330426,3627200⟩,
  ⟨3330363,3627142⟩,
  ⟨3330299,3627084⟩,
  ⟨3330236,3627026⟩,
  ⟨3330172,3626969⟩,
  ⟨3330109,3626911⟩
]

theorem screenA101300Block08896_08928 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08896 screenA101300Boundary08928 screenA101300Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8896 screenA101300Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08928_08960 : List CellEndpoint := [
  ⟨3330045,3626853⟩,
  ⟨3329981,3626795⟩,
  ⟨3329918,3626737⟩,
  ⟨3329854,3626679⟩,
  ⟨3329791,3626621⟩,
  ⟨3329727,3626564⟩,
  ⟨3329664,3626506⟩,
  ⟨3329600,3626448⟩,
  ⟨3329537,3626390⟩,
  ⟨3329473,3626332⟩,
  ⟨3329410,3626274⟩,
  ⟨3329346,3626217⟩,
  ⟨3329283,3626159⟩,
  ⟨3329219,3626101⟩,
  ⟨3329156,3626043⟩,
  ⟨3329092,3625985⟩,
  ⟨3329029,3625928⟩,
  ⟨3328965,3625870⟩,
  ⟨3328902,3625812⟩,
  ⟨3328839,3625754⟩,
  ⟨3328775,3625697⟩,
  ⟨3328712,3625639⟩,
  ⟨3328648,3625581⟩,
  ⟨3328585,3625523⟩,
  ⟨3328521,3625466⟩,
  ⟨3328458,3625408⟩,
  ⟨3328395,3625350⟩,
  ⟨3328331,3625292⟩,
  ⟨3328268,3625235⟩,
  ⟨3328204,3625177⟩,
  ⟨3328141,3625119⟩,
  ⟨3328078,3625062⟩
]

theorem screenA101300Block08928_08960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08928 screenA101300Boundary08960 screenA101300Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8928 screenA101300Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08960_08992 : List CellEndpoint := [
  ⟨3328014,3625004⟩,
  ⟨3327951,3624946⟩,
  ⟨3327888,3624889⟩,
  ⟨3327824,3624831⟩,
  ⟨3327761,3624773⟩,
  ⟨3327697,3624716⟩,
  ⟨3327634,3624658⟩,
  ⟨3327571,3624600⟩,
  ⟨3327507,3624543⟩,
  ⟨3327444,3624485⟩,
  ⟨3327381,3624427⟩,
  ⟨3327318,3624370⟩,
  ⟨3327254,3624312⟩,
  ⟨3327191,3624255⟩,
  ⟨3327128,3624197⟩,
  ⟨3327064,3624139⟩,
  ⟨3327001,3624082⟩,
  ⟨3326938,3624024⟩,
  ⟨3326875,3623967⟩,
  ⟨3326811,3623909⟩,
  ⟨3326748,3623851⟩,
  ⟨3326685,3623794⟩,
  ⟨3326622,3623736⟩,
  ⟨3326558,3623679⟩,
  ⟨3326495,3623621⟩,
  ⟨3326432,3623564⟩,
  ⟨3326369,3623506⟩,
  ⟨3326305,3623448⟩,
  ⟨3326242,3623391⟩,
  ⟨3326179,3623333⟩,
  ⟨3326116,3623276⟩,
  ⟨3326053,3623218⟩
]

theorem screenA101300Block08960_08992 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08960 screenA101300Boundary08992 screenA101300Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8960 screenA101300Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08992_09024 : List CellEndpoint := [
  ⟨3325989,3623161⟩,
  ⟨3325926,3623103⟩,
  ⟨3325863,3623046⟩,
  ⟨3325800,3622988⟩,
  ⟨3325737,3622931⟩,
  ⟨3325673,3622873⟩,
  ⟨3325610,3622816⟩,
  ⟨3325547,3622758⟩,
  ⟨3325484,3622701⟩,
  ⟨3325421,3622644⟩,
  ⟨3325358,3622586⟩,
  ⟨3325295,3622529⟩,
  ⟨3325232,3622471⟩,
  ⟨3325168,3622414⟩,
  ⟨3325105,3622356⟩,
  ⟨3325042,3622299⟩,
  ⟨3324979,3622241⟩,
  ⟨3324916,3622184⟩,
  ⟨3324853,3622127⟩,
  ⟨3324790,3622069⟩,
  ⟨3324727,3622012⟩,
  ⟨3324664,3621954⟩,
  ⟨3324601,3621897⟩,
  ⟨3324537,3621840⟩,
  ⟨3324474,3621782⟩,
  ⟨3324411,3621725⟩,
  ⟨3324348,3621668⟩,
  ⟨3324285,3621610⟩,
  ⟨3324222,3621553⟩,
  ⟨3324159,3621496⟩,
  ⟨3324096,3621438⟩,
  ⟨3324033,3621381⟩
]

theorem screenA101300Block08992_09024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08992 screenA101300Boundary09024 screenA101300Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8992 screenA101300Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09024_09056 : List CellEndpoint := [
  ⟨3323970,3621324⟩,
  ⟨3323907,3621266⟩,
  ⟨3323844,3621209⟩,
  ⟨3323781,3621152⟩,
  ⟨3323718,3621094⟩,
  ⟨3323655,3621037⟩,
  ⟨3323592,3620980⟩,
  ⟨3323529,3620922⟩,
  ⟨3323466,3620865⟩,
  ⟨3323403,3620808⟩,
  ⟨3323340,3620750⟩,
  ⟨3323277,3620693⟩,
  ⟨3323214,3620636⟩,
  ⟨3323151,3620579⟩,
  ⟨3323088,3620521⟩,
  ⟨3323026,3620464⟩,
  ⟨3322963,3620407⟩,
  ⟨3322900,3620350⟩,
  ⟨3322837,3620292⟩,
  ⟨3322774,3620235⟩,
  ⟨3322711,3620178⟩,
  ⟨3322648,3620121⟩,
  ⟨3322585,3620064⟩,
  ⟨3322522,3620006⟩,
  ⟨3322459,3619949⟩,
  ⟨3322396,3619892⟩,
  ⟨3322334,3619835⟩,
  ⟨3322271,3619778⟩,
  ⟨3322208,3619720⟩,
  ⟨3322145,3619663⟩,
  ⟨3322082,3619606⟩,
  ⟨3322019,3619549⟩
]

theorem screenA101300Block09024_09056 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09024 screenA101300Boundary09056 screenA101300Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9024 screenA101300Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09056_09088 : List CellEndpoint := [
  ⟨3321956,3619492⟩,
  ⟨3321894,3619435⟩,
  ⟨3321831,3619378⟩,
  ⟨3321768,3619320⟩,
  ⟨3321705,3619263⟩,
  ⟨3321642,3619206⟩,
  ⟨3321579,3619149⟩,
  ⟨3321517,3619092⟩,
  ⟨3321454,3619035⟩,
  ⟨3321391,3618978⟩,
  ⟨3321328,3618921⟩,
  ⟨3321265,3618863⟩,
  ⟨3321203,3618806⟩,
  ⟨3321140,3618749⟩,
  ⟨3321077,3618692⟩,
  ⟨3321014,3618635⟩,
  ⟨3320952,3618578⟩,
  ⟨3320889,3618521⟩,
  ⟨3320826,3618464⟩,
  ⟨3320763,3618407⟩,
  ⟨3320701,3618350⟩,
  ⟨3320638,3618293⟩,
  ⟨3320575,3618236⟩,
  ⟨3320512,3618179⟩,
  ⟨3320450,3618122⟩,
  ⟨3320387,3618065⟩,
  ⟨3320324,3618008⟩,
  ⟨3320262,3617951⟩,
  ⟨3320199,3617894⟩,
  ⟨3320136,3617837⟩,
  ⟨3320074,3617780⟩,
  ⟨3320011,3617723⟩
]

theorem screenA101300Block09056_09088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09056 screenA101300Boundary09088 screenA101300Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9056 screenA101300Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09088_09120 : List CellEndpoint := [
  ⟨3319948,3617666⟩,
  ⟨3319886,3617609⟩,
  ⟨3319823,3617552⟩,
  ⟨3319760,3617495⟩,
  ⟨3319698,3617438⟩,
  ⟨3319635,3617381⟩,
  ⟨3319572,3617324⟩,
  ⟨3319510,3617267⟩,
  ⟨3319447,3617210⟩,
  ⟨3319384,3617153⟩,
  ⟨3319322,3617096⟩,
  ⟨3319259,3617039⟩,
  ⟨3319197,3616982⟩,
  ⟨3319134,3616926⟩,
  ⟨3319071,3616869⟩,
  ⟨3319009,3616812⟩,
  ⟨3318946,3616755⟩,
  ⟨3318884,3616698⟩,
  ⟨3318821,3616641⟩,
  ⟨3318759,3616584⟩,
  ⟨3318696,3616527⟩,
  ⟨3318633,3616470⟩,
  ⟨3318571,3616414⟩,
  ⟨3318508,3616357⟩,
  ⟨3318446,3616300⟩,
  ⟨3318383,3616243⟩,
  ⟨3318321,3616186⟩,
  ⟨3318258,3616129⟩,
  ⟨3318196,3616073⟩,
  ⟨3318133,3616016⟩,
  ⟨3318071,3615959⟩,
  ⟨3318008,3615902⟩
]

theorem screenA101300Block09088_09120 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09088 screenA101300Boundary09120 screenA101300Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9088 screenA101300Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09120_09152 : List CellEndpoint := [
  ⟨3317946,3615845⟩,
  ⟨3317883,3615789⟩,
  ⟨3317821,3615732⟩,
  ⟨3317758,3615675⟩,
  ⟨3317696,3615618⟩,
  ⟨3317633,3615561⟩,
  ⟨3317571,3615505⟩,
  ⟨3317508,3615448⟩,
  ⟨3317446,3615391⟩,
  ⟨3317384,3615334⟩,
  ⟨3317321,3615278⟩,
  ⟨3317259,3615221⟩,
  ⟨3317196,3615164⟩,
  ⟨3317134,3615107⟩,
  ⟨3317071,3615051⟩,
  ⟨3317009,3614994⟩,
  ⟨3316947,3614937⟩,
  ⟨3316884,3614881⟩,
  ⟨3316822,3614824⟩,
  ⟨3316759,3614767⟩,
  ⟨3316697,3614710⟩,
  ⟨3316635,3614654⟩,
  ⟨3316572,3614597⟩,
  ⟨3316510,3614540⟩,
  ⟨3316447,3614484⟩,
  ⟨3316385,3614427⟩,
  ⟨3316323,3614370⟩,
  ⟨3316260,3614314⟩,
  ⟨3316198,3614257⟩,
  ⟨3316136,3614200⟩,
  ⟨3316073,3614144⟩,
  ⟨3316011,3614087⟩
]

theorem screenA101300Block09120_09152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09120 screenA101300Boundary09152 screenA101300Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9120 screenA101300Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09152_09184 : List CellEndpoint := [
  ⟨3315949,3614030⟩,
  ⟨3315886,3613974⟩,
  ⟨3315824,3613917⟩,
  ⟨3315762,3613861⟩,
  ⟨3315699,3613804⟩,
  ⟨3315637,3613747⟩,
  ⟨3315575,3613691⟩,
  ⟨3315513,3613634⟩,
  ⟨3315450,3613578⟩,
  ⟨3315388,3613521⟩,
  ⟨3315326,3613464⟩,
  ⟨3315263,3613408⟩,
  ⟨3315201,3613351⟩,
  ⟨3315139,3613295⟩,
  ⟨3315077,3613238⟩,
  ⟨3315014,3613182⟩,
  ⟨3314952,3613125⟩,
  ⟨3314890,3613069⟩,
  ⟨3314828,3613012⟩,
  ⟨3314766,3612956⟩,
  ⟨3314703,3612899⟩,
  ⟨3314641,3612842⟩,
  ⟨3314579,3612786⟩,
  ⟨3314517,3612729⟩,
  ⟨3314454,3612673⟩,
  ⟨3314392,3612616⟩,
  ⟨3314330,3612560⟩,
  ⟨3314268,3612503⟩,
  ⟨3314206,3612447⟩,
  ⟨3314144,3612391⟩,
  ⟨3314081,3612334⟩,
  ⟨3314019,3612278⟩
]

theorem screenA101300Block09152_09184 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09152 screenA101300Boundary09184 screenA101300Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9152 screenA101300Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows09184_09216 : List CellEndpoint := [
  ⟨3313957,3612221⟩,
  ⟨3313895,3612165⟩,
  ⟨3313833,3612108⟩,
  ⟨3313771,3612052⟩,
  ⟨3313708,3611995⟩,
  ⟨3313646,3611939⟩,
  ⟨3313584,3611883⟩,
  ⟨3313522,3611826⟩,
  ⟨3313460,3611770⟩,
  ⟨3313398,3611713⟩,
  ⟨3313336,3611657⟩,
  ⟨3313274,3611600⟩,
  ⟨3313212,3611544⟩,
  ⟨3313149,3611488⟩,
  ⟨3313087,3611431⟩,
  ⟨3313025,3611375⟩,
  ⟨3312963,3611319⟩,
  ⟨3312901,3611262⟩,
  ⟨3312839,3611206⟩,
  ⟨3312777,3611149⟩,
  ⟨3312715,3611093⟩,
  ⟨3312653,3611037⟩,
  ⟨3312591,3610980⟩,
  ⟨3312529,3610924⟩,
  ⟨3312467,3610868⟩,
  ⟨3312405,3610811⟩,
  ⟨3312343,3610755⟩,
  ⟨3312281,3610699⟩,
  ⟨3312219,3610642⟩,
  ⟨3312157,3610586⟩,
  ⟨3312095,3610530⟩,
  ⟨3312033,3610474⟩
]

theorem screenA101300Block09184_09216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09184 screenA101300Boundary09216 screenA101300Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 9184 screenA101300Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08704_08768 : List CellEndpoint := screenA101300Rows08704_08736++screenA101300Rows08736_08768
theorem screenA101300Block08704_08768 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08704 screenA101300Boundary08768 screenA101300Rows08704_08768 :=
  screenA101300Block08704_08736.append screenA101300Block08736_08768

def screenA101300Rows08768_08832 : List CellEndpoint := screenA101300Rows08768_08800++screenA101300Rows08800_08832
theorem screenA101300Block08768_08832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08768 screenA101300Boundary08832 screenA101300Rows08768_08832 :=
  screenA101300Block08768_08800.append screenA101300Block08800_08832

def screenA101300Rows08704_08832 : List CellEndpoint := screenA101300Rows08704_08768++screenA101300Rows08768_08832
theorem screenA101300Block08704_08832 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08704 screenA101300Boundary08832 screenA101300Rows08704_08832 :=
  screenA101300Block08704_08768.append screenA101300Block08768_08832

def screenA101300Rows08832_08896 : List CellEndpoint := screenA101300Rows08832_08864++screenA101300Rows08864_08896
theorem screenA101300Block08832_08896 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08832 screenA101300Boundary08896 screenA101300Rows08832_08896 :=
  screenA101300Block08832_08864.append screenA101300Block08864_08896

def screenA101300Rows08896_08960 : List CellEndpoint := screenA101300Rows08896_08928++screenA101300Rows08928_08960
theorem screenA101300Block08896_08960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08896 screenA101300Boundary08960 screenA101300Rows08896_08960 :=
  screenA101300Block08896_08928.append screenA101300Block08928_08960

def screenA101300Rows08832_08960 : List CellEndpoint := screenA101300Rows08832_08896++screenA101300Rows08896_08960
theorem screenA101300Block08832_08960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08832 screenA101300Boundary08960 screenA101300Rows08832_08960 :=
  screenA101300Block08832_08896.append screenA101300Block08896_08960

def screenA101300Rows08704_08960 : List CellEndpoint := screenA101300Rows08704_08832++screenA101300Rows08832_08960
theorem screenA101300Block08704_08960 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08704 screenA101300Boundary08960 screenA101300Rows08704_08960 :=
  screenA101300Block08704_08832.append screenA101300Block08832_08960

def screenA101300Rows08960_09024 : List CellEndpoint := screenA101300Rows08960_08992++screenA101300Rows08992_09024
theorem screenA101300Block08960_09024 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08960 screenA101300Boundary09024 screenA101300Rows08960_09024 :=
  screenA101300Block08960_08992.append screenA101300Block08992_09024

def screenA101300Rows09024_09088 : List CellEndpoint := screenA101300Rows09024_09056++screenA101300Rows09056_09088
theorem screenA101300Block09024_09088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09024 screenA101300Boundary09088 screenA101300Rows09024_09088 :=
  screenA101300Block09024_09056.append screenA101300Block09056_09088

def screenA101300Rows08960_09088 : List CellEndpoint := screenA101300Rows08960_09024++screenA101300Rows09024_09088
theorem screenA101300Block08960_09088 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08960 screenA101300Boundary09088 screenA101300Rows08960_09088 :=
  screenA101300Block08960_09024.append screenA101300Block09024_09088

def screenA101300Rows09088_09152 : List CellEndpoint := screenA101300Rows09088_09120++screenA101300Rows09120_09152
theorem screenA101300Block09088_09152 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09088 screenA101300Boundary09152 screenA101300Rows09088_09152 :=
  screenA101300Block09088_09120.append screenA101300Block09120_09152

def screenA101300Rows09152_09216 : List CellEndpoint := screenA101300Rows09152_09184++screenA101300Rows09184_09216
theorem screenA101300Block09152_09216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09152 screenA101300Boundary09216 screenA101300Rows09152_09216 :=
  screenA101300Block09152_09184.append screenA101300Block09184_09216

def screenA101300Rows09088_09216 : List CellEndpoint := screenA101300Rows09088_09152++screenA101300Rows09152_09216
theorem screenA101300Block09088_09216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary09088 screenA101300Boundary09216 screenA101300Rows09088_09216 :=
  screenA101300Block09088_09152.append screenA101300Block09152_09216

def screenA101300Rows08960_09216 : List CellEndpoint := screenA101300Rows08960_09088++screenA101300Rows09088_09216
theorem screenA101300Block08960_09216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08960 screenA101300Boundary09216 screenA101300Rows08960_09216 :=
  screenA101300Block08960_09088.append screenA101300Block09088_09216

def screenA101300Rows08704_09216 : List CellEndpoint := screenA101300Rows08704_08960++screenA101300Rows08960_09216
theorem screenA101300Block08704_09216 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08704 screenA101300Boundary09216 screenA101300Rows08704_09216 :=
  screenA101300Block08704_08960.append screenA101300Block08960_09216

end V8.RealModel.ScreenGrid
