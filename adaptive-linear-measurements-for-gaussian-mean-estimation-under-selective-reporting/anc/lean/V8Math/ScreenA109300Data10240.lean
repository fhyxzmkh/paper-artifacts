import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows10240_10272 : List CellEndpoint := [
  ⟨3273481,3575577⟩,
  ⟨3273425,3575526⟩,
  ⟨3273368,3575474⟩,
  ⟨3273311,3575423⟩,
  ⟨3273255,3575372⟩,
  ⟨3273198,3575321⟩,
  ⟨3273142,3575270⟩,
  ⟨3273085,3575219⟩,
  ⟨3273028,3575168⟩,
  ⟨3272972,3575117⟩,
  ⟨3272915,3575066⟩,
  ⟨3272859,3575015⟩,
  ⟨3272802,3574964⟩,
  ⟨3272745,3574913⟩,
  ⟨3272689,3574862⟩,
  ⟨3272632,3574811⟩,
  ⟨3272576,3574760⟩,
  ⟨3272519,3574709⟩,
  ⟨3272463,3574658⟩,
  ⟨3272406,3574607⟩,
  ⟨3272350,3574556⟩,
  ⟨3272293,3574505⟩,
  ⟨3272236,3574454⟩,
  ⟨3272180,3574403⟩,
  ⟨3272123,3574352⟩,
  ⟨3272067,3574301⟩,
  ⟨3272010,3574250⟩,
  ⟨3271954,3574199⟩,
  ⟨3271897,3574148⟩,
  ⟨3271841,3574097⟩,
  ⟨3271784,3574046⟩,
  ⟨3271728,3573995⟩
]

theorem screenA109300Block10240_10272 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary10272 screenA109300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10240 screenA109300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10272_10304 : List CellEndpoint := [
  ⟨3271671,3573944⟩,
  ⟨3271615,3573893⟩,
  ⟨3271558,3573842⟩,
  ⟨3271502,3573791⟩,
  ⟨3271445,3573740⟩,
  ⟨3271389,3573689⟩,
  ⟨3271332,3573638⟩,
  ⟨3271276,3573587⟩,
  ⟨3271219,3573536⟩,
  ⟨3271163,3573486⟩,
  ⟨3271107,3573435⟩,
  ⟨3271050,3573384⟩,
  ⟨3270994,3573333⟩,
  ⟨3270937,3573282⟩,
  ⟨3270881,3573231⟩,
  ⟨3270824,3573180⟩,
  ⟨3270768,3573129⟩,
  ⟨3270711,3573078⟩,
  ⟨3270655,3573027⟩,
  ⟨3270599,3572977⟩,
  ⟨3270542,3572926⟩,
  ⟨3270486,3572875⟩,
  ⟨3270429,3572824⟩,
  ⟨3270373,3572773⟩,
  ⟨3270317,3572722⟩,
  ⟨3270260,3572671⟩,
  ⟨3270204,3572621⟩,
  ⟨3270147,3572570⟩,
  ⟨3270091,3572519⟩,
  ⟨3270035,3572468⟩,
  ⟨3269978,3572417⟩,
  ⟨3269922,3572366⟩
]

theorem screenA109300Block10272_10304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10272 screenA109300Boundary10304 screenA109300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10272 screenA109300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10304_10336 : List CellEndpoint := [
  ⟨3269866,3572316⟩,
  ⟨3269809,3572265⟩,
  ⟨3269753,3572214⟩,
  ⟨3269696,3572163⟩,
  ⟨3269640,3572112⟩,
  ⟨3269584,3572062⟩,
  ⟨3269527,3572011⟩,
  ⟨3269471,3571960⟩,
  ⟨3269415,3571909⟩,
  ⟨3269358,3571858⟩,
  ⟨3269302,3571808⟩,
  ⟨3269246,3571757⟩,
  ⟨3269189,3571706⟩,
  ⟨3269133,3571655⟩,
  ⟨3269077,3571605⟩,
  ⟨3269020,3571554⟩,
  ⟨3268964,3571503⟩,
  ⟨3268908,3571452⟩,
  ⟨3268852,3571402⟩,
  ⟨3268795,3571351⟩,
  ⟨3268739,3571300⟩,
  ⟨3268683,3571249⟩,
  ⟨3268627,3571199⟩,
  ⟨3268570,3571148⟩,
  ⟨3268514,3571097⟩,
  ⟨3268458,3571047⟩,
  ⟨3268401,3570996⟩,
  ⟨3268345,3570945⟩,
  ⟨3268289,3570894⟩,
  ⟨3268233,3570844⟩,
  ⟨3268176,3570793⟩,
  ⟨3268120,3570742⟩
]

theorem screenA109300Block10304_10336 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10304 screenA109300Boundary10336 screenA109300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10304 screenA109300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10336_10368 : List CellEndpoint := [
  ⟨3268064,3570692⟩,
  ⟨3268008,3570641⟩,
  ⟨3267952,3570590⟩,
  ⟨3267895,3570540⟩,
  ⟨3267839,3570489⟩,
  ⟨3267783,3570438⟩,
  ⟨3267727,3570388⟩,
  ⟨3267671,3570337⟩,
  ⟨3267614,3570286⟩,
  ⟨3267558,3570236⟩,
  ⟨3267502,3570185⟩,
  ⟨3267446,3570134⟩,
  ⟨3267390,3570084⟩,
  ⟨3267333,3570033⟩,
  ⟨3267277,3569983⟩,
  ⟨3267221,3569932⟩,
  ⟨3267165,3569881⟩,
  ⟨3267109,3569831⟩,
  ⟨3267053,3569780⟩,
  ⟨3266996,3569730⟩,
  ⟨3266940,3569679⟩,
  ⟨3266884,3569628⟩,
  ⟨3266828,3569578⟩,
  ⟨3266772,3569527⟩,
  ⟨3266716,3569477⟩,
  ⟨3266660,3569426⟩,
  ⟨3266604,3569375⟩,
  ⟨3266547,3569325⟩,
  ⟨3266491,3569274⟩,
  ⟨3266435,3569224⟩,
  ⟨3266379,3569173⟩,
  ⟨3266323,3569123⟩
]

theorem screenA109300Block10336_10368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10336 screenA109300Boundary10368 screenA109300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10336 screenA109300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10368_10400 : List CellEndpoint := [
  ⟨3266267,3569072⟩,
  ⟨3266211,3569022⟩,
  ⟨3266155,3568971⟩,
  ⟨3266099,3568921⟩,
  ⟨3266043,3568870⟩,
  ⟨3265987,3568819⟩,
  ⟨3265930,3568769⟩,
  ⟨3265874,3568718⟩,
  ⟨3265818,3568668⟩,
  ⟨3265762,3568617⟩,
  ⟨3265706,3568567⟩,
  ⟨3265650,3568516⟩,
  ⟨3265594,3568466⟩,
  ⟨3265538,3568415⟩,
  ⟨3265482,3568365⟩,
  ⟨3265426,3568314⟩,
  ⟨3265370,3568264⟩,
  ⟨3265314,3568214⟩,
  ⟨3265258,3568163⟩,
  ⟨3265202,3568113⟩,
  ⟨3265146,3568062⟩,
  ⟨3265090,3568012⟩,
  ⟨3265034,3567961⟩,
  ⟨3264978,3567911⟩,
  ⟨3264922,3567860⟩,
  ⟨3264866,3567810⟩,
  ⟨3264810,3567759⟩,
  ⟨3264754,3567709⟩,
  ⟨3264698,3567659⟩,
  ⟨3264642,3567608⟩,
  ⟨3264586,3567558⟩,
  ⟨3264530,3567507⟩
]

theorem screenA109300Block10368_10400 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10368 screenA109300Boundary10400 screenA109300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10368 screenA109300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10400_10432 : List CellEndpoint := [
  ⟨3264474,3567457⟩,
  ⟨3264418,3567407⟩,
  ⟨3264362,3567356⟩,
  ⟨3264306,3567306⟩,
  ⟨3264250,3567255⟩,
  ⟨3264194,3567205⟩,
  ⟨3264138,3567155⟩,
  ⟨3264082,3567104⟩,
  ⟨3264026,3567054⟩,
  ⟨3263970,3567003⟩,
  ⟨3263914,3566953⟩,
  ⟨3263859,3566903⟩,
  ⟨3263803,3566852⟩,
  ⟨3263747,3566802⟩,
  ⟨3263691,3566752⟩,
  ⟨3263635,3566701⟩,
  ⟨3263579,3566651⟩,
  ⟨3263523,3566601⟩,
  ⟨3263467,3566550⟩,
  ⟨3263411,3566500⟩,
  ⟨3263355,3566450⟩,
  ⟨3263300,3566399⟩,
  ⟨3263244,3566349⟩,
  ⟨3263188,3566299⟩,
  ⟨3263132,3566248⟩,
  ⟨3263076,3566198⟩,
  ⟨3263020,3566148⟩,
  ⟨3262964,3566097⟩,
  ⟨3262908,3566047⟩,
  ⟨3262853,3565997⟩,
  ⟨3262797,3565947⟩,
  ⟨3262741,3565896⟩
]

theorem screenA109300Block10400_10432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10400 screenA109300Boundary10432 screenA109300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10400 screenA109300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10432_10464 : List CellEndpoint := [
  ⟨3262685,3565846⟩,
  ⟨3262629,3565796⟩,
  ⟨3262573,3565746⟩,
  ⟨3262518,3565695⟩,
  ⟨3262462,3565645⟩,
  ⟨3262406,3565595⟩,
  ⟨3262350,3565544⟩,
  ⟨3262294,3565494⟩,
  ⟨3262239,3565444⟩,
  ⟨3262183,3565394⟩,
  ⟨3262127,3565344⟩,
  ⟨3262071,3565293⟩,
  ⟨3262015,3565243⟩,
  ⟨3261960,3565193⟩,
  ⟨3261904,3565143⟩,
  ⟨3261848,3565092⟩,
  ⟨3261792,3565042⟩,
  ⟨3261737,3564992⟩,
  ⟨3261681,3564942⟩,
  ⟨3261625,3564892⟩,
  ⟨3261569,3564841⟩,
  ⟨3261514,3564791⟩,
  ⟨3261458,3564741⟩,
  ⟨3261402,3564691⟩,
  ⟨3261346,3564641⟩,
  ⟨3261291,3564591⟩,
  ⟨3261235,3564540⟩,
  ⟨3261179,3564490⟩,
  ⟨3261124,3564440⟩,
  ⟨3261068,3564390⟩,
  ⟨3261012,3564340⟩,
  ⟨3260957,3564290⟩
]

theorem screenA109300Block10432_10464 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10432 screenA109300Boundary10464 screenA109300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10432 screenA109300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10464_10496 : List CellEndpoint := [
  ⟨3260901,3564239⟩,
  ⟨3260845,3564189⟩,
  ⟨3260789,3564139⟩,
  ⟨3260734,3564089⟩,
  ⟨3260678,3564039⟩,
  ⟨3260622,3563989⟩,
  ⟨3260567,3563939⟩,
  ⟨3260511,3563889⟩,
  ⟨3260455,3563838⟩,
  ⟨3260400,3563788⟩,
  ⟨3260344,3563738⟩,
  ⟨3260288,3563688⟩,
  ⟨3260233,3563638⟩,
  ⟨3260177,3563588⟩,
  ⟨3260121,3563538⟩,
  ⟨3260066,3563488⟩,
  ⟨3260010,3563438⟩,
  ⟨3259954,3563388⟩,
  ⟨3259899,3563338⟩,
  ⟨3259843,3563288⟩,
  ⟨3259788,3563238⟩,
  ⟨3259732,3563187⟩,
  ⟨3259676,3563137⟩,
  ⟨3259621,3563087⟩,
  ⟨3259565,3563037⟩,
  ⟨3259510,3562987⟩,
  ⟨3259454,3562937⟩,
  ⟨3259398,3562887⟩,
  ⟨3259343,3562837⟩,
  ⟨3259287,3562787⟩,
  ⟨3259232,3562737⟩,
  ⟨3259176,3562687⟩
]

theorem screenA109300Block10464_10496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10464 screenA109300Boundary10496 screenA109300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10464 screenA109300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10496_10528 : List CellEndpoint := [
  ⟨3259120,3562637⟩,
  ⟨3259065,3562587⟩,
  ⟨3259009,3562537⟩,
  ⟨3258954,3562487⟩,
  ⟨3258898,3562437⟩,
  ⟨3258843,3562387⟩,
  ⟨3258787,3562337⟩,
  ⟨3258731,3562287⟩,
  ⟨3258676,3562237⟩,
  ⟨3258620,3562187⟩,
  ⟨3258565,3562137⟩,
  ⟨3258509,3562087⟩,
  ⟨3258454,3562037⟩,
  ⟨3258398,3561987⟩,
  ⟨3258343,3561937⟩,
  ⟨3258287,3561888⟩,
  ⟨3258232,3561838⟩,
  ⟨3258176,3561788⟩,
  ⟨3258121,3561738⟩,
  ⟨3258065,3561688⟩,
  ⟨3258010,3561638⟩,
  ⟨3257954,3561588⟩,
  ⟨3257899,3561538⟩,
  ⟨3257843,3561488⟩,
  ⟨3257788,3561438⟩,
  ⟨3257732,3561388⟩,
  ⟨3257677,3561338⟩,
  ⟨3257621,3561288⟩,
  ⟨3257566,3561239⟩,
  ⟨3257510,3561189⟩,
  ⟨3257455,3561139⟩,
  ⟨3257399,3561089⟩
]

theorem screenA109300Block10496_10528 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10496 screenA109300Boundary10528 screenA109300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10496 screenA109300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10528_10560 : List CellEndpoint := [
  ⟨3257344,3561039⟩,
  ⟨3257289,3560989⟩,
  ⟨3257233,3560939⟩,
  ⟨3257178,3560889⟩,
  ⟨3257122,3560840⟩,
  ⟨3257067,3560790⟩,
  ⟨3257011,3560740⟩,
  ⟨3256956,3560690⟩,
  ⟨3256901,3560640⟩,
  ⟨3256845,3560590⟩,
  ⟨3256790,3560541⟩,
  ⟨3256734,3560491⟩,
  ⟨3256679,3560441⟩,
  ⟨3256624,3560391⟩,
  ⟨3256568,3560341⟩,
  ⟨3256513,3560291⟩,
  ⟨3256457,3560242⟩,
  ⟨3256402,3560192⟩,
  ⟨3256347,3560142⟩,
  ⟨3256291,3560092⟩,
  ⟨3256236,3560042⟩,
  ⟨3256181,3559993⟩,
  ⟨3256125,3559943⟩,
  ⟨3256070,3559893⟩,
  ⟨3256015,3559843⟩,
  ⟨3255959,3559793⟩,
  ⟨3255904,3559744⟩,
  ⟨3255849,3559694⟩,
  ⟨3255793,3559644⟩,
  ⟨3255738,3559594⟩,
  ⟨3255683,3559545⟩,
  ⟨3255627,3559495⟩
]

theorem screenA109300Block10528_10560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10528 screenA109300Boundary10560 screenA109300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10528 screenA109300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10560_10592 : List CellEndpoint := [
  ⟨3255572,3559445⟩,
  ⟨3255517,3559395⟩,
  ⟨3255461,3559346⟩,
  ⟨3255406,3559296⟩,
  ⟨3255351,3559246⟩,
  ⟨3255295,3559197⟩,
  ⟨3255240,3559147⟩,
  ⟨3255185,3559097⟩,
  ⟨3255130,3559047⟩,
  ⟨3255074,3558998⟩,
  ⟨3255019,3558948⟩,
  ⟨3254964,3558898⟩,
  ⟨3254909,3558849⟩,
  ⟨3254853,3558799⟩,
  ⟨3254798,3558749⟩,
  ⟨3254743,3558700⟩,
  ⟨3254687,3558650⟩,
  ⟨3254632,3558600⟩,
  ⟨3254577,3558550⟩,
  ⟨3254522,3558501⟩,
  ⟨3254467,3558451⟩,
  ⟨3254411,3558402⟩,
  ⟨3254356,3558352⟩,
  ⟨3254301,3558302⟩,
  ⟨3254246,3558253⟩,
  ⟨3254190,3558203⟩,
  ⟨3254135,3558153⟩,
  ⟨3254080,3558104⟩,
  ⟨3254025,3558054⟩,
  ⟨3253970,3558004⟩,
  ⟨3253914,3557955⟩,
  ⟨3253859,3557905⟩
]

theorem screenA109300Block10560_10592 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10560 screenA109300Boundary10592 screenA109300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10560 screenA109300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10592_10624 : List CellEndpoint := [
  ⟨3253804,3557856⟩,
  ⟨3253749,3557806⟩,
  ⟨3253694,3557756⟩,
  ⟨3253639,3557707⟩,
  ⟨3253583,3557657⟩,
  ⟨3253528,3557608⟩,
  ⟨3253473,3557558⟩,
  ⟨3253418,3557508⟩,
  ⟨3253363,3557459⟩,
  ⟨3253308,3557409⟩,
  ⟨3253252,3557360⟩,
  ⟨3253197,3557310⟩,
  ⟨3253142,3557260⟩,
  ⟨3253087,3557211⟩,
  ⟨3253032,3557161⟩,
  ⟨3252977,3557112⟩,
  ⟨3252922,3557062⟩,
  ⟨3252867,3557013⟩,
  ⟨3252811,3556963⟩,
  ⟨3252756,3556914⟩,
  ⟨3252701,3556864⟩,
  ⟨3252646,3556815⟩,
  ⟨3252591,3556765⟩,
  ⟨3252536,3556716⟩,
  ⟨3252481,3556666⟩,
  ⟨3252426,3556617⟩,
  ⟨3252371,3556567⟩,
  ⟨3252315,3556517⟩,
  ⟨3252260,3556468⟩,
  ⟨3252205,3556418⟩,
  ⟨3252150,3556369⟩,
  ⟨3252095,3556320⟩
]

theorem screenA109300Block10592_10624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10592 screenA109300Boundary10624 screenA109300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10592 screenA109300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10624_10656 : List CellEndpoint := [
  ⟨3252040,3556270⟩,
  ⟨3251985,3556221⟩,
  ⟨3251930,3556171⟩,
  ⟨3251875,3556122⟩,
  ⟨3251820,3556072⟩,
  ⟨3251765,3556023⟩,
  ⟨3251710,3555973⟩,
  ⟨3251655,3555924⟩,
  ⟨3251600,3555874⟩,
  ⟨3251545,3555825⟩,
  ⟨3251490,3555775⟩,
  ⟨3251435,3555726⟩,
  ⟨3251380,3555677⟩,
  ⟨3251325,3555627⟩,
  ⟨3251270,3555578⟩,
  ⟨3251215,3555528⟩,
  ⟨3251160,3555479⟩,
  ⟨3251105,3555429⟩,
  ⟨3251050,3555380⟩,
  ⟨3250995,3555331⟩,
  ⟨3250940,3555281⟩,
  ⟨3250885,3555232⟩,
  ⟨3250830,3555182⟩,
  ⟨3250775,3555133⟩,
  ⟨3250720,3555084⟩,
  ⟨3250665,3555034⟩,
  ⟨3250610,3554985⟩,
  ⟨3250555,3554936⟩,
  ⟨3250500,3554886⟩,
  ⟨3250445,3554837⟩,
  ⟨3250390,3554787⟩,
  ⟨3250335,3554738⟩
]

theorem screenA109300Block10624_10656 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10624 screenA109300Boundary10656 screenA109300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10624 screenA109300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10656_10688 : List CellEndpoint := [
  ⟨3250280,3554689⟩,
  ⟨3250225,3554639⟩,
  ⟨3250170,3554590⟩,
  ⟨3250115,3554541⟩,
  ⟨3250060,3554491⟩,
  ⟨3250006,3554442⟩,
  ⟨3249951,3554393⟩,
  ⟨3249896,3554343⟩,
  ⟨3249841,3554294⟩,
  ⟨3249786,3554245⟩,
  ⟨3249731,3554195⟩,
  ⟨3249676,3554146⟩,
  ⟨3249621,3554097⟩,
  ⟨3249566,3554047⟩,
  ⟨3249511,3553998⟩,
  ⟨3249457,3553949⟩,
  ⟨3249402,3553900⟩,
  ⟨3249347,3553850⟩,
  ⟨3249292,3553801⟩,
  ⟨3249237,3553752⟩,
  ⟨3249182,3553702⟩,
  ⟨3249127,3553653⟩,
  ⟨3249073,3553604⟩,
  ⟨3249018,3553555⟩,
  ⟨3248963,3553505⟩,
  ⟨3248908,3553456⟩,
  ⟨3248853,3553407⟩,
  ⟨3248798,3553358⟩,
  ⟨3248744,3553308⟩,
  ⟨3248689,3553259⟩,
  ⟨3248634,3553210⟩,
  ⟨3248579,3553161⟩
]

theorem screenA109300Block10656_10688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10656 screenA109300Boundary10688 screenA109300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10656 screenA109300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10688_10720 : List CellEndpoint := [
  ⟨3248524,3553111⟩,
  ⟨3248470,3553062⟩,
  ⟨3248415,3553013⟩,
  ⟨3248360,3552964⟩,
  ⟨3248305,3552915⟩,
  ⟨3248250,3552865⟩,
  ⟨3248196,3552816⟩,
  ⟨3248141,3552767⟩,
  ⟨3248086,3552718⟩,
  ⟨3248031,3552669⟩,
  ⟨3247976,3552619⟩,
  ⟨3247922,3552570⟩,
  ⟨3247867,3552521⟩,
  ⟨3247812,3552472⟩,
  ⟨3247757,3552423⟩,
  ⟨3247703,3552374⟩,
  ⟨3247648,3552324⟩,
  ⟨3247593,3552275⟩,
  ⟨3247538,3552226⟩,
  ⟨3247484,3552177⟩,
  ⟨3247429,3552128⟩,
  ⟨3247374,3552079⟩,
  ⟨3247320,3552030⟩,
  ⟨3247265,3551980⟩,
  ⟨3247210,3551931⟩,
  ⟨3247155,3551882⟩,
  ⟨3247101,3551833⟩,
  ⟨3247046,3551784⟩,
  ⟨3246991,3551735⟩,
  ⟨3246937,3551686⟩,
  ⟨3246882,3551637⟩,
  ⟨3246827,3551587⟩
]

theorem screenA109300Block10688_10720 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10688 screenA109300Boundary10720 screenA109300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10688 screenA109300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10720_10752 : List CellEndpoint := [
  ⟨3246773,3551538⟩,
  ⟨3246718,3551489⟩,
  ⟨3246663,3551440⟩,
  ⟨3246608,3551391⟩,
  ⟨3246554,3551342⟩,
  ⟨3246499,3551293⟩,
  ⟨3246444,3551244⟩,
  ⟨3246390,3551195⟩,
  ⟨3246335,3551146⟩,
  ⟨3246281,3551097⟩,
  ⟨3246226,3551048⟩,
  ⟨3246171,3550999⟩,
  ⟨3246117,3550949⟩,
  ⟨3246062,3550900⟩,
  ⟨3246007,3550851⟩,
  ⟨3245953,3550802⟩,
  ⟨3245898,3550753⟩,
  ⟨3245843,3550704⟩,
  ⟨3245789,3550655⟩,
  ⟨3245734,3550606⟩,
  ⟨3245680,3550557⟩,
  ⟨3245625,3550508⟩,
  ⟨3245570,3550459⟩,
  ⟨3245516,3550410⟩,
  ⟨3245461,3550361⟩,
  ⟨3245407,3550312⟩,
  ⟨3245352,3550263⟩,
  ⟨3245297,3550214⟩,
  ⟨3245243,3550165⟩,
  ⟨3245188,3550116⟩,
  ⟨3245134,3550067⟩,
  ⟨3245079,3550018⟩
]

theorem screenA109300Block10720_10752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10720 screenA109300Boundary10752 screenA109300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 10720 screenA109300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows10240_10304 : List CellEndpoint := screenA109300Rows10240_10272++screenA109300Rows10272_10304
theorem screenA109300Block10240_10304 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary10304 screenA109300Rows10240_10304 :=
  screenA109300Block10240_10272.append screenA109300Block10272_10304

def screenA109300Rows10304_10368 : List CellEndpoint := screenA109300Rows10304_10336++screenA109300Rows10336_10368
theorem screenA109300Block10304_10368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10304 screenA109300Boundary10368 screenA109300Rows10304_10368 :=
  screenA109300Block10304_10336.append screenA109300Block10336_10368

def screenA109300Rows10240_10368 : List CellEndpoint := screenA109300Rows10240_10304++screenA109300Rows10304_10368
theorem screenA109300Block10240_10368 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary10368 screenA109300Rows10240_10368 :=
  screenA109300Block10240_10304.append screenA109300Block10304_10368

def screenA109300Rows10368_10432 : List CellEndpoint := screenA109300Rows10368_10400++screenA109300Rows10400_10432
theorem screenA109300Block10368_10432 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10368 screenA109300Boundary10432 screenA109300Rows10368_10432 :=
  screenA109300Block10368_10400.append screenA109300Block10400_10432

def screenA109300Rows10432_10496 : List CellEndpoint := screenA109300Rows10432_10464++screenA109300Rows10464_10496
theorem screenA109300Block10432_10496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10432 screenA109300Boundary10496 screenA109300Rows10432_10496 :=
  screenA109300Block10432_10464.append screenA109300Block10464_10496

def screenA109300Rows10368_10496 : List CellEndpoint := screenA109300Rows10368_10432++screenA109300Rows10432_10496
theorem screenA109300Block10368_10496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10368 screenA109300Boundary10496 screenA109300Rows10368_10496 :=
  screenA109300Block10368_10432.append screenA109300Block10432_10496

def screenA109300Rows10240_10496 : List CellEndpoint := screenA109300Rows10240_10368++screenA109300Rows10368_10496
theorem screenA109300Block10240_10496 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary10496 screenA109300Rows10240_10496 :=
  screenA109300Block10240_10368.append screenA109300Block10368_10496

def screenA109300Rows10496_10560 : List CellEndpoint := screenA109300Rows10496_10528++screenA109300Rows10528_10560
theorem screenA109300Block10496_10560 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10496 screenA109300Boundary10560 screenA109300Rows10496_10560 :=
  screenA109300Block10496_10528.append screenA109300Block10528_10560

def screenA109300Rows10560_10624 : List CellEndpoint := screenA109300Rows10560_10592++screenA109300Rows10592_10624
theorem screenA109300Block10560_10624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10560 screenA109300Boundary10624 screenA109300Rows10560_10624 :=
  screenA109300Block10560_10592.append screenA109300Block10592_10624

def screenA109300Rows10496_10624 : List CellEndpoint := screenA109300Rows10496_10560++screenA109300Rows10560_10624
theorem screenA109300Block10496_10624 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10496 screenA109300Boundary10624 screenA109300Rows10496_10624 :=
  screenA109300Block10496_10560.append screenA109300Block10560_10624

def screenA109300Rows10624_10688 : List CellEndpoint := screenA109300Rows10624_10656++screenA109300Rows10656_10688
theorem screenA109300Block10624_10688 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10624 screenA109300Boundary10688 screenA109300Rows10624_10688 :=
  screenA109300Block10624_10656.append screenA109300Block10656_10688

def screenA109300Rows10688_10752 : List CellEndpoint := screenA109300Rows10688_10720++screenA109300Rows10720_10752
theorem screenA109300Block10688_10752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10688 screenA109300Boundary10752 screenA109300Rows10688_10752 :=
  screenA109300Block10688_10720.append screenA109300Block10720_10752

def screenA109300Rows10624_10752 : List CellEndpoint := screenA109300Rows10624_10688++screenA109300Rows10688_10752
theorem screenA109300Block10624_10752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10624 screenA109300Boundary10752 screenA109300Rows10624_10752 :=
  screenA109300Block10624_10688.append screenA109300Block10688_10752

def screenA109300Rows10496_10752 : List CellEndpoint := screenA109300Rows10496_10624++screenA109300Rows10624_10752
theorem screenA109300Block10496_10752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10496 screenA109300Boundary10752 screenA109300Rows10496_10752 :=
  screenA109300Block10496_10624.append screenA109300Block10624_10752

def screenA109300Rows10240_10752 : List CellEndpoint := screenA109300Rows10240_10496++screenA109300Rows10496_10752
theorem screenA109300Block10240_10752 : GridCertificateBlock screenA109300Parameters screenA109300Boundary10240 screenA109300Boundary10752 screenA109300Rows10240_10752 :=
  screenA109300Block10240_10496.append screenA109300Block10496_10752

end V8.RealModel.ScreenGrid
