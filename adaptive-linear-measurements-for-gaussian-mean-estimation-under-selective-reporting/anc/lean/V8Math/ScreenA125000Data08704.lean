import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows08704_08736 : List CellEndpoint := [
  ⟨3406739,3697697⟩,
  ⟨3406676,3697638⟩,
  ⟨3406612,3697580⟩,
  ⟨3406548,3697522⟩,
  ⟨3406484,3697463⟩,
  ⟨3406421,3697405⟩,
  ⟨3406357,3697347⟩,
  ⟨3406293,3697288⟩,
  ⟨3406230,3697230⟩,
  ⟨3406166,3697172⟩,
  ⟨3406102,3697113⟩,
  ⟨3406039,3697055⟩,
  ⟨3405975,3696997⟩,
  ⟨3405912,3696939⟩,
  ⟨3405848,3696880⟩,
  ⟨3405784,3696822⟩,
  ⟨3405721,3696764⟩,
  ⟨3405657,3696706⟩,
  ⟨3405594,3696647⟩,
  ⟨3405530,3696589⟩,
  ⟨3405466,3696531⟩,
  ⟨3405403,3696473⟩,
  ⟨3405339,3696414⟩,
  ⟨3405276,3696356⟩,
  ⟨3405212,3696298⟩,
  ⟨3405148,3696240⟩,
  ⟨3405085,3696182⟩,
  ⟨3405021,3696123⟩,
  ⟨3404958,3696065⟩,
  ⟨3404894,3696007⟩,
  ⟨3404831,3695949⟩,
  ⟨3404767,3695891⟩
]

theorem screenA125000Block08704_08736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08704 screenA125000Boundary08736 screenA125000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8704 screenA125000Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08736_08768 : List CellEndpoint := [
  ⟨3404704,3695833⟩,
  ⟨3404640,3695774⟩,
  ⟨3404577,3695716⟩,
  ⟨3404513,3695658⟩,
  ⟨3404450,3695600⟩,
  ⟨3404386,3695542⟩,
  ⟨3404323,3695484⟩,
  ⟨3404259,3695426⟩,
  ⟨3404196,3695368⟩,
  ⟨3404132,3695309⟩,
  ⟨3404069,3695251⟩,
  ⟨3404005,3695193⟩,
  ⟨3403942,3695135⟩,
  ⟨3403878,3695077⟩,
  ⟨3403815,3695019⟩,
  ⟨3403751,3694961⟩,
  ⟨3403688,3694903⟩,
  ⟨3403625,3694845⟩,
  ⟨3403561,3694787⟩,
  ⟨3403498,3694729⟩,
  ⟨3403434,3694671⟩,
  ⟨3403371,3694613⟩,
  ⟨3403307,3694555⟩,
  ⟨3403244,3694497⟩,
  ⟨3403181,3694438⟩,
  ⟨3403117,3694380⟩,
  ⟨3403054,3694322⟩,
  ⟨3402991,3694264⟩,
  ⟨3402927,3694206⟩,
  ⟨3402864,3694148⟩,
  ⟨3402800,3694090⟩,
  ⟨3402737,3694033⟩
]

theorem screenA125000Block08736_08768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08736 screenA125000Boundary08768 screenA125000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8736 screenA125000Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08768_08800 : List CellEndpoint := [
  ⟨3402674,3693975⟩,
  ⟨3402610,3693917⟩,
  ⟨3402547,3693859⟩,
  ⟨3402484,3693801⟩,
  ⟨3402420,3693743⟩,
  ⟨3402357,3693685⟩,
  ⟨3402294,3693627⟩,
  ⟨3402230,3693569⟩,
  ⟨3402167,3693511⟩,
  ⟨3402104,3693453⟩,
  ⟨3402041,3693395⟩,
  ⟨3401977,3693337⟩,
  ⟨3401914,3693279⟩,
  ⟨3401851,3693221⟩,
  ⟨3401788,3693164⟩,
  ⟨3401724,3693106⟩,
  ⟨3401661,3693048⟩,
  ⟨3401598,3692990⟩,
  ⟨3401535,3692932⟩,
  ⟨3401471,3692874⟩,
  ⟨3401408,3692816⟩,
  ⟨3401345,3692758⟩,
  ⟨3401282,3692701⟩,
  ⟨3401218,3692643⟩,
  ⟨3401155,3692585⟩,
  ⟨3401092,3692527⟩,
  ⟨3401029,3692469⟩,
  ⟨3400966,3692411⟩,
  ⟨3400903,3692354⟩,
  ⟨3400839,3692296⟩,
  ⟨3400776,3692238⟩,
  ⟨3400713,3692180⟩
]

theorem screenA125000Block08768_08800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08768 screenA125000Boundary08800 screenA125000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8768 screenA125000Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08800_08832 : List CellEndpoint := [
  ⟨3400650,3692122⟩,
  ⟨3400587,3692065⟩,
  ⟨3400524,3692007⟩,
  ⟨3400460,3691949⟩,
  ⟨3400397,3691891⟩,
  ⟨3400334,3691834⟩,
  ⟨3400271,3691776⟩,
  ⟨3400208,3691718⟩,
  ⟨3400145,3691660⟩,
  ⟨3400082,3691603⟩,
  ⟨3400019,3691545⟩,
  ⟨3399956,3691487⟩,
  ⟨3399893,3691429⟩,
  ⟨3399829,3691372⟩,
  ⟨3399766,3691314⟩,
  ⟨3399703,3691256⟩,
  ⟨3399640,3691199⟩,
  ⟨3399577,3691141⟩,
  ⟨3399514,3691083⟩,
  ⟨3399451,3691026⟩,
  ⟨3399388,3690968⟩,
  ⟨3399325,3690910⟩,
  ⟨3399262,3690853⟩,
  ⟨3399199,3690795⟩,
  ⟨3399136,3690737⟩,
  ⟨3399073,3690680⟩,
  ⟨3399010,3690622⟩,
  ⟨3398947,3690564⟩,
  ⟨3398884,3690507⟩,
  ⟨3398821,3690449⟩,
  ⟨3398758,3690391⟩,
  ⟨3398695,3690334⟩
]

theorem screenA125000Block08800_08832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08800 screenA125000Boundary08832 screenA125000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8800 screenA125000Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08832_08864 : List CellEndpoint := [
  ⟨3398632,3690276⟩,
  ⟨3398569,3690219⟩,
  ⟨3398506,3690161⟩,
  ⟨3398443,3690103⟩,
  ⟨3398380,3690046⟩,
  ⟨3398317,3689988⟩,
  ⟨3398254,3689931⟩,
  ⟨3398191,3689873⟩,
  ⟨3398128,3689816⟩,
  ⟨3398066,3689758⟩,
  ⟨3398003,3689700⟩,
  ⟨3397940,3689643⟩,
  ⟨3397877,3689585⟩,
  ⟨3397814,3689528⟩,
  ⟨3397751,3689470⟩,
  ⟨3397688,3689413⟩,
  ⟨3397625,3689355⟩,
  ⟨3397562,3689298⟩,
  ⟨3397499,3689240⟩,
  ⟨3397437,3689183⟩,
  ⟨3397374,3689125⟩,
  ⟨3397311,3689068⟩,
  ⟨3397248,3689010⟩,
  ⟨3397185,3688953⟩,
  ⟨3397122,3688895⟩,
  ⟨3397059,3688838⟩,
  ⟨3396997,3688780⟩,
  ⟨3396934,3688723⟩,
  ⟨3396871,3688666⟩,
  ⟨3396808,3688608⟩,
  ⟨3396745,3688551⟩,
  ⟨3396683,3688493⟩
]

theorem screenA125000Block08832_08864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08832 screenA125000Boundary08864 screenA125000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8832 screenA125000Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08864_08896 : List CellEndpoint := [
  ⟨3396620,3688436⟩,
  ⟨3396557,3688378⟩,
  ⟨3396494,3688321⟩,
  ⟨3396431,3688264⟩,
  ⟨3396369,3688206⟩,
  ⟨3396306,3688149⟩,
  ⟨3396243,3688091⟩,
  ⟨3396180,3688034⟩,
  ⟨3396118,3687977⟩,
  ⟨3396055,3687919⟩,
  ⟨3395992,3687862⟩,
  ⟨3395929,3687805⟩,
  ⟨3395867,3687747⟩,
  ⟨3395804,3687690⟩,
  ⟨3395741,3687633⟩,
  ⟨3395679,3687575⟩,
  ⟨3395616,3687518⟩,
  ⟨3395553,3687461⟩,
  ⟨3395490,3687403⟩,
  ⟨3395428,3687346⟩,
  ⟨3395365,3687289⟩,
  ⟨3395302,3687231⟩,
  ⟨3395240,3687174⟩,
  ⟨3395177,3687117⟩,
  ⟨3395114,3687059⟩,
  ⟨3395052,3687002⟩,
  ⟨3394989,3686945⟩,
  ⟨3394927,3686888⟩,
  ⟨3394864,3686830⟩,
  ⟨3394801,3686773⟩,
  ⟨3394739,3686716⟩,
  ⟨3394676,3686659⟩
]

theorem screenA125000Block08864_08896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08864 screenA125000Boundary08896 screenA125000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8864 screenA125000Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08896_08928 : List CellEndpoint := [
  ⟨3394613,3686601⟩,
  ⟨3394551,3686544⟩,
  ⟨3394488,3686487⟩,
  ⟨3394426,3686430⟩,
  ⟨3394363,3686372⟩,
  ⟨3394300,3686315⟩,
  ⟨3394238,3686258⟩,
  ⟨3394175,3686201⟩,
  ⟨3394113,3686144⟩,
  ⟨3394050,3686086⟩,
  ⟨3393988,3686029⟩,
  ⟨3393925,3685972⟩,
  ⟨3393863,3685915⟩,
  ⟨3393800,3685858⟩,
  ⟨3393737,3685801⟩,
  ⟨3393675,3685743⟩,
  ⟨3393612,3685686⟩,
  ⟨3393550,3685629⟩,
  ⟨3393487,3685572⟩,
  ⟨3393425,3685515⟩,
  ⟨3393362,3685458⟩,
  ⟨3393300,3685401⟩,
  ⟨3393237,3685343⟩,
  ⟨3393175,3685286⟩,
  ⟨3393112,3685229⟩,
  ⟨3393050,3685172⟩,
  ⟨3392987,3685115⟩,
  ⟨3392925,3685058⟩,
  ⟨3392863,3685001⟩,
  ⟨3392800,3684944⟩,
  ⟨3392738,3684887⟩,
  ⟨3392675,3684830⟩
]

theorem screenA125000Block08896_08928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08896 screenA125000Boundary08928 screenA125000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8896 screenA125000Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08928_08960 : List CellEndpoint := [
  ⟨3392613,3684773⟩,
  ⟨3392550,3684716⟩,
  ⟨3392488,3684658⟩,
  ⟨3392426,3684601⟩,
  ⟨3392363,3684544⟩,
  ⟨3392301,3684487⟩,
  ⟨3392238,3684430⟩,
  ⟨3392176,3684373⟩,
  ⟨3392114,3684316⟩,
  ⟨3392051,3684259⟩,
  ⟨3391989,3684202⟩,
  ⟨3391926,3684145⟩,
  ⟨3391864,3684088⟩,
  ⟨3391802,3684031⟩,
  ⟨3391739,3683974⟩,
  ⟨3391677,3683917⟩,
  ⟨3391615,3683860⟩,
  ⟨3391552,3683803⟩,
  ⟨3391490,3683746⟩,
  ⟨3391428,3683689⟩,
  ⟨3391365,3683633⟩,
  ⟨3391303,3683576⟩,
  ⟨3391241,3683519⟩,
  ⟨3391178,3683462⟩,
  ⟨3391116,3683405⟩,
  ⟨3391054,3683348⟩,
  ⟨3390991,3683291⟩,
  ⟨3390929,3683234⟩,
  ⟨3390867,3683177⟩,
  ⟨3390805,3683120⟩,
  ⟨3390742,3683063⟩,
  ⟨3390680,3683006⟩
]

theorem screenA125000Block08928_08960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08928 screenA125000Boundary08960 screenA125000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8928 screenA125000Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08960_08992 : List CellEndpoint := [
  ⟨3390618,3682950⟩,
  ⟨3390556,3682893⟩,
  ⟨3390493,3682836⟩,
  ⟨3390431,3682779⟩,
  ⟨3390369,3682722⟩,
  ⟨3390307,3682665⟩,
  ⟨3390244,3682608⟩,
  ⟨3390182,3682552⟩,
  ⟨3390120,3682495⟩,
  ⟨3390058,3682438⟩,
  ⟨3389996,3682381⟩,
  ⟨3389933,3682324⟩,
  ⟨3389871,3682267⟩,
  ⟨3389809,3682211⟩,
  ⟨3389747,3682154⟩,
  ⟨3389685,3682097⟩,
  ⟨3389623,3682040⟩,
  ⟨3389560,3681983⟩,
  ⟨3389498,3681927⟩,
  ⟨3389436,3681870⟩,
  ⟨3389374,3681813⟩,
  ⟨3389312,3681756⟩,
  ⟨3389250,3681700⟩,
  ⟨3389188,3681643⟩,
  ⟨3389125,3681586⟩,
  ⟨3389063,3681529⟩,
  ⟨3389001,3681473⟩,
  ⟨3388939,3681416⟩,
  ⟨3388877,3681359⟩,
  ⟨3388815,3681302⟩,
  ⟨3388753,3681246⟩,
  ⟨3388691,3681189⟩
]

theorem screenA125000Block08960_08992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08960 screenA125000Boundary08992 screenA125000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8960 screenA125000Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08992_09024 : List CellEndpoint := [
  ⟨3388629,3681132⟩,
  ⟨3388567,3681076⟩,
  ⟨3388505,3681019⟩,
  ⟨3388443,3680962⟩,
  ⟨3388380,3680905⟩,
  ⟨3388318,3680849⟩,
  ⟨3388256,3680792⟩,
  ⟨3388194,3680735⟩,
  ⟨3388132,3680679⟩,
  ⟨3388070,3680622⟩,
  ⟨3388008,3680565⟩,
  ⟨3387946,3680509⟩,
  ⟨3387884,3680452⟩,
  ⟨3387822,3680396⟩,
  ⟨3387760,3680339⟩,
  ⟨3387698,3680282⟩,
  ⟨3387636,3680226⟩,
  ⟨3387574,3680169⟩,
  ⟨3387512,3680112⟩,
  ⟨3387450,3680056⟩,
  ⟨3387388,3679999⟩,
  ⟨3387326,3679943⟩,
  ⟨3387264,3679886⟩,
  ⟨3387202,3679830⟩,
  ⟨3387140,3679773⟩,
  ⟨3387078,3679716⟩,
  ⟨3387016,3679660⟩,
  ⟨3386955,3679603⟩,
  ⟨3386893,3679547⟩,
  ⟨3386831,3679490⟩,
  ⟨3386769,3679434⟩,
  ⟨3386707,3679377⟩
]

theorem screenA125000Block08992_09024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08992 screenA125000Boundary09024 screenA125000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 8992 screenA125000Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09024_09056 : List CellEndpoint := [
  ⟨3386645,3679321⟩,
  ⟨3386583,3679264⟩,
  ⟨3386521,3679208⟩,
  ⟨3386459,3679151⟩,
  ⟨3386397,3679095⟩,
  ⟨3386335,3679038⟩,
  ⟨3386274,3678982⟩,
  ⟨3386212,3678925⟩,
  ⟨3386150,3678869⟩,
  ⟨3386088,3678812⟩,
  ⟨3386026,3678756⟩,
  ⟨3385964,3678699⟩,
  ⟨3385903,3678643⟩,
  ⟨3385841,3678586⟩,
  ⟨3385779,3678530⟩,
  ⟨3385717,3678473⟩,
  ⟨3385655,3678417⟩,
  ⟨3385593,3678360⟩,
  ⟨3385532,3678304⟩,
  ⟨3385470,3678248⟩,
  ⟨3385408,3678191⟩,
  ⟨3385346,3678135⟩,
  ⟨3385284,3678078⟩,
  ⟨3385223,3678022⟩,
  ⟨3385161,3677966⟩,
  ⟨3385099,3677909⟩,
  ⟨3385037,3677853⟩,
  ⟨3384976,3677796⟩,
  ⟨3384914,3677740⟩,
  ⟨3384852,3677684⟩,
  ⟨3384790,3677627⟩,
  ⟨3384729,3677571⟩
]

theorem screenA125000Block09024_09056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09024 screenA125000Boundary09056 screenA125000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9024 screenA125000Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09056_09088 : List CellEndpoint := [
  ⟨3384667,3677515⟩,
  ⟨3384605,3677458⟩,
  ⟨3384543,3677402⟩,
  ⟨3384482,3677346⟩,
  ⟨3384420,3677289⟩,
  ⟨3384358,3677233⟩,
  ⟨3384297,3677177⟩,
  ⟨3384235,3677120⟩,
  ⟨3384173,3677064⟩,
  ⟨3384111,3677008⟩,
  ⟨3384050,3676951⟩,
  ⟨3383988,3676895⟩,
  ⟨3383926,3676839⟩,
  ⟨3383865,3676782⟩,
  ⟨3383803,3676726⟩,
  ⟨3383741,3676670⟩,
  ⟨3383680,3676614⟩,
  ⟨3383618,3676557⟩,
  ⟨3383557,3676501⟩,
  ⟨3383495,3676445⟩,
  ⟨3383433,3676389⟩,
  ⟨3383372,3676332⟩,
  ⟨3383310,3676276⟩,
  ⟨3383249,3676220⟩,
  ⟨3383187,3676164⟩,
  ⟨3383125,3676107⟩,
  ⟨3383064,3676051⟩,
  ⟨3383002,3675995⟩,
  ⟨3382941,3675939⟩,
  ⟨3382879,3675883⟩,
  ⟨3382817,3675826⟩,
  ⟨3382756,3675770⟩
]

theorem screenA125000Block09056_09088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09056 screenA125000Boundary09088 screenA125000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9056 screenA125000Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09088_09120 : List CellEndpoint := [
  ⟨3382694,3675714⟩,
  ⟨3382633,3675658⟩,
  ⟨3382571,3675602⟩,
  ⟨3382510,3675546⟩,
  ⟨3382448,3675489⟩,
  ⟨3382387,3675433⟩,
  ⟨3382325,3675377⟩,
  ⟨3382264,3675321⟩,
  ⟨3382202,3675265⟩,
  ⟨3382141,3675209⟩,
  ⟨3382079,3675153⟩,
  ⟨3382018,3675096⟩,
  ⟨3381956,3675040⟩,
  ⟨3381895,3674984⟩,
  ⟨3381833,3674928⟩,
  ⟨3381772,3674872⟩,
  ⟨3381710,3674816⟩,
  ⟨3381649,3674760⟩,
  ⟨3381587,3674704⟩,
  ⟨3381526,3674648⟩,
  ⟨3381464,3674592⟩,
  ⟨3381403,3674536⟩,
  ⟨3381341,3674480⟩,
  ⟨3381280,3674423⟩,
  ⟨3381219,3674367⟩,
  ⟨3381157,3674311⟩,
  ⟨3381096,3674255⟩,
  ⟨3381034,3674199⟩,
  ⟨3380973,3674143⟩,
  ⟨3380912,3674087⟩,
  ⟨3380850,3674031⟩,
  ⟨3380789,3673975⟩
]

theorem screenA125000Block09088_09120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09088 screenA125000Boundary09120 screenA125000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9088 screenA125000Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09120_09152 : List CellEndpoint := [
  ⟨3380727,3673919⟩,
  ⟨3380666,3673863⟩,
  ⟨3380605,3673807⟩,
  ⟨3380543,3673751⟩,
  ⟨3380482,3673695⟩,
  ⟨3380420,3673639⟩,
  ⟨3380359,3673583⟩,
  ⟨3380298,3673527⟩,
  ⟨3380236,3673471⟩,
  ⟨3380175,3673415⟩,
  ⟨3380114,3673359⟩,
  ⟨3380052,3673303⟩,
  ⟨3379991,3673248⟩,
  ⟨3379930,3673192⟩,
  ⟨3379868,3673136⟩,
  ⟨3379807,3673080⟩,
  ⟨3379746,3673024⟩,
  ⟨3379685,3672968⟩,
  ⟨3379623,3672912⟩,
  ⟨3379562,3672856⟩,
  ⟨3379501,3672800⟩,
  ⟨3379439,3672744⟩,
  ⟨3379378,3672688⟩,
  ⟨3379317,3672633⟩,
  ⟨3379256,3672577⟩,
  ⟨3379194,3672521⟩,
  ⟨3379133,3672465⟩,
  ⟨3379072,3672409⟩,
  ⟨3379011,3672353⟩,
  ⟨3378949,3672297⟩,
  ⟨3378888,3672242⟩,
  ⟨3378827,3672186⟩
]

theorem screenA125000Block09120_09152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09120 screenA125000Boundary09152 screenA125000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9120 screenA125000Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09152_09184 : List CellEndpoint := [
  ⟨3378766,3672130⟩,
  ⟨3378704,3672074⟩,
  ⟨3378643,3672018⟩,
  ⟨3378582,3671962⟩,
  ⟨3378521,3671907⟩,
  ⟨3378460,3671851⟩,
  ⟨3378398,3671795⟩,
  ⟨3378337,3671739⟩,
  ⟨3378276,3671683⟩,
  ⟨3378215,3671628⟩,
  ⟨3378154,3671572⟩,
  ⟨3378093,3671516⟩,
  ⟨3378031,3671460⟩,
  ⟨3377970,3671404⟩,
  ⟨3377909,3671349⟩,
  ⟨3377848,3671293⟩,
  ⟨3377787,3671237⟩,
  ⟨3377726,3671181⟩,
  ⟨3377665,3671126⟩,
  ⟨3377604,3671070⟩,
  ⟨3377542,3671014⟩,
  ⟨3377481,3670959⟩,
  ⟨3377420,3670903⟩,
  ⟨3377359,3670847⟩,
  ⟨3377298,3670791⟩,
  ⟨3377237,3670736⟩,
  ⟨3377176,3670680⟩,
  ⟨3377115,3670624⟩,
  ⟨3377054,3670569⟩,
  ⟨3376993,3670513⟩,
  ⟨3376932,3670457⟩,
  ⟨3376871,3670402⟩
]

theorem screenA125000Block09152_09184 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09152 screenA125000Boundary09184 screenA125000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9152 screenA125000Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows09184_09216 : List CellEndpoint := [
  ⟨3376810,3670346⟩,
  ⟨3376748,3670290⟩,
  ⟨3376687,3670235⟩,
  ⟨3376626,3670179⟩,
  ⟨3376565,3670123⟩,
  ⟨3376504,3670068⟩,
  ⟨3376443,3670012⟩,
  ⟨3376382,3669956⟩,
  ⟨3376321,3669901⟩,
  ⟨3376260,3669845⟩,
  ⟨3376199,3669790⟩,
  ⟨3376138,3669734⟩,
  ⟨3376077,3669678⟩,
  ⟨3376016,3669623⟩,
  ⟨3375955,3669567⟩,
  ⟨3375894,3669512⟩,
  ⟨3375834,3669456⟩,
  ⟨3375773,3669400⟩,
  ⟨3375712,3669345⟩,
  ⟨3375651,3669289⟩,
  ⟨3375590,3669234⟩,
  ⟨3375529,3669178⟩,
  ⟨3375468,3669123⟩,
  ⟨3375407,3669067⟩,
  ⟨3375346,3669012⟩,
  ⟨3375285,3668956⟩,
  ⟨3375224,3668901⟩,
  ⟨3375163,3668845⟩,
  ⟨3375102,3668789⟩,
  ⟨3375041,3668734⟩,
  ⟨3374981,3668678⟩,
  ⟨3374920,3668623⟩
]

theorem screenA125000Block09184_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09184 screenA125000Boundary09216 screenA125000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 9184 screenA125000Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows08704_08768 : List CellEndpoint := screenA125000Rows08704_08736++screenA125000Rows08736_08768
theorem screenA125000Block08704_08768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08704 screenA125000Boundary08768 screenA125000Rows08704_08768 :=
  screenA125000Block08704_08736.append screenA125000Block08736_08768

def screenA125000Rows08768_08832 : List CellEndpoint := screenA125000Rows08768_08800++screenA125000Rows08800_08832
theorem screenA125000Block08768_08832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08768 screenA125000Boundary08832 screenA125000Rows08768_08832 :=
  screenA125000Block08768_08800.append screenA125000Block08800_08832

def screenA125000Rows08704_08832 : List CellEndpoint := screenA125000Rows08704_08768++screenA125000Rows08768_08832
theorem screenA125000Block08704_08832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08704 screenA125000Boundary08832 screenA125000Rows08704_08832 :=
  screenA125000Block08704_08768.append screenA125000Block08768_08832

def screenA125000Rows08832_08896 : List CellEndpoint := screenA125000Rows08832_08864++screenA125000Rows08864_08896
theorem screenA125000Block08832_08896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08832 screenA125000Boundary08896 screenA125000Rows08832_08896 :=
  screenA125000Block08832_08864.append screenA125000Block08864_08896

def screenA125000Rows08896_08960 : List CellEndpoint := screenA125000Rows08896_08928++screenA125000Rows08928_08960
theorem screenA125000Block08896_08960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08896 screenA125000Boundary08960 screenA125000Rows08896_08960 :=
  screenA125000Block08896_08928.append screenA125000Block08928_08960

def screenA125000Rows08832_08960 : List CellEndpoint := screenA125000Rows08832_08896++screenA125000Rows08896_08960
theorem screenA125000Block08832_08960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08832 screenA125000Boundary08960 screenA125000Rows08832_08960 :=
  screenA125000Block08832_08896.append screenA125000Block08896_08960

def screenA125000Rows08704_08960 : List CellEndpoint := screenA125000Rows08704_08832++screenA125000Rows08832_08960
theorem screenA125000Block08704_08960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08704 screenA125000Boundary08960 screenA125000Rows08704_08960 :=
  screenA125000Block08704_08832.append screenA125000Block08832_08960

def screenA125000Rows08960_09024 : List CellEndpoint := screenA125000Rows08960_08992++screenA125000Rows08992_09024
theorem screenA125000Block08960_09024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08960 screenA125000Boundary09024 screenA125000Rows08960_09024 :=
  screenA125000Block08960_08992.append screenA125000Block08992_09024

def screenA125000Rows09024_09088 : List CellEndpoint := screenA125000Rows09024_09056++screenA125000Rows09056_09088
theorem screenA125000Block09024_09088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09024 screenA125000Boundary09088 screenA125000Rows09024_09088 :=
  screenA125000Block09024_09056.append screenA125000Block09056_09088

def screenA125000Rows08960_09088 : List CellEndpoint := screenA125000Rows08960_09024++screenA125000Rows09024_09088
theorem screenA125000Block08960_09088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08960 screenA125000Boundary09088 screenA125000Rows08960_09088 :=
  screenA125000Block08960_09024.append screenA125000Block09024_09088

def screenA125000Rows09088_09152 : List CellEndpoint := screenA125000Rows09088_09120++screenA125000Rows09120_09152
theorem screenA125000Block09088_09152 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09088 screenA125000Boundary09152 screenA125000Rows09088_09152 :=
  screenA125000Block09088_09120.append screenA125000Block09120_09152

def screenA125000Rows09152_09216 : List CellEndpoint := screenA125000Rows09152_09184++screenA125000Rows09184_09216
theorem screenA125000Block09152_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09152 screenA125000Boundary09216 screenA125000Rows09152_09216 :=
  screenA125000Block09152_09184.append screenA125000Block09184_09216

def screenA125000Rows09088_09216 : List CellEndpoint := screenA125000Rows09088_09152++screenA125000Rows09152_09216
theorem screenA125000Block09088_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary09088 screenA125000Boundary09216 screenA125000Rows09088_09216 :=
  screenA125000Block09088_09152.append screenA125000Block09152_09216

def screenA125000Rows08960_09216 : List CellEndpoint := screenA125000Rows08960_09088++screenA125000Rows09088_09216
theorem screenA125000Block08960_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08960 screenA125000Boundary09216 screenA125000Rows08960_09216 :=
  screenA125000Block08960_09088.append screenA125000Block09088_09216

def screenA125000Rows08704_09216 : List CellEndpoint := screenA125000Rows08704_08960++screenA125000Rows08960_09216
theorem screenA125000Block08704_09216 : GridCertificateBlock screenA125000Parameters screenA125000Boundary08704 screenA125000Boundary09216 screenA125000Rows08704_09216 :=
  screenA125000Block08704_08960.append screenA125000Block08960_09216

end V8.RealModel.ScreenGrid
