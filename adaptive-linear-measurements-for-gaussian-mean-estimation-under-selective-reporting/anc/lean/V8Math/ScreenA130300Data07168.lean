import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows07168_07200 : List CellEndpoint := [
  ⟨3523595,3805479⟩,
  ⟨3523521,3805410⟩,
  ⟨3523446,3805341⟩,
  ⟨3523372,3805272⟩,
  ⟨3523298,3805203⟩,
  ⟨3523223,3805134⟩,
  ⟨3523149,3805065⟩,
  ⟨3523074,3804996⟩,
  ⟨3523000,3804927⟩,
  ⟨3522926,3804858⟩,
  ⟨3522851,3804789⟩,
  ⟨3522777,3804720⟩,
  ⟨3522703,3804651⟩,
  ⟨3522629,3804582⟩,
  ⟨3522554,3804513⟩,
  ⟨3522480,3804444⟩,
  ⟨3522406,3804375⟩,
  ⟨3522331,3804306⟩,
  ⟨3522257,3804238⟩,
  ⟨3522183,3804169⟩,
  ⟨3522109,3804100⟩,
  ⟨3522034,3804031⟩,
  ⟨3521960,3803962⟩,
  ⟨3521886,3803893⟩,
  ⟨3521812,3803824⟩,
  ⟨3521738,3803755⟩,
  ⟨3521663,3803687⟩,
  ⟨3521589,3803618⟩,
  ⟨3521515,3803549⟩,
  ⟨3521441,3803480⟩,
  ⟨3521367,3803411⟩,
  ⟨3521293,3803343⟩
]

theorem screenA130300Block07168_07200 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary07200 screenA130300Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7168 screenA130300Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07200_07232 : List CellEndpoint := [
  ⟨3521218,3803274⟩,
  ⟨3521144,3803205⟩,
  ⟨3521070,3803136⟩,
  ⟨3520996,3803067⟩,
  ⟨3520922,3802999⟩,
  ⟨3520848,3802930⟩,
  ⟨3520774,3802861⟩,
  ⟨3520700,3802792⟩,
  ⟨3520626,3802724⟩,
  ⟨3520552,3802655⟩,
  ⟨3520477,3802586⟩,
  ⟨3520403,3802518⟩,
  ⟨3520329,3802449⟩,
  ⟨3520255,3802380⟩,
  ⟨3520181,3802312⟩,
  ⟨3520107,3802243⟩,
  ⟨3520033,3802174⟩,
  ⟨3519959,3802106⟩,
  ⟨3519885,3802037⟩,
  ⟨3519811,3801968⟩,
  ⟨3519737,3801900⟩,
  ⟨3519663,3801831⟩,
  ⟨3519590,3801763⟩,
  ⟨3519516,3801694⟩,
  ⟨3519442,3801625⟩,
  ⟨3519368,3801557⟩,
  ⟨3519294,3801488⟩,
  ⟨3519220,3801420⟩,
  ⟨3519146,3801351⟩,
  ⟨3519072,3801283⟩,
  ⟨3518998,3801214⟩,
  ⟨3518924,3801145⟩
]

theorem screenA130300Block07200_07232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07200 screenA130300Boundary07232 screenA130300Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7200 screenA130300Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07232_07264 : List CellEndpoint := [
  ⟨3518850,3801077⟩,
  ⟨3518777,3801008⟩,
  ⟨3518703,3800940⟩,
  ⟨3518629,3800871⟩,
  ⟨3518555,3800803⟩,
  ⟨3518481,3800734⟩,
  ⟨3518408,3800666⟩,
  ⟨3518334,3800598⟩,
  ⟨3518260,3800529⟩,
  ⟨3518186,3800461⟩,
  ⟨3518112,3800392⟩,
  ⟨3518039,3800324⟩,
  ⟨3517965,3800255⟩,
  ⟨3517891,3800187⟩,
  ⟨3517817,3800119⟩,
  ⟨3517744,3800050⟩,
  ⟨3517670,3799982⟩,
  ⟨3517596,3799913⟩,
  ⟨3517522,3799845⟩,
  ⟨3517449,3799777⟩,
  ⟨3517375,3799708⟩,
  ⟨3517301,3799640⟩,
  ⟨3517228,3799572⟩,
  ⟨3517154,3799503⟩,
  ⟨3517080,3799435⟩,
  ⟨3517007,3799367⟩,
  ⟨3516933,3799298⟩,
  ⟨3516859,3799230⟩,
  ⟨3516786,3799162⟩,
  ⟨3516712,3799094⟩,
  ⟨3516639,3799025⟩,
  ⟨3516565,3798957⟩
]

theorem screenA130300Block07232_07264 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07232 screenA130300Boundary07264 screenA130300Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7232 screenA130300Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07264_07296 : List CellEndpoint := [
  ⟨3516491,3798889⟩,
  ⟨3516418,3798821⟩,
  ⟨3516344,3798752⟩,
  ⟨3516271,3798684⟩,
  ⟨3516197,3798616⟩,
  ⟨3516124,3798548⟩,
  ⟨3516050,3798479⟩,
  ⟨3515977,3798411⟩,
  ⟨3515903,3798343⟩,
  ⟨3515829,3798275⟩,
  ⟨3515756,3798207⟩,
  ⟨3515682,3798139⟩,
  ⟨3515609,3798070⟩,
  ⟨3515536,3798002⟩,
  ⟨3515462,3797934⟩,
  ⟨3515389,3797866⟩,
  ⟨3515315,3797798⟩,
  ⟨3515242,3797730⟩,
  ⟨3515168,3797662⟩,
  ⟨3515095,3797594⟩,
  ⟨3515021,3797525⟩,
  ⟨3514948,3797457⟩,
  ⟨3514875,3797389⟩,
  ⟨3514801,3797321⟩,
  ⟨3514728,3797253⟩,
  ⟨3514654,3797185⟩,
  ⟨3514581,3797117⟩,
  ⟨3514508,3797049⟩,
  ⟨3514434,3796981⟩,
  ⟨3514361,3796913⟩,
  ⟨3514288,3796845⟩,
  ⟨3514214,3796777⟩
]

theorem screenA130300Block07264_07296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07264 screenA130300Boundary07296 screenA130300Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7264 screenA130300Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07296_07328 : List CellEndpoint := [
  ⟨3514141,3796709⟩,
  ⟨3514068,3796641⟩,
  ⟨3513994,3796573⟩,
  ⟨3513921,3796505⟩,
  ⟨3513848,3796437⟩,
  ⟨3513774,3796369⟩,
  ⟨3513701,3796301⟩,
  ⟨3513628,3796233⟩,
  ⟨3513555,3796165⟩,
  ⟨3513481,3796098⟩,
  ⟨3513408,3796030⟩,
  ⟨3513335,3795962⟩,
  ⟨3513262,3795894⟩,
  ⟨3513188,3795826⟩,
  ⟨3513115,3795758⟩,
  ⟨3513042,3795690⟩,
  ⟨3512969,3795622⟩,
  ⟨3512896,3795555⟩,
  ⟨3512823,3795487⟩,
  ⟨3512749,3795419⟩,
  ⟨3512676,3795351⟩,
  ⟨3512603,3795283⟩,
  ⟨3512530,3795215⟩,
  ⟨3512457,3795148⟩,
  ⟨3512384,3795080⟩,
  ⟨3512311,3795012⟩,
  ⟨3512237,3794944⟩,
  ⟨3512164,3794876⟩,
  ⟨3512091,3794809⟩,
  ⟨3512018,3794741⟩,
  ⟨3511945,3794673⟩,
  ⟨3511872,3794606⟩
]

theorem screenA130300Block07296_07328 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07296 screenA130300Boundary07328 screenA130300Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7296 screenA130300Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07328_07360 : List CellEndpoint := [
  ⟨3511799,3794538⟩,
  ⟨3511726,3794470⟩,
  ⟨3511653,3794402⟩,
  ⟨3511580,3794335⟩,
  ⟨3511507,3794267⟩,
  ⟨3511434,3794199⟩,
  ⟨3511361,3794132⟩,
  ⟨3511288,3794064⟩,
  ⟨3511215,3793996⟩,
  ⟨3511142,3793929⟩,
  ⟨3511069,3793861⟩,
  ⟨3510996,3793793⟩,
  ⟨3510923,3793726⟩,
  ⟨3510850,3793658⟩,
  ⟨3510777,3793590⟩,
  ⟨3510704,3793523⟩,
  ⟨3510631,3793455⟩,
  ⟨3510558,3793388⟩,
  ⟨3510485,3793320⟩,
  ⟨3510413,3793253⟩,
  ⟨3510340,3793185⟩,
  ⟨3510267,3793117⟩,
  ⟨3510194,3793050⟩,
  ⟨3510121,3792982⟩,
  ⟨3510048,3792915⟩,
  ⟨3509975,3792847⟩,
  ⟨3509903,3792780⟩,
  ⟨3509830,3792712⟩,
  ⟨3509757,3792645⟩,
  ⟨3509684,3792577⟩,
  ⟨3509611,3792510⟩,
  ⟨3509538,3792442⟩
]

theorem screenA130300Block07328_07360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07328 screenA130300Boundary07360 screenA130300Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7328 screenA130300Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07360_07392 : List CellEndpoint := [
  ⟨3509466,3792375⟩,
  ⟨3509393,3792307⟩,
  ⟨3509320,3792240⟩,
  ⟨3509247,3792173⟩,
  ⟨3509175,3792105⟩,
  ⟨3509102,3792038⟩,
  ⟨3509029,3791970⟩,
  ⟨3508956,3791903⟩,
  ⟨3508884,3791835⟩,
  ⟨3508811,3791768⟩,
  ⟨3508738,3791701⟩,
  ⟨3508666,3791633⟩,
  ⟨3508593,3791566⟩,
  ⟨3508520,3791499⟩,
  ⟨3508447,3791431⟩,
  ⟨3508375,3791364⟩,
  ⟨3508302,3791297⟩,
  ⟨3508230,3791229⟩,
  ⟨3508157,3791162⟩,
  ⟨3508084,3791095⟩,
  ⟨3508012,3791027⟩,
  ⟨3507939,3790960⟩,
  ⟨3507866,3790893⟩,
  ⟨3507794,3790825⟩,
  ⟨3507721,3790758⟩,
  ⟨3507649,3790691⟩,
  ⟨3507576,3790624⟩,
  ⟨3507503,3790556⟩,
  ⟨3507431,3790489⟩,
  ⟨3507358,3790422⟩,
  ⟨3507286,3790355⟩,
  ⟨3507213,3790287⟩
]

theorem screenA130300Block07360_07392 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07360 screenA130300Boundary07392 screenA130300Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7360 screenA130300Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07392_07424 : List CellEndpoint := [
  ⟨3507141,3790220⟩,
  ⟨3507068,3790153⟩,
  ⟨3506996,3790086⟩,
  ⟨3506923,3790019⟩,
  ⟨3506851,3789951⟩,
  ⟨3506778,3789884⟩,
  ⟨3506706,3789817⟩,
  ⟨3506633,3789750⟩,
  ⟨3506561,3789683⟩,
  ⟨3506488,3789616⟩,
  ⟨3506416,3789549⟩,
  ⟨3506343,3789481⟩,
  ⟨3506271,3789414⟩,
  ⟨3506199,3789347⟩,
  ⟨3506126,3789280⟩,
  ⟨3506054,3789213⟩,
  ⟨3505981,3789146⟩,
  ⟨3505909,3789079⟩,
  ⟨3505837,3789012⟩,
  ⟨3505764,3788945⟩,
  ⟨3505692,3788878⟩,
  ⟨3505619,3788811⟩,
  ⟨3505547,3788744⟩,
  ⟨3505475,3788677⟩,
  ⟨3505402,3788610⟩,
  ⟨3505330,3788543⟩,
  ⟨3505258,3788476⟩,
  ⟨3505185,3788409⟩,
  ⟨3505113,3788342⟩,
  ⟨3505041,3788275⟩,
  ⟨3504969,3788208⟩,
  ⟨3504896,3788141⟩
]

theorem screenA130300Block07392_07424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07392 screenA130300Boundary07424 screenA130300Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7392 screenA130300Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07424_07456 : List CellEndpoint := [
  ⟨3504824,3788074⟩,
  ⟨3504752,3788007⟩,
  ⟨3504680,3787940⟩,
  ⟨3504607,3787873⟩,
  ⟨3504535,3787806⟩,
  ⟨3504463,3787739⟩,
  ⟨3504391,3787672⟩,
  ⟨3504318,3787605⟩,
  ⟨3504246,3787538⟩,
  ⟨3504174,3787472⟩,
  ⟨3504102,3787405⟩,
  ⟨3504030,3787338⟩,
  ⟨3503957,3787271⟩,
  ⟨3503885,3787204⟩,
  ⟨3503813,3787137⟩,
  ⟨3503741,3787070⟩,
  ⟨3503669,3787004⟩,
  ⟨3503597,3786937⟩,
  ⟨3503525,3786870⟩,
  ⟨3503453,3786803⟩,
  ⟨3503380,3786736⟩,
  ⟨3503308,3786670⟩,
  ⟨3503236,3786603⟩,
  ⟨3503164,3786536⟩,
  ⟨3503092,3786469⟩,
  ⟨3503020,3786403⟩,
  ⟨3502948,3786336⟩,
  ⟨3502876,3786269⟩,
  ⟨3502804,3786202⟩,
  ⟨3502732,3786136⟩,
  ⟨3502660,3786069⟩,
  ⟨3502588,3786002⟩
]

theorem screenA130300Block07424_07456 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07424 screenA130300Boundary07456 screenA130300Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7424 screenA130300Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07456_07488 : List CellEndpoint := [
  ⟨3502516,3785936⟩,
  ⟨3502444,3785869⟩,
  ⟨3502372,3785802⟩,
  ⟨3502300,3785736⟩,
  ⟨3502228,3785669⟩,
  ⟨3502156,3785602⟩,
  ⟨3502084,3785536⟩,
  ⟨3502012,3785469⟩,
  ⟨3501940,3785402⟩,
  ⟨3501868,3785336⟩,
  ⟨3501796,3785269⟩,
  ⟨3501724,3785202⟩,
  ⟨3501652,3785136⟩,
  ⟨3501580,3785069⟩,
  ⟨3501509,3785003⟩,
  ⟨3501437,3784936⟩,
  ⟨3501365,3784869⟩,
  ⟨3501293,3784803⟩,
  ⟨3501221,3784736⟩,
  ⟨3501149,3784670⟩,
  ⟨3501077,3784603⟩,
  ⟨3501005,3784537⟩,
  ⟨3500934,3784470⟩,
  ⟨3500862,3784404⟩,
  ⟨3500790,3784337⟩,
  ⟨3500718,3784271⟩,
  ⟨3500646,3784204⟩,
  ⟨3500575,3784138⟩,
  ⟨3500503,3784071⟩,
  ⟨3500431,3784005⟩,
  ⟨3500359,3783938⟩,
  ⟨3500287,3783872⟩
]

theorem screenA130300Block07456_07488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07456 screenA130300Boundary07488 screenA130300Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7456 screenA130300Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07488_07520 : List CellEndpoint := [
  ⟨3500216,3783805⟩,
  ⟨3500144,3783739⟩,
  ⟨3500072,3783673⟩,
  ⟨3500000,3783606⟩,
  ⟨3499929,3783540⟩,
  ⟨3499857,3783473⟩,
  ⟨3499785,3783407⟩,
  ⟨3499714,3783340⟩,
  ⟨3499642,3783274⟩,
  ⟨3499570,3783208⟩,
  ⟨3499498,3783141⟩,
  ⟨3499427,3783075⟩,
  ⟨3499355,3783009⟩,
  ⟨3499283,3782942⟩,
  ⟨3499212,3782876⟩,
  ⟨3499140,3782810⟩,
  ⟨3499069,3782743⟩,
  ⟨3498997,3782677⟩,
  ⟨3498925,3782611⟩,
  ⟨3498854,3782544⟩,
  ⟨3498782,3782478⟩,
  ⟨3498711,3782412⟩,
  ⟨3498639,3782346⟩,
  ⟨3498567,3782279⟩,
  ⟨3498496,3782213⟩,
  ⟨3498424,3782147⟩,
  ⟨3498353,3782081⟩,
  ⟨3498281,3782014⟩,
  ⟨3498210,3781948⟩,
  ⟨3498138,3781882⟩,
  ⟨3498067,3781816⟩,
  ⟨3497995,3781749⟩
]

theorem screenA130300Block07488_07520 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07488 screenA130300Boundary07520 screenA130300Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7488 screenA130300Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07520_07552 : List CellEndpoint := [
  ⟨3497924,3781683⟩,
  ⟨3497852,3781617⟩,
  ⟨3497781,3781551⟩,
  ⟨3497709,3781485⟩,
  ⟨3497638,3781419⟩,
  ⟨3497566,3781352⟩,
  ⟨3497495,3781286⟩,
  ⟨3497423,3781220⟩,
  ⟨3497352,3781154⟩,
  ⟨3497280,3781088⟩,
  ⟨3497209,3781022⟩,
  ⟨3497138,3780956⟩,
  ⟨3497066,3780889⟩,
  ⟨3496995,3780823⟩,
  ⟨3496923,3780757⟩,
  ⟨3496852,3780691⟩,
  ⟨3496781,3780625⟩,
  ⟨3496709,3780559⟩,
  ⟨3496638,3780493⟩,
  ⟨3496567,3780427⟩,
  ⟨3496495,3780361⟩,
  ⟨3496424,3780295⟩,
  ⟨3496353,3780229⟩,
  ⟨3496281,3780163⟩,
  ⟨3496210,3780097⟩,
  ⟨3496139,3780031⟩,
  ⟨3496067,3779965⟩,
  ⟨3495996,3779899⟩,
  ⟨3495925,3779833⟩,
  ⟨3495854,3779767⟩,
  ⟨3495782,3779701⟩,
  ⟨3495711,3779635⟩
]

theorem screenA130300Block07520_07552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07520 screenA130300Boundary07552 screenA130300Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7520 screenA130300Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07552_07584 : List CellEndpoint := [
  ⟨3495640,3779569⟩,
  ⟨3495569,3779503⟩,
  ⟨3495497,3779437⟩,
  ⟨3495426,3779371⟩,
  ⟨3495355,3779305⟩,
  ⟨3495284,3779239⟩,
  ⟨3495213,3779173⟩,
  ⟨3495141,3779108⟩,
  ⟨3495070,3779042⟩,
  ⟨3494999,3778976⟩,
  ⟨3494928,3778910⟩,
  ⟨3494857,3778844⟩,
  ⟨3494785,3778778⟩,
  ⟨3494714,3778712⟩,
  ⟨3494643,3778647⟩,
  ⟨3494572,3778581⟩,
  ⟨3494501,3778515⟩,
  ⟨3494430,3778449⟩,
  ⟨3494359,3778383⟩,
  ⟨3494288,3778317⟩,
  ⟨3494216,3778252⟩,
  ⟨3494145,3778186⟩,
  ⟨3494074,3778120⟩,
  ⟨3494003,3778054⟩,
  ⟨3493932,3777989⟩,
  ⟨3493861,3777923⟩,
  ⟨3493790,3777857⟩,
  ⟨3493719,3777791⟩,
  ⟨3493648,3777726⟩,
  ⟨3493577,3777660⟩,
  ⟨3493506,3777594⟩,
  ⟨3493435,3777528⟩
]

theorem screenA130300Block07552_07584 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07552 screenA130300Boundary07584 screenA130300Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7552 screenA130300Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07584_07616 : List CellEndpoint := [
  ⟨3493364,3777463⟩,
  ⟨3493293,3777397⟩,
  ⟨3493222,3777331⟩,
  ⟨3493151,3777266⟩,
  ⟨3493080,3777200⟩,
  ⟨3493009,3777134⟩,
  ⟨3492938,3777069⟩,
  ⟨3492867,3777003⟩,
  ⟨3492796,3776937⟩,
  ⟨3492725,3776872⟩,
  ⟨3492654,3776806⟩,
  ⟨3492583,3776740⟩,
  ⟨3492512,3776675⟩,
  ⟨3492441,3776609⟩,
  ⟨3492371,3776544⟩,
  ⟨3492300,3776478⟩,
  ⟨3492229,3776412⟩,
  ⟨3492158,3776347⟩,
  ⟨3492087,3776281⟩,
  ⟨3492016,3776216⟩,
  ⟨3491945,3776150⟩,
  ⟨3491875,3776085⟩,
  ⟨3491804,3776019⟩,
  ⟨3491733,3775954⟩,
  ⟨3491662,3775888⟩,
  ⟨3491591,3775823⟩,
  ⟨3491521,3775757⟩,
  ⟨3491450,3775692⟩,
  ⟨3491379,3775626⟩,
  ⟨3491308,3775561⟩,
  ⟨3491237,3775495⟩,
  ⟨3491167,3775430⟩
]

theorem screenA130300Block07584_07616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07584 screenA130300Boundary07616 screenA130300Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7584 screenA130300Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07616_07648 : List CellEndpoint := [
  ⟨3491096,3775364⟩,
  ⟨3491025,3775299⟩,
  ⟨3490954,3775233⟩,
  ⟨3490884,3775168⟩,
  ⟨3490813,3775102⟩,
  ⟨3490742,3775037⟩,
  ⟨3490672,3774972⟩,
  ⟨3490601,3774906⟩,
  ⟨3490530,3774841⟩,
  ⟨3490459,3774775⟩,
  ⟨3490389,3774710⟩,
  ⟨3490318,3774645⟩,
  ⟨3490247,3774579⟩,
  ⟨3490177,3774514⟩,
  ⟨3490106,3774449⟩,
  ⟨3490036,3774383⟩,
  ⟨3489965,3774318⟩,
  ⟨3489894,3774253⟩,
  ⟨3489824,3774187⟩,
  ⟨3489753,3774122⟩,
  ⟨3489682,3774057⟩,
  ⟨3489612,3773991⟩,
  ⟨3489541,3773926⟩,
  ⟨3489471,3773861⟩,
  ⟨3489400,3773795⟩,
  ⟨3489330,3773730⟩,
  ⟨3489259,3773665⟩,
  ⟨3489189,3773600⟩,
  ⟨3489118,3773534⟩,
  ⟨3489047,3773469⟩,
  ⟨3488977,3773404⟩,
  ⟨3488906,3773339⟩
]

theorem screenA130300Block07616_07648 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07616 screenA130300Boundary07648 screenA130300Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7616 screenA130300Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07648_07680 : List CellEndpoint := [
  ⟨3488836,3773273⟩,
  ⟨3488765,3773208⟩,
  ⟨3488695,3773143⟩,
  ⟨3488624,3773078⟩,
  ⟨3488554,3773013⟩,
  ⟨3488484,3772948⟩,
  ⟨3488413,3772882⟩,
  ⟨3488343,3772817⟩,
  ⟨3488272,3772752⟩,
  ⟨3488202,3772687⟩,
  ⟨3488131,3772622⟩,
  ⟨3488061,3772557⟩,
  ⟨3487990,3772491⟩,
  ⟨3487920,3772426⟩,
  ⟨3487850,3772361⟩,
  ⟨3487779,3772296⟩,
  ⟨3487709,3772231⟩,
  ⟨3487638,3772166⟩,
  ⟨3487568,3772101⟩,
  ⟨3487498,3772036⟩,
  ⟨3487427,3771971⟩,
  ⟨3487357,3771906⟩,
  ⟨3487287,3771841⟩,
  ⟨3487216,3771776⟩,
  ⟨3487146,3771711⟩,
  ⟨3487076,3771645⟩,
  ⟨3487005,3771580⟩,
  ⟨3486935,3771515⟩,
  ⟨3486865,3771450⟩,
  ⟨3486794,3771385⟩,
  ⟨3486724,3771320⟩,
  ⟨3486654,3771255⟩
]

theorem screenA130300Block07648_07680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07648 screenA130300Boundary07680 screenA130300Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 7648 screenA130300Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows07168_07232 : List CellEndpoint := screenA130300Rows07168_07200++screenA130300Rows07200_07232
theorem screenA130300Block07168_07232 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary07232 screenA130300Rows07168_07232 :=
  screenA130300Block07168_07200.append screenA130300Block07200_07232

def screenA130300Rows07232_07296 : List CellEndpoint := screenA130300Rows07232_07264++screenA130300Rows07264_07296
theorem screenA130300Block07232_07296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07232 screenA130300Boundary07296 screenA130300Rows07232_07296 :=
  screenA130300Block07232_07264.append screenA130300Block07264_07296

def screenA130300Rows07168_07296 : List CellEndpoint := screenA130300Rows07168_07232++screenA130300Rows07232_07296
theorem screenA130300Block07168_07296 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary07296 screenA130300Rows07168_07296 :=
  screenA130300Block07168_07232.append screenA130300Block07232_07296

def screenA130300Rows07296_07360 : List CellEndpoint := screenA130300Rows07296_07328++screenA130300Rows07328_07360
theorem screenA130300Block07296_07360 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07296 screenA130300Boundary07360 screenA130300Rows07296_07360 :=
  screenA130300Block07296_07328.append screenA130300Block07328_07360

def screenA130300Rows07360_07424 : List CellEndpoint := screenA130300Rows07360_07392++screenA130300Rows07392_07424
theorem screenA130300Block07360_07424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07360 screenA130300Boundary07424 screenA130300Rows07360_07424 :=
  screenA130300Block07360_07392.append screenA130300Block07392_07424

def screenA130300Rows07296_07424 : List CellEndpoint := screenA130300Rows07296_07360++screenA130300Rows07360_07424
theorem screenA130300Block07296_07424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07296 screenA130300Boundary07424 screenA130300Rows07296_07424 :=
  screenA130300Block07296_07360.append screenA130300Block07360_07424

def screenA130300Rows07168_07424 : List CellEndpoint := screenA130300Rows07168_07296++screenA130300Rows07296_07424
theorem screenA130300Block07168_07424 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary07424 screenA130300Rows07168_07424 :=
  screenA130300Block07168_07296.append screenA130300Block07296_07424

def screenA130300Rows07424_07488 : List CellEndpoint := screenA130300Rows07424_07456++screenA130300Rows07456_07488
theorem screenA130300Block07424_07488 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07424 screenA130300Boundary07488 screenA130300Rows07424_07488 :=
  screenA130300Block07424_07456.append screenA130300Block07456_07488

def screenA130300Rows07488_07552 : List CellEndpoint := screenA130300Rows07488_07520++screenA130300Rows07520_07552
theorem screenA130300Block07488_07552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07488 screenA130300Boundary07552 screenA130300Rows07488_07552 :=
  screenA130300Block07488_07520.append screenA130300Block07520_07552

def screenA130300Rows07424_07552 : List CellEndpoint := screenA130300Rows07424_07488++screenA130300Rows07488_07552
theorem screenA130300Block07424_07552 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07424 screenA130300Boundary07552 screenA130300Rows07424_07552 :=
  screenA130300Block07424_07488.append screenA130300Block07488_07552

def screenA130300Rows07552_07616 : List CellEndpoint := screenA130300Rows07552_07584++screenA130300Rows07584_07616
theorem screenA130300Block07552_07616 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07552 screenA130300Boundary07616 screenA130300Rows07552_07616 :=
  screenA130300Block07552_07584.append screenA130300Block07584_07616

def screenA130300Rows07616_07680 : List CellEndpoint := screenA130300Rows07616_07648++screenA130300Rows07648_07680
theorem screenA130300Block07616_07680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07616 screenA130300Boundary07680 screenA130300Rows07616_07680 :=
  screenA130300Block07616_07648.append screenA130300Block07648_07680

def screenA130300Rows07552_07680 : List CellEndpoint := screenA130300Rows07552_07616++screenA130300Rows07616_07680
theorem screenA130300Block07552_07680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07552 screenA130300Boundary07680 screenA130300Rows07552_07680 :=
  screenA130300Block07552_07616.append screenA130300Block07616_07680

def screenA130300Rows07424_07680 : List CellEndpoint := screenA130300Rows07424_07552++screenA130300Rows07552_07680
theorem screenA130300Block07424_07680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07424 screenA130300Boundary07680 screenA130300Rows07424_07680 :=
  screenA130300Block07424_07552.append screenA130300Block07552_07680

def screenA130300Rows07168_07680 : List CellEndpoint := screenA130300Rows07168_07424++screenA130300Rows07424_07680
theorem screenA130300Block07168_07680 : GridCertificateBlock screenA130300Parameters screenA130300Boundary07168 screenA130300Boundary07680 screenA130300Rows07168_07680 :=
  screenA130300Block07168_07424.append screenA130300Block07424_07680

end V8.RealModel.ScreenGrid
