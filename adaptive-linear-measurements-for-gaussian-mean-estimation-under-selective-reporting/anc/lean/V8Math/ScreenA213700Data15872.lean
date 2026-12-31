import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows15872_15904 : List CellEndpoint := [
  ⟨3218344,3532178⟩,
  ⟨3218305,3532144⟩,
  ⟨3218267,3532111⟩,
  ⟨3218229,3532078⟩,
  ⟨3218191,3532044⟩,
  ⟨3218152,3532011⟩,
  ⟨3218114,3531978⟩,
  ⟨3218076,3531944⟩,
  ⟨3218037,3531911⟩,
  ⟨3217999,3531878⟩,
  ⟨3217961,3531844⟩,
  ⟨3217923,3531811⟩,
  ⟨3217884,3531778⟩,
  ⟨3217846,3531745⟩,
  ⟨3217808,3531711⟩,
  ⟨3217770,3531678⟩,
  ⟨3217731,3531645⟩,
  ⟨3217693,3531611⟩,
  ⟨3217655,3531578⟩,
  ⟨3217617,3531545⟩,
  ⟨3217578,3531512⟩,
  ⟨3217540,3531478⟩,
  ⟨3217502,3531445⟩,
  ⟨3217464,3531412⟩,
  ⟨3217426,3531378⟩,
  ⟨3217387,3531345⟩,
  ⟨3217349,3531312⟩,
  ⟨3217311,3531279⟩,
  ⟨3217273,3531245⟩,
  ⟨3217234,3531212⟩,
  ⟨3217196,3531179⟩,
  ⟨3217158,3531146⟩
]

theorem screenA213700Block15872_15904 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15872 screenA213700Boundary15904 screenA213700Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15872 screenA213700Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15904_15936 : List CellEndpoint := [
  ⟨3217120,3531112⟩,
  ⟨3217081,3531079⟩,
  ⟨3217043,3531046⟩,
  ⟨3217005,3531012⟩,
  ⟨3216967,3530979⟩,
  ⟨3216929,3530946⟩,
  ⟨3216890,3530913⟩,
  ⟨3216852,3530879⟩,
  ⟨3216814,3530846⟩,
  ⟨3216776,3530813⟩,
  ⟨3216738,3530780⟩,
  ⟨3216699,3530746⟩,
  ⟨3216661,3530713⟩,
  ⟨3216623,3530680⟩,
  ⟨3216585,3530647⟩,
  ⟨3216547,3530614⟩,
  ⟨3216508,3530580⟩,
  ⟨3216470,3530547⟩,
  ⟨3216432,3530514⟩,
  ⟨3216394,3530481⟩,
  ⟨3216356,3530447⟩,
  ⟨3216317,3530414⟩,
  ⟨3216279,3530381⟩,
  ⟨3216241,3530348⟩,
  ⟨3216203,3530314⟩,
  ⟨3216165,3530281⟩,
  ⟨3216126,3530248⟩,
  ⟨3216088,3530215⟩,
  ⟨3216050,3530182⟩,
  ⟨3216012,3530148⟩,
  ⟨3215974,3530115⟩,
  ⟨3215936,3530082⟩
]

theorem screenA213700Block15904_15936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15904 screenA213700Boundary15936 screenA213700Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15904 screenA213700Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15936_15968 : List CellEndpoint := [
  ⟨3215897,3530049⟩,
  ⟨3215859,3530016⟩,
  ⟨3215821,3529982⟩,
  ⟨3215783,3529949⟩,
  ⟨3215745,3529916⟩,
  ⟨3215707,3529883⟩,
  ⟨3215668,3529850⟩,
  ⟨3215630,3529816⟩,
  ⟨3215592,3529783⟩,
  ⟨3215554,3529750⟩,
  ⟨3215516,3529717⟩,
  ⟨3215478,3529684⟩,
  ⟨3215439,3529650⟩,
  ⟨3215401,3529617⟩,
  ⟨3215363,3529584⟩,
  ⟨3215325,3529551⟩,
  ⟨3215287,3529518⟩,
  ⟨3215249,3529485⟩,
  ⟨3215211,3529451⟩,
  ⟨3215173,3529418⟩,
  ⟨3215134,3529385⟩,
  ⟨3215096,3529352⟩,
  ⟨3215058,3529319⟩,
  ⟨3215020,3529286⟩,
  ⟨3214982,3529252⟩,
  ⟨3214944,3529219⟩,
  ⟨3214906,3529186⟩,
  ⟨3214867,3529153⟩,
  ⟨3214829,3529120⟩,
  ⟨3214791,3529087⟩,
  ⟨3214753,3529054⟩,
  ⟨3214715,3529020⟩
]

theorem screenA213700Block15936_15968 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15936 screenA213700Boundary15968 screenA213700Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15936 screenA213700Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15968_16000 : List CellEndpoint := [
  ⟨3214677,3528987⟩,
  ⟨3214639,3528954⟩,
  ⟨3214601,3528921⟩,
  ⟨3214563,3528888⟩,
  ⟨3214524,3528855⟩,
  ⟨3214486,3528822⟩,
  ⟨3214448,3528788⟩,
  ⟨3214410,3528755⟩,
  ⟨3214372,3528722⟩,
  ⟨3214334,3528689⟩,
  ⟨3214296,3528656⟩,
  ⟨3214258,3528623⟩,
  ⟨3214220,3528590⟩,
  ⟨3214182,3528556⟩,
  ⟨3214144,3528523⟩,
  ⟨3214105,3528490⟩,
  ⟨3214067,3528457⟩,
  ⟨3214029,3528424⟩,
  ⟨3213991,3528391⟩,
  ⟨3213953,3528358⟩,
  ⟨3213915,3528325⟩,
  ⟨3213877,3528292⟩,
  ⟨3213839,3528258⟩,
  ⟨3213801,3528225⟩,
  ⟨3213763,3528192⟩,
  ⟨3213725,3528159⟩,
  ⟨3213687,3528126⟩,
  ⟨3213649,3528093⟩,
  ⟨3213610,3528060⟩,
  ⟨3213572,3528027⟩,
  ⟨3213534,3527994⟩,
  ⟨3213496,3527961⟩
]

theorem screenA213700Block15968_16000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15968 screenA213700Boundary16000 screenA213700Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 15968 screenA213700Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16000_16032 : List CellEndpoint := [
  ⟨3213458,3527927⟩,
  ⟨3213420,3527894⟩,
  ⟨3213382,3527861⟩,
  ⟨3213344,3527828⟩,
  ⟨3213306,3527795⟩,
  ⟨3213268,3527762⟩,
  ⟨3213230,3527729⟩,
  ⟨3213192,3527696⟩,
  ⟨3213154,3527663⟩,
  ⟨3213116,3527630⟩,
  ⟨3213078,3527597⟩,
  ⟨3213040,3527564⟩,
  ⟨3213002,3527531⟩,
  ⟨3212964,3527497⟩,
  ⟨3212926,3527464⟩,
  ⟨3212888,3527431⟩,
  ⟨3212850,3527398⟩,
  ⟨3212812,3527365⟩,
  ⟨3212774,3527332⟩,
  ⟨3212736,3527299⟩,
  ⟨3212698,3527266⟩,
  ⟨3212659,3527233⟩,
  ⟨3212621,3527200⟩,
  ⟨3212583,3527167⟩,
  ⟨3212545,3527134⟩,
  ⟨3212507,3527101⟩,
  ⟨3212469,3527068⟩,
  ⟨3212431,3527035⟩,
  ⟨3212393,3527002⟩,
  ⟨3212355,3526969⟩,
  ⟨3212317,3526936⟩,
  ⟨3212279,3526903⟩
]

theorem screenA213700Block16000_16032 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16000 screenA213700Boundary16032 screenA213700Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16000 screenA213700Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16032_16064 : List CellEndpoint := [
  ⟨3212241,3526870⟩,
  ⟨3212203,3526837⟩,
  ⟨3212165,3526803⟩,
  ⟨3212127,3526770⟩,
  ⟨3212089,3526737⟩,
  ⟨3212051,3526704⟩,
  ⟨3212013,3526671⟩,
  ⟨3211975,3526638⟩,
  ⟨3211937,3526605⟩,
  ⟨3211899,3526572⟩,
  ⟨3211862,3526539⟩,
  ⟨3211824,3526506⟩,
  ⟨3211786,3526473⟩,
  ⟨3211748,3526440⟩,
  ⟨3211710,3526407⟩,
  ⟨3211672,3526374⟩,
  ⟨3211634,3526341⟩,
  ⟨3211596,3526308⟩,
  ⟨3211558,3526275⟩,
  ⟨3211520,3526242⟩,
  ⟨3211482,3526209⟩,
  ⟨3211444,3526176⟩,
  ⟨3211406,3526143⟩,
  ⟨3211368,3526110⟩,
  ⟨3211330,3526077⟩,
  ⟨3211292,3526044⟩,
  ⟨3211254,3526011⟩,
  ⟨3211216,3525978⟩,
  ⟨3211178,3525945⟩,
  ⟨3211140,3525912⟩,
  ⟨3211102,3525879⟩,
  ⟨3211064,3525846⟩
]

theorem screenA213700Block16032_16064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16032 screenA213700Boundary16064 screenA213700Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16032 screenA213700Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16064_16096 : List CellEndpoint := [
  ⟨3211026,3525813⟩,
  ⟨3210988,3525780⟩,
  ⟨3210950,3525748⟩,
  ⟨3210912,3525715⟩,
  ⟨3210875,3525682⟩,
  ⟨3210837,3525649⟩,
  ⟨3210799,3525616⟩,
  ⟨3210761,3525583⟩,
  ⟨3210723,3525550⟩,
  ⟨3210685,3525517⟩,
  ⟨3210647,3525484⟩,
  ⟨3210609,3525451⟩,
  ⟨3210571,3525418⟩,
  ⟨3210533,3525385⟩,
  ⟨3210495,3525352⟩,
  ⟨3210457,3525319⟩,
  ⟨3210419,3525286⟩,
  ⟨3210381,3525253⟩,
  ⟨3210344,3525220⟩,
  ⟨3210306,3525187⟩,
  ⟨3210268,3525154⟩,
  ⟨3210230,3525121⟩,
  ⟨3210192,3525088⟩,
  ⟨3210154,3525056⟩,
  ⟨3210116,3525023⟩,
  ⟨3210078,3524990⟩,
  ⟨3210040,3524957⟩,
  ⟨3210002,3524924⟩,
  ⟨3209965,3524891⟩,
  ⟨3209927,3524858⟩,
  ⟨3209889,3524825⟩,
  ⟨3209851,3524792⟩
]

theorem screenA213700Block16064_16096 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16064 screenA213700Boundary16096 screenA213700Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16064 screenA213700Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16096_16128 : List CellEndpoint := [
  ⟨3209813,3524759⟩,
  ⟨3209775,3524726⟩,
  ⟨3209737,3524693⟩,
  ⟨3209699,3524660⟩,
  ⟨3209661,3524628⟩,
  ⟨3209624,3524595⟩,
  ⟨3209586,3524562⟩,
  ⟨3209548,3524529⟩,
  ⟨3209510,3524496⟩,
  ⟨3209472,3524463⟩,
  ⟨3209434,3524430⟩,
  ⟨3209396,3524397⟩,
  ⟨3209358,3524364⟩,
  ⟨3209321,3524331⟩,
  ⟨3209283,3524299⟩,
  ⟨3209245,3524266⟩,
  ⟨3209207,3524233⟩,
  ⟨3209169,3524200⟩,
  ⟨3209131,3524167⟩,
  ⟨3209093,3524134⟩,
  ⟨3209056,3524101⟩,
  ⟨3209018,3524068⟩,
  ⟨3208980,3524035⟩,
  ⟨3208942,3524003⟩,
  ⟨3208904,3523970⟩,
  ⟨3208866,3523937⟩,
  ⟨3208829,3523904⟩,
  ⟨3208791,3523871⟩,
  ⟨3208753,3523838⟩,
  ⟨3208715,3523805⟩,
  ⟨3208677,3523772⟩,
  ⟨3208639,3523740⟩
]

theorem screenA213700Block16096_16128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16096 screenA213700Boundary16128 screenA213700Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16096 screenA213700Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16128_16160 : List CellEndpoint := [
  ⟨3208601,3523707⟩,
  ⟨3208564,3523674⟩,
  ⟨3208526,3523641⟩,
  ⟨3208488,3523608⟩,
  ⟨3208450,3523575⟩,
  ⟨3208412,3523542⟩,
  ⟨3208374,3523510⟩,
  ⟨3208337,3523477⟩,
  ⟨3208299,3523444⟩,
  ⟨3208261,3523411⟩,
  ⟨3208223,3523378⟩,
  ⟨3208185,3523345⟩,
  ⟨3208148,3523313⟩,
  ⟨3208110,3523280⟩,
  ⟨3208072,3523247⟩,
  ⟨3208034,3523214⟩,
  ⟨3207996,3523181⟩,
  ⟨3207958,3523148⟩,
  ⟨3207921,3523116⟩,
  ⟨3207883,3523083⟩,
  ⟨3207845,3523050⟩,
  ⟨3207807,3523017⟩,
  ⟨3207769,3522984⟩,
  ⟨3207732,3522951⟩,
  ⟨3207694,3522919⟩,
  ⟨3207656,3522886⟩,
  ⟨3207618,3522853⟩,
  ⟨3207581,3522820⟩,
  ⟨3207543,3522787⟩,
  ⟨3207505,3522755⟩,
  ⟨3207467,3522722⟩,
  ⟨3207429,3522689⟩
]

theorem screenA213700Block16128_16160 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16128 screenA213700Boundary16160 screenA213700Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16128 screenA213700Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16160_16192 : List CellEndpoint := [
  ⟨3207392,3522656⟩,
  ⟨3207354,3522623⟩,
  ⟨3207316,3522590⟩,
  ⟨3207278,3522558⟩,
  ⟨3207240,3522525⟩,
  ⟨3207203,3522492⟩,
  ⟨3207165,3522459⟩,
  ⟨3207127,3522427⟩,
  ⟨3207089,3522394⟩,
  ⟨3207052,3522361⟩,
  ⟨3207014,3522328⟩,
  ⟨3206976,3522295⟩,
  ⟨3206938,3522263⟩,
  ⟨3206901,3522230⟩,
  ⟨3206863,3522197⟩,
  ⟨3206825,3522164⟩,
  ⟨3206787,3522131⟩,
  ⟨3206750,3522099⟩,
  ⟨3206712,3522066⟩,
  ⟨3206674,3522033⟩,
  ⟨3206636,3522000⟩,
  ⟨3206599,3521968⟩,
  ⟨3206561,3521935⟩,
  ⟨3206523,3521902⟩,
  ⟨3206485,3521869⟩,
  ⟨3206448,3521837⟩,
  ⟨3206410,3521804⟩,
  ⟨3206372,3521771⟩,
  ⟨3206334,3521738⟩,
  ⟨3206297,3521706⟩,
  ⟨3206259,3521673⟩,
  ⟨3206221,3521640⟩
]

theorem screenA213700Block16160_16192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16160 screenA213700Boundary16192 screenA213700Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16160 screenA213700Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16192_16224 : List CellEndpoint := [
  ⟨3206183,3521607⟩,
  ⟨3206146,3521575⟩,
  ⟨3206108,3521542⟩,
  ⟨3206070,3521509⟩,
  ⟨3206033,3521476⟩,
  ⟨3205995,3521444⟩,
  ⟨3205957,3521411⟩,
  ⟨3205919,3521378⟩,
  ⟨3205882,3521345⟩,
  ⟨3205844,3521313⟩,
  ⟨3205806,3521280⟩,
  ⟨3205769,3521247⟩,
  ⟨3205731,3521214⟩,
  ⟨3205693,3521182⟩,
  ⟨3205655,3521149⟩,
  ⟨3205618,3521116⟩,
  ⟨3205580,3521084⟩,
  ⟨3205542,3521051⟩,
  ⟨3205505,3521018⟩,
  ⟨3205467,3520985⟩,
  ⟨3205429,3520953⟩,
  ⟨3205392,3520920⟩,
  ⟨3205354,3520887⟩,
  ⟨3205316,3520855⟩,
  ⟨3205279,3520822⟩,
  ⟨3205241,3520789⟩,
  ⟨3205203,3520756⟩,
  ⟨3205165,3520724⟩,
  ⟨3205128,3520691⟩,
  ⟨3205090,3520658⟩,
  ⟨3205052,3520626⟩,
  ⟨3205015,3520593⟩
]

theorem screenA213700Block16192_16224 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16192 screenA213700Boundary16224 screenA213700Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16192 screenA213700Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16224_16256 : List CellEndpoint := [
  ⟨3204977,3520560⟩,
  ⟨3204939,3520528⟩,
  ⟨3204902,3520495⟩,
  ⟨3204864,3520462⟩,
  ⟨3204826,3520429⟩,
  ⟨3204789,3520397⟩,
  ⟨3204751,3520364⟩,
  ⟨3204713,3520331⟩,
  ⟨3204676,3520299⟩,
  ⟨3204638,3520266⟩,
  ⟨3204600,3520233⟩,
  ⟨3204563,3520201⟩,
  ⟨3204525,3520168⟩,
  ⟨3204488,3520135⟩,
  ⟨3204450,3520103⟩,
  ⟨3204412,3520070⟩,
  ⟨3204375,3520037⟩,
  ⟨3204337,3520005⟩,
  ⟨3204299,3519972⟩,
  ⟨3204262,3519939⟩,
  ⟨3204224,3519907⟩,
  ⟨3204186,3519874⟩,
  ⟨3204149,3519841⟩,
  ⟨3204111,3519809⟩,
  ⟨3204074,3519776⟩,
  ⟨3204036,3519743⟩,
  ⟨3203998,3519711⟩,
  ⟨3203961,3519678⟩,
  ⟨3203923,3519646⟩,
  ⟨3203885,3519613⟩,
  ⟨3203848,3519580⟩,
  ⟨3203810,3519548⟩
]

theorem screenA213700Block16224_16256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16224 screenA213700Boundary16256 screenA213700Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16224 screenA213700Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16256_16288 : List CellEndpoint := [
  ⟨3203773,3519515⟩,
  ⟨3203735,3519482⟩,
  ⟨3203697,3519450⟩,
  ⟨3203660,3519417⟩,
  ⟨3203622,3519384⟩,
  ⟨3203584,3519352⟩,
  ⟨3203547,3519319⟩,
  ⟨3203509,3519287⟩,
  ⟨3203472,3519254⟩,
  ⟨3203434,3519221⟩,
  ⟨3203396,3519189⟩,
  ⟨3203359,3519156⟩,
  ⟨3203321,3519123⟩,
  ⟨3203284,3519091⟩,
  ⟨3203246,3519058⟩,
  ⟨3203208,3519026⟩,
  ⟨3203171,3518993⟩,
  ⟨3203133,3518960⟩,
  ⟨3203096,3518928⟩,
  ⟨3203058,3518895⟩,
  ⟨3203021,3518863⟩,
  ⟨3202983,3518830⟩,
  ⟨3202945,3518797⟩,
  ⟨3202908,3518765⟩,
  ⟨3202870,3518732⟩,
  ⟨3202833,3518700⟩,
  ⟨3202795,3518667⟩,
  ⟨3202758,3518634⟩,
  ⟨3202720,3518602⟩,
  ⟨3202682,3518569⟩,
  ⟨3202645,3518537⟩,
  ⟨3202607,3518504⟩
]

theorem screenA213700Block16256_16288 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16256 screenA213700Boundary16288 screenA213700Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16256 screenA213700Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16288_16320 : List CellEndpoint := [
  ⟨3202570,3518472⟩,
  ⟨3202532,3518439⟩,
  ⟨3202495,3518406⟩,
  ⟨3202457,3518374⟩,
  ⟨3202419,3518341⟩,
  ⟨3202382,3518309⟩,
  ⟨3202344,3518276⟩,
  ⟨3202307,3518243⟩,
  ⟨3202269,3518211⟩,
  ⟨3202232,3518178⟩,
  ⟨3202194,3518146⟩,
  ⟨3202157,3518113⟩,
  ⟨3202119,3518081⟩,
  ⟨3202082,3518048⟩,
  ⟨3202044,3518016⟩,
  ⟨3202007,3517983⟩,
  ⟨3201969,3517950⟩,
  ⟨3201931,3517918⟩,
  ⟨3201894,3517885⟩,
  ⟨3201856,3517853⟩,
  ⟨3201819,3517820⟩,
  ⟨3201781,3517788⟩,
  ⟨3201744,3517755⟩,
  ⟨3201706,3517723⟩,
  ⟨3201669,3517690⟩,
  ⟨3201631,3517658⟩,
  ⟨3201594,3517625⟩,
  ⟨3201556,3517592⟩,
  ⟨3201519,3517560⟩,
  ⟨3201481,3517527⟩,
  ⟨3201444,3517495⟩,
  ⟨3201406,3517462⟩
]

theorem screenA213700Block16288_16320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16288 screenA213700Boundary16320 screenA213700Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16288 screenA213700Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16320_16352 : List CellEndpoint := [
  ⟨3201369,3517430⟩,
  ⟨3201331,3517397⟩,
  ⟨3201294,3517365⟩,
  ⟨3201256,3517332⟩,
  ⟨3201219,3517300⟩,
  ⟨3201181,3517267⟩,
  ⟨3201144,3517235⟩,
  ⟨3201106,3517202⟩,
  ⟨3201069,3517170⟩,
  ⟨3201031,3517137⟩,
  ⟨3200994,3517105⟩,
  ⟨3200956,3517072⟩,
  ⟨3200919,3517040⟩,
  ⟨3200881,3517007⟩,
  ⟨3200844,3516975⟩,
  ⟨3200806,3516942⟩,
  ⟨3200769,3516910⟩,
  ⟨3200731,3516877⟩,
  ⟨3200694,3516845⟩,
  ⟨3200656,3516812⟩,
  ⟨3200619,3516780⟩,
  ⟨3200581,3516747⟩,
  ⟨3200544,3516715⟩,
  ⟨3200506,3516682⟩,
  ⟨3200469,3516650⟩,
  ⟨3200431,3516617⟩,
  ⟨3200394,3516585⟩,
  ⟨3200356,3516552⟩,
  ⟨3200319,3516520⟩,
  ⟨3200281,3516487⟩,
  ⟨3200244,3516455⟩,
  ⟨3200207,3516422⟩
]

theorem screenA213700Block16320_16352 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16320 screenA213700Boundary16352 screenA213700Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16320 screenA213700Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows16352_16384 : List CellEndpoint := [
  ⟨3200169,3516390⟩,
  ⟨3200132,3516357⟩,
  ⟨3200094,3516325⟩,
  ⟨3200057,3516293⟩,
  ⟨3200019,3516260⟩,
  ⟨3199982,3516228⟩,
  ⟨3199944,3516195⟩,
  ⟨3199907,3516163⟩,
  ⟨3199869,3516130⟩,
  ⟨3199832,3516098⟩,
  ⟨3199795,3516065⟩,
  ⟨3199757,3516033⟩,
  ⟨3199720,3516000⟩,
  ⟨3199682,3515968⟩,
  ⟨3199645,3515936⟩,
  ⟨3199607,3515903⟩,
  ⟨3199570,3515871⟩,
  ⟨3199533,3515838⟩,
  ⟨3199495,3515806⟩,
  ⟨3199458,3515773⟩,
  ⟨3199420,3515741⟩,
  ⟨3199383,3515708⟩,
  ⟨3199345,3515676⟩,
  ⟨3199308,3515644⟩,
  ⟨3199271,3515611⟩,
  ⟨3199233,3515579⟩,
  ⟨3199196,3515546⟩,
  ⟨3199158,3515514⟩,
  ⟨3199121,3515481⟩,
  ⟨3199083,3515449⟩,
  ⟨3199046,3515417⟩,
  ⟨3199009,3515384⟩
]

theorem screenA213700Block16352_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16352 screenA213700Boundary16384 screenA213700Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 16352 screenA213700Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows15872_15936 : List CellEndpoint := screenA213700Rows15872_15904++screenA213700Rows15904_15936
theorem screenA213700Block15872_15936 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15872 screenA213700Boundary15936 screenA213700Rows15872_15936 :=
  screenA213700Block15872_15904.append screenA213700Block15904_15936

def screenA213700Rows15936_16000 : List CellEndpoint := screenA213700Rows15936_15968++screenA213700Rows15968_16000
theorem screenA213700Block15936_16000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15936 screenA213700Boundary16000 screenA213700Rows15936_16000 :=
  screenA213700Block15936_15968.append screenA213700Block15968_16000

def screenA213700Rows15872_16000 : List CellEndpoint := screenA213700Rows15872_15936++screenA213700Rows15936_16000
theorem screenA213700Block15872_16000 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15872 screenA213700Boundary16000 screenA213700Rows15872_16000 :=
  screenA213700Block15872_15936.append screenA213700Block15936_16000

def screenA213700Rows16000_16064 : List CellEndpoint := screenA213700Rows16000_16032++screenA213700Rows16032_16064
theorem screenA213700Block16000_16064 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16000 screenA213700Boundary16064 screenA213700Rows16000_16064 :=
  screenA213700Block16000_16032.append screenA213700Block16032_16064

def screenA213700Rows16064_16128 : List CellEndpoint := screenA213700Rows16064_16096++screenA213700Rows16096_16128
theorem screenA213700Block16064_16128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16064 screenA213700Boundary16128 screenA213700Rows16064_16128 :=
  screenA213700Block16064_16096.append screenA213700Block16096_16128

def screenA213700Rows16000_16128 : List CellEndpoint := screenA213700Rows16000_16064++screenA213700Rows16064_16128
theorem screenA213700Block16000_16128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16000 screenA213700Boundary16128 screenA213700Rows16000_16128 :=
  screenA213700Block16000_16064.append screenA213700Block16064_16128

def screenA213700Rows15872_16128 : List CellEndpoint := screenA213700Rows15872_16000++screenA213700Rows16000_16128
theorem screenA213700Block15872_16128 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15872 screenA213700Boundary16128 screenA213700Rows15872_16128 :=
  screenA213700Block15872_16000.append screenA213700Block16000_16128

def screenA213700Rows16128_16192 : List CellEndpoint := screenA213700Rows16128_16160++screenA213700Rows16160_16192
theorem screenA213700Block16128_16192 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16128 screenA213700Boundary16192 screenA213700Rows16128_16192 :=
  screenA213700Block16128_16160.append screenA213700Block16160_16192

def screenA213700Rows16192_16256 : List CellEndpoint := screenA213700Rows16192_16224++screenA213700Rows16224_16256
theorem screenA213700Block16192_16256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16192 screenA213700Boundary16256 screenA213700Rows16192_16256 :=
  screenA213700Block16192_16224.append screenA213700Block16224_16256

def screenA213700Rows16128_16256 : List CellEndpoint := screenA213700Rows16128_16192++screenA213700Rows16192_16256
theorem screenA213700Block16128_16256 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16128 screenA213700Boundary16256 screenA213700Rows16128_16256 :=
  screenA213700Block16128_16192.append screenA213700Block16192_16256

def screenA213700Rows16256_16320 : List CellEndpoint := screenA213700Rows16256_16288++screenA213700Rows16288_16320
theorem screenA213700Block16256_16320 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16256 screenA213700Boundary16320 screenA213700Rows16256_16320 :=
  screenA213700Block16256_16288.append screenA213700Block16288_16320

def screenA213700Rows16320_16384 : List CellEndpoint := screenA213700Rows16320_16352++screenA213700Rows16352_16384
theorem screenA213700Block16320_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16320 screenA213700Boundary16384 screenA213700Rows16320_16384 :=
  screenA213700Block16320_16352.append screenA213700Block16352_16384

def screenA213700Rows16256_16384 : List CellEndpoint := screenA213700Rows16256_16320++screenA213700Rows16320_16384
theorem screenA213700Block16256_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16256 screenA213700Boundary16384 screenA213700Rows16256_16384 :=
  screenA213700Block16256_16320.append screenA213700Block16320_16384

def screenA213700Rows16128_16384 : List CellEndpoint := screenA213700Rows16128_16256++screenA213700Rows16256_16384
theorem screenA213700Block16128_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary16128 screenA213700Boundary16384 screenA213700Rows16128_16384 :=
  screenA213700Block16128_16256.append screenA213700Block16256_16384

def screenA213700Rows15872_16384 : List CellEndpoint := screenA213700Rows15872_16128++screenA213700Rows16128_16384
theorem screenA213700Block15872_16384 : GridCertificateBlock screenA213700Parameters screenA213700Boundary15872 screenA213700Boundary16384 screenA213700Rows15872_16384 :=
  screenA213700Block15872_16128.append screenA213700Block16128_16384

end V8.RealModel.ScreenGrid
