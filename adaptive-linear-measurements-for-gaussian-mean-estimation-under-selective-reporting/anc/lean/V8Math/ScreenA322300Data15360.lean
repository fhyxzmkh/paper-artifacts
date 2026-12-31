import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows15360_15392 : List CellEndpoint := [
  ⟨3361516,3662507⟩,
  ⟨3361478,3662474⟩,
  ⟨3361440,3662440⟩,
  ⟨3361402,3662407⟩,
  ⟨3361364,3662374⟩,
  ⟨3361327,3662340⟩,
  ⟨3361289,3662307⟩,
  ⟨3361251,3662274⟩,
  ⟨3361213,3662240⟩,
  ⟨3361176,3662207⟩,
  ⟨3361138,3662174⟩,
  ⟨3361100,3662140⟩,
  ⟨3361062,3662107⟩,
  ⟨3361024,3662074⟩,
  ⟨3360987,3662041⟩,
  ⟨3360949,3662007⟩,
  ⟨3360911,3661974⟩,
  ⟨3360873,3661941⟩,
  ⟨3360836,3661907⟩,
  ⟨3360798,3661874⟩,
  ⟨3360760,3661841⟩,
  ⟨3360722,3661807⟩,
  ⟨3360685,3661774⟩,
  ⟨3360647,3661741⟩,
  ⟨3360609,3661707⟩,
  ⟨3360571,3661674⟩,
  ⟨3360534,3661641⟩,
  ⟨3360496,3661608⟩,
  ⟨3360458,3661574⟩,
  ⟨3360420,3661541⟩,
  ⟨3360383,3661508⟩,
  ⟨3360345,3661474⟩
]

theorem screenA322300Block15360_15392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary15392 screenA322300Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15360 screenA322300Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15392_15424 : List CellEndpoint := [
  ⟨3360307,3661441⟩,
  ⟨3360269,3661408⟩,
  ⟨3360232,3661375⟩,
  ⟨3360194,3661341⟩,
  ⟨3360156,3661308⟩,
  ⟨3360118,3661275⟩,
  ⟨3360081,3661241⟩,
  ⟨3360043,3661208⟩,
  ⟨3360005,3661175⟩,
  ⟨3359967,3661142⟩,
  ⟨3359930,3661108⟩,
  ⟨3359892,3661075⟩,
  ⟨3359854,3661042⟩,
  ⟨3359817,3661009⟩,
  ⟨3359779,3660975⟩,
  ⟨3359741,3660942⟩,
  ⟨3359703,3660909⟩,
  ⟨3359666,3660876⟩,
  ⟨3359628,3660842⟩,
  ⟨3359590,3660809⟩,
  ⟨3359553,3660776⟩,
  ⟨3359515,3660743⟩,
  ⟨3359477,3660709⟩,
  ⟨3359439,3660676⟩,
  ⟨3359402,3660643⟩,
  ⟨3359364,3660610⟩,
  ⟨3359326,3660576⟩,
  ⟨3359289,3660543⟩,
  ⟨3359251,3660510⟩,
  ⟨3359213,3660477⟩,
  ⟨3359176,3660443⟩,
  ⟨3359138,3660410⟩
]

theorem screenA322300Block15392_15424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15392 screenA322300Boundary15424 screenA322300Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15392 screenA322300Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15424_15456 : List CellEndpoint := [
  ⟨3359100,3660377⟩,
  ⟨3359063,3660344⟩,
  ⟨3359025,3660311⟩,
  ⟨3358987,3660277⟩,
  ⟨3358950,3660244⟩,
  ⟨3358912,3660211⟩,
  ⟨3358874,3660178⟩,
  ⟨3358837,3660144⟩,
  ⟨3358799,3660111⟩,
  ⟨3358761,3660078⟩,
  ⟨3358724,3660045⟩,
  ⟨3358686,3660012⟩,
  ⟨3358648,3659978⟩,
  ⟨3358611,3659945⟩,
  ⟨3358573,3659912⟩,
  ⟨3358535,3659879⟩,
  ⟨3358498,3659846⟩,
  ⟨3358460,3659812⟩,
  ⟨3358422,3659779⟩,
  ⟨3358385,3659746⟩,
  ⟨3358347,3659713⟩,
  ⟨3358309,3659680⟩,
  ⟨3358272,3659647⟩,
  ⟨3358234,3659613⟩,
  ⟨3358196,3659580⟩,
  ⟨3358159,3659547⟩,
  ⟨3358121,3659514⟩,
  ⟨3358084,3659481⟩,
  ⟨3358046,3659447⟩,
  ⟨3358008,3659414⟩,
  ⟨3357971,3659381⟩,
  ⟨3357933,3659348⟩
]

theorem screenA322300Block15424_15456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15424 screenA322300Boundary15456 screenA322300Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15424 screenA322300Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15456_15488 : List CellEndpoint := [
  ⟨3357895,3659315⟩,
  ⟨3357858,3659282⟩,
  ⟨3357820,3659248⟩,
  ⟨3357783,3659215⟩,
  ⟨3357745,3659182⟩,
  ⟨3357707,3659149⟩,
  ⟨3357670,3659116⟩,
  ⟨3357632,3659083⟩,
  ⟨3357595,3659050⟩,
  ⟨3357557,3659016⟩,
  ⟨3357519,3658983⟩,
  ⟨3357482,3658950⟩,
  ⟨3357444,3658917⟩,
  ⟨3357407,3658884⟩,
  ⟨3357369,3658851⟩,
  ⟨3357331,3658818⟩,
  ⟨3357294,3658784⟩,
  ⟨3357256,3658751⟩,
  ⟨3357219,3658718⟩,
  ⟨3357181,3658685⟩,
  ⟨3357143,3658652⟩,
  ⟨3357106,3658619⟩,
  ⟨3357068,3658586⟩,
  ⟨3357031,3658553⟩,
  ⟨3356993,3658519⟩,
  ⟨3356956,3658486⟩,
  ⟨3356918,3658453⟩,
  ⟨3356880,3658420⟩,
  ⟨3356843,3658387⟩,
  ⟨3356805,3658354⟩,
  ⟨3356768,3658321⟩,
  ⟨3356730,3658288⟩
]

theorem screenA322300Block15456_15488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15456 screenA322300Boundary15488 screenA322300Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15456 screenA322300Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15488_15520 : List CellEndpoint := [
  ⟨3356693,3658255⟩,
  ⟨3356655,3658221⟩,
  ⟨3356618,3658188⟩,
  ⟨3356580,3658155⟩,
  ⟨3356542,3658122⟩,
  ⟨3356505,3658089⟩,
  ⟨3356467,3658056⟩,
  ⟨3356430,3658023⟩,
  ⟨3356392,3657990⟩,
  ⟨3356355,3657957⟩,
  ⟨3356317,3657924⟩,
  ⟨3356280,3657891⟩,
  ⟨3356242,3657857⟩,
  ⟨3356205,3657824⟩,
  ⟨3356167,3657791⟩,
  ⟨3356130,3657758⟩,
  ⟨3356092,3657725⟩,
  ⟨3356054,3657692⟩,
  ⟨3356017,3657659⟩,
  ⟨3355979,3657626⟩,
  ⟨3355942,3657593⟩,
  ⟨3355904,3657560⟩,
  ⟨3355867,3657527⟩,
  ⟨3355829,3657494⟩,
  ⟨3355792,3657461⟩,
  ⟨3355754,3657428⟩,
  ⟨3355717,3657395⟩,
  ⟨3355679,3657361⟩,
  ⟨3355642,3657328⟩,
  ⟨3355604,3657295⟩,
  ⟨3355567,3657262⟩,
  ⟨3355529,3657229⟩
]

theorem screenA322300Block15488_15520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15488 screenA322300Boundary15520 screenA322300Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15488 screenA322300Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15520_15552 : List CellEndpoint := [
  ⟨3355492,3657196⟩,
  ⟨3355454,3657163⟩,
  ⟨3355417,3657130⟩,
  ⟨3355379,3657097⟩,
  ⟨3355342,3657064⟩,
  ⟨3355304,3657031⟩,
  ⟨3355267,3656998⟩,
  ⟨3355229,3656965⟩,
  ⟨3355192,3656932⟩,
  ⟨3355154,3656899⟩,
  ⟨3355117,3656866⟩,
  ⟨3355079,3656833⟩,
  ⟨3355042,3656800⟩,
  ⟨3355004,3656767⟩,
  ⟨3354967,3656734⟩,
  ⟨3354929,3656701⟩,
  ⟨3354892,3656668⟩,
  ⟨3354854,3656635⟩,
  ⟨3354817,3656602⟩,
  ⟨3354779,3656569⟩,
  ⟨3354742,3656536⟩,
  ⟨3354704,3656503⟩,
  ⟨3354667,3656470⟩,
  ⟨3354630,3656437⟩,
  ⟨3354592,3656404⟩,
  ⟨3354555,3656371⟩,
  ⟨3354517,3656338⟩,
  ⟨3354480,3656305⟩,
  ⟨3354442,3656272⟩,
  ⟨3354405,3656239⟩,
  ⟨3354367,3656206⟩,
  ⟨3354330,3656173⟩
]

theorem screenA322300Block15520_15552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15520 screenA322300Boundary15552 screenA322300Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15520 screenA322300Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15552_15584 : List CellEndpoint := [
  ⟨3354292,3656140⟩,
  ⟨3354255,3656107⟩,
  ⟨3354218,3656074⟩,
  ⟨3354180,3656041⟩,
  ⟨3354143,3656008⟩,
  ⟨3354105,3655975⟩,
  ⟨3354068,3655942⟩,
  ⟨3354030,3655909⟩,
  ⟨3353993,3655876⟩,
  ⟨3353955,3655843⟩,
  ⟨3353918,3655810⟩,
  ⟨3353881,3655777⟩,
  ⟨3353843,3655744⟩,
  ⟨3353806,3655711⟩,
  ⟨3353768,3655678⟩,
  ⟨3353731,3655645⟩,
  ⟨3353694,3655612⟩,
  ⟨3353656,3655579⟩,
  ⟨3353619,3655546⟩,
  ⟨3353581,3655513⟩,
  ⟨3353544,3655480⟩,
  ⟨3353506,3655448⟩,
  ⟨3353469,3655415⟩,
  ⟨3353432,3655382⟩,
  ⟨3353394,3655349⟩,
  ⟨3353357,3655316⟩,
  ⟨3353319,3655283⟩,
  ⟨3353282,3655250⟩,
  ⟨3353245,3655217⟩,
  ⟨3353207,3655184⟩,
  ⟨3353170,3655151⟩,
  ⟨3353133,3655118⟩
]

theorem screenA322300Block15552_15584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15552 screenA322300Boundary15584 screenA322300Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15552 screenA322300Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15584_15616 : List CellEndpoint := [
  ⟨3353095,3655085⟩,
  ⟨3353058,3655052⟩,
  ⟨3353020,3655019⟩,
  ⟨3352983,3654986⟩,
  ⟨3352946,3654954⟩,
  ⟨3352908,3654921⟩,
  ⟨3352871,3654888⟩,
  ⟨3352833,3654855⟩,
  ⟨3352796,3654822⟩,
  ⟨3352759,3654789⟩,
  ⟨3352721,3654756⟩,
  ⟨3352684,3654723⟩,
  ⟨3352647,3654690⟩,
  ⟨3352609,3654657⟩,
  ⟨3352572,3654625⟩,
  ⟨3352535,3654592⟩,
  ⟨3352497,3654559⟩,
  ⟨3352460,3654526⟩,
  ⟨3352422,3654493⟩,
  ⟨3352385,3654460⟩,
  ⟨3352348,3654427⟩,
  ⟨3352310,3654394⟩,
  ⟨3352273,3654361⟩,
  ⟨3352236,3654328⟩,
  ⟨3352198,3654296⟩,
  ⟨3352161,3654263⟩,
  ⟨3352124,3654230⟩,
  ⟨3352086,3654197⟩,
  ⟨3352049,3654164⟩,
  ⟨3352012,3654131⟩,
  ⟨3351974,3654098⟩,
  ⟨3351937,3654065⟩
]

theorem screenA322300Block15584_15616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15584 screenA322300Boundary15616 screenA322300Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15584 screenA322300Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15616_15648 : List CellEndpoint := [
  ⟨3351900,3654033⟩,
  ⟨3351862,3654000⟩,
  ⟨3351825,3653967⟩,
  ⟨3351788,3653934⟩,
  ⟨3351750,3653901⟩,
  ⟨3351713,3653868⟩,
  ⟨3351676,3653835⟩,
  ⟨3351638,3653803⟩,
  ⟨3351601,3653770⟩,
  ⟨3351564,3653737⟩,
  ⟨3351527,3653704⟩,
  ⟨3351489,3653671⟩,
  ⟨3351452,3653638⟩,
  ⟨3351415,3653606⟩,
  ⟨3351377,3653573⟩,
  ⟨3351340,3653540⟩,
  ⟨3351303,3653507⟩,
  ⟨3351265,3653474⟩,
  ⟨3351228,3653441⟩,
  ⟨3351191,3653409⟩,
  ⟨3351153,3653376⟩,
  ⟨3351116,3653343⟩,
  ⟨3351079,3653310⟩,
  ⟨3351042,3653277⟩,
  ⟨3351004,3653244⟩,
  ⟨3350967,3653212⟩,
  ⟨3350930,3653179⟩,
  ⟨3350892,3653146⟩,
  ⟨3350855,3653113⟩,
  ⟨3350818,3653080⟩,
  ⟨3350781,3653047⟩,
  ⟨3350743,3653015⟩
]

theorem screenA322300Block15616_15648 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15616 screenA322300Boundary15648 screenA322300Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15616 screenA322300Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15648_15680 : List CellEndpoint := [
  ⟨3350706,3652982⟩,
  ⟨3350669,3652949⟩,
  ⟨3350632,3652916⟩,
  ⟨3350594,3652883⟩,
  ⟨3350557,3652851⟩,
  ⟨3350520,3652818⟩,
  ⟨3350483,3652785⟩,
  ⟨3350445,3652752⟩,
  ⟨3350408,3652719⟩,
  ⟨3350371,3652687⟩,
  ⟨3350333,3652654⟩,
  ⟨3350296,3652621⟩,
  ⟨3350259,3652588⟩,
  ⟨3350222,3652556⟩,
  ⟨3350184,3652523⟩,
  ⟨3350147,3652490⟩,
  ⟨3350110,3652457⟩,
  ⟨3350073,3652424⟩,
  ⟨3350035,3652392⟩,
  ⟨3349998,3652359⟩,
  ⟨3349961,3652326⟩,
  ⟨3349924,3652293⟩,
  ⟨3349887,3652261⟩,
  ⟨3349849,3652228⟩,
  ⟨3349812,3652195⟩,
  ⟨3349775,3652162⟩,
  ⟨3349738,3652130⟩,
  ⟨3349700,3652097⟩,
  ⟨3349663,3652064⟩,
  ⟨3349626,3652031⟩,
  ⟨3349589,3651999⟩,
  ⟨3349551,3651966⟩
]

theorem screenA322300Block15648_15680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15648 screenA322300Boundary15680 screenA322300Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15648 screenA322300Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15680_15712 : List CellEndpoint := [
  ⟨3349514,3651933⟩,
  ⟨3349477,3651900⟩,
  ⟨3349440,3651868⟩,
  ⟨3349403,3651835⟩,
  ⟨3349365,3651802⟩,
  ⟨3349328,3651769⟩,
  ⟨3349291,3651737⟩,
  ⟨3349254,3651704⟩,
  ⟨3349217,3651671⟩,
  ⟨3349179,3651638⟩,
  ⟨3349142,3651606⟩,
  ⟨3349105,3651573⟩,
  ⟨3349068,3651540⟩,
  ⟨3349031,3651507⟩,
  ⟨3348993,3651475⟩,
  ⟨3348956,3651442⟩,
  ⟨3348919,3651409⟩,
  ⟨3348882,3651377⟩,
  ⟨3348845,3651344⟩,
  ⟨3348807,3651311⟩,
  ⟨3348770,3651278⟩,
  ⟨3348733,3651246⟩,
  ⟨3348696,3651213⟩,
  ⟨3348659,3651180⟩,
  ⟨3348622,3651148⟩,
  ⟨3348584,3651115⟩,
  ⟨3348547,3651082⟩,
  ⟨3348510,3651049⟩,
  ⟨3348473,3651017⟩,
  ⟨3348436,3650984⟩,
  ⟨3348399,3650951⟩,
  ⟨3348361,3650919⟩
]

theorem screenA322300Block15680_15712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15680 screenA322300Boundary15712 screenA322300Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15680 screenA322300Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15712_15744 : List CellEndpoint := [
  ⟨3348324,3650886⟩,
  ⟨3348287,3650853⟩,
  ⟨3348250,3650821⟩,
  ⟨3348213,3650788⟩,
  ⟨3348176,3650755⟩,
  ⟨3348138,3650723⟩,
  ⟨3348101,3650690⟩,
  ⟨3348064,3650657⟩,
  ⟨3348027,3650625⟩,
  ⟨3347990,3650592⟩,
  ⟨3347953,3650559⟩,
  ⟨3347916,3650527⟩,
  ⟨3347878,3650494⟩,
  ⟨3347841,3650461⟩,
  ⟨3347804,3650429⟩,
  ⟨3347767,3650396⟩,
  ⟨3347730,3650363⟩,
  ⟨3347693,3650331⟩,
  ⟨3347656,3650298⟩,
  ⟨3347619,3650265⟩,
  ⟨3347581,3650233⟩,
  ⟨3347544,3650200⟩,
  ⟨3347507,3650167⟩,
  ⟨3347470,3650135⟩,
  ⟨3347433,3650102⟩,
  ⟨3347396,3650069⟩,
  ⟨3347359,3650037⟩,
  ⟨3347322,3650004⟩,
  ⟨3347285,3649971⟩,
  ⟨3347247,3649939⟩,
  ⟨3347210,3649906⟩,
  ⟨3347173,3649874⟩
]

theorem screenA322300Block15712_15744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15712 screenA322300Boundary15744 screenA322300Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15712 screenA322300Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15744_15776 : List CellEndpoint := [
  ⟨3347136,3649841⟩,
  ⟨3347099,3649808⟩,
  ⟨3347062,3649776⟩,
  ⟨3347025,3649743⟩,
  ⟨3346988,3649710⟩,
  ⟨3346951,3649678⟩,
  ⟨3346914,3649645⟩,
  ⟨3346877,3649613⟩,
  ⟨3346839,3649580⟩,
  ⟨3346802,3649547⟩,
  ⟨3346765,3649515⟩,
  ⟨3346728,3649482⟩,
  ⟨3346691,3649449⟩,
  ⟨3346654,3649417⟩,
  ⟨3346617,3649384⟩,
  ⟨3346580,3649352⟩,
  ⟨3346543,3649319⟩,
  ⟨3346506,3649286⟩,
  ⟨3346469,3649254⟩,
  ⟨3346432,3649221⟩,
  ⟨3346395,3649189⟩,
  ⟨3346357,3649156⟩,
  ⟨3346320,3649123⟩,
  ⟨3346283,3649091⟩,
  ⟨3346246,3649058⟩,
  ⟨3346209,3649026⟩,
  ⟨3346172,3648993⟩,
  ⟨3346135,3648960⟩,
  ⟨3346098,3648928⟩,
  ⟨3346061,3648895⟩,
  ⟨3346024,3648863⟩,
  ⟨3345987,3648830⟩
]

theorem screenA322300Block15744_15776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15744 screenA322300Boundary15776 screenA322300Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15744 screenA322300Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15776_15808 : List CellEndpoint := [
  ⟨3345950,3648798⟩,
  ⟨3345913,3648765⟩,
  ⟨3345876,3648732⟩,
  ⟨3345839,3648700⟩,
  ⟨3345802,3648667⟩,
  ⟨3345765,3648635⟩,
  ⟨3345728,3648602⟩,
  ⟨3345691,3648570⟩,
  ⟨3345654,3648537⟩,
  ⟨3345617,3648505⟩,
  ⟨3345580,3648472⟩,
  ⟨3345543,3648439⟩,
  ⟨3345506,3648407⟩,
  ⟨3345469,3648374⟩,
  ⟨3345432,3648342⟩,
  ⟨3345395,3648309⟩,
  ⟨3345357,3648277⟩,
  ⟨3345320,3648244⟩,
  ⟨3345283,3648212⟩,
  ⟨3345246,3648179⟩,
  ⟨3345209,3648146⟩,
  ⟨3345172,3648114⟩,
  ⟨3345135,3648081⟩,
  ⟨3345098,3648049⟩,
  ⟨3345061,3648016⟩,
  ⟨3345024,3647984⟩,
  ⟨3344987,3647951⟩,
  ⟨3344950,3647919⟩,
  ⟨3344913,3647886⟩,
  ⟨3344876,3647854⟩,
  ⟨3344839,3647821⟩,
  ⟨3344802,3647789⟩
]

theorem screenA322300Block15776_15808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15776 screenA322300Boundary15808 screenA322300Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15776 screenA322300Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15808_15840 : List CellEndpoint := [
  ⟨3344765,3647756⟩,
  ⟨3344728,3647724⟩,
  ⟨3344691,3647691⟩,
  ⟨3344654,3647659⟩,
  ⟨3344617,3647626⟩,
  ⟨3344581,3647594⟩,
  ⟨3344544,3647561⟩,
  ⟨3344507,3647529⟩,
  ⟨3344470,3647496⟩,
  ⟨3344433,3647464⟩,
  ⟨3344396,3647431⟩,
  ⟨3344359,3647399⟩,
  ⟨3344322,3647366⟩,
  ⟨3344285,3647334⟩,
  ⟨3344248,3647301⟩,
  ⟨3344211,3647269⟩,
  ⟨3344174,3647236⟩,
  ⟨3344137,3647204⟩,
  ⟨3344100,3647171⟩,
  ⟨3344063,3647139⟩,
  ⟨3344026,3647106⟩,
  ⟨3343989,3647074⟩,
  ⟨3343952,3647041⟩,
  ⟨3343915,3647009⟩,
  ⟨3343878,3646976⟩,
  ⟨3343841,3646944⟩,
  ⟨3343804,3646911⟩,
  ⟨3343767,3646879⟩,
  ⟨3343730,3646846⟩,
  ⟨3343693,3646814⟩,
  ⟨3343656,3646782⟩,
  ⟨3343620,3646749⟩
]

theorem screenA322300Block15808_15840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15808 screenA322300Boundary15840 screenA322300Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15808 screenA322300Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15840_15872 : List CellEndpoint := [
  ⟨3343583,3646717⟩,
  ⟨3343546,3646684⟩,
  ⟨3343509,3646652⟩,
  ⟨3343472,3646619⟩,
  ⟨3343435,3646587⟩,
  ⟨3343398,3646554⟩,
  ⟨3343361,3646522⟩,
  ⟨3343324,3646489⟩,
  ⟨3343287,3646457⟩,
  ⟨3343250,3646425⟩,
  ⟨3343213,3646392⟩,
  ⟨3343176,3646360⟩,
  ⟨3343140,3646327⟩,
  ⟨3343103,3646295⟩,
  ⟨3343066,3646262⟩,
  ⟨3343029,3646230⟩,
  ⟨3342992,3646197⟩,
  ⟨3342955,3646165⟩,
  ⟨3342918,3646133⟩,
  ⟨3342881,3646100⟩,
  ⟨3342844,3646068⟩,
  ⟨3342807,3646035⟩,
  ⟨3342771,3646003⟩,
  ⟨3342734,3645971⟩,
  ⟨3342697,3645938⟩,
  ⟨3342660,3645906⟩,
  ⟨3342623,3645873⟩,
  ⟨3342586,3645841⟩,
  ⟨3342549,3645808⟩,
  ⟨3342512,3645776⟩,
  ⟨3342475,3645744⟩,
  ⟨3342439,3645711⟩
]

theorem screenA322300Block15840_15872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15840 screenA322300Boundary15872 screenA322300Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 15840 screenA322300Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows15360_15424 : List CellEndpoint := screenA322300Rows15360_15392++screenA322300Rows15392_15424
theorem screenA322300Block15360_15424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary15424 screenA322300Rows15360_15424 :=
  screenA322300Block15360_15392.append screenA322300Block15392_15424

def screenA322300Rows15424_15488 : List CellEndpoint := screenA322300Rows15424_15456++screenA322300Rows15456_15488
theorem screenA322300Block15424_15488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15424 screenA322300Boundary15488 screenA322300Rows15424_15488 :=
  screenA322300Block15424_15456.append screenA322300Block15456_15488

def screenA322300Rows15360_15488 : List CellEndpoint := screenA322300Rows15360_15424++screenA322300Rows15424_15488
theorem screenA322300Block15360_15488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary15488 screenA322300Rows15360_15488 :=
  screenA322300Block15360_15424.append screenA322300Block15424_15488

def screenA322300Rows15488_15552 : List CellEndpoint := screenA322300Rows15488_15520++screenA322300Rows15520_15552
theorem screenA322300Block15488_15552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15488 screenA322300Boundary15552 screenA322300Rows15488_15552 :=
  screenA322300Block15488_15520.append screenA322300Block15520_15552

def screenA322300Rows15552_15616 : List CellEndpoint := screenA322300Rows15552_15584++screenA322300Rows15584_15616
theorem screenA322300Block15552_15616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15552 screenA322300Boundary15616 screenA322300Rows15552_15616 :=
  screenA322300Block15552_15584.append screenA322300Block15584_15616

def screenA322300Rows15488_15616 : List CellEndpoint := screenA322300Rows15488_15552++screenA322300Rows15552_15616
theorem screenA322300Block15488_15616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15488 screenA322300Boundary15616 screenA322300Rows15488_15616 :=
  screenA322300Block15488_15552.append screenA322300Block15552_15616

def screenA322300Rows15360_15616 : List CellEndpoint := screenA322300Rows15360_15488++screenA322300Rows15488_15616
theorem screenA322300Block15360_15616 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary15616 screenA322300Rows15360_15616 :=
  screenA322300Block15360_15488.append screenA322300Block15488_15616

def screenA322300Rows15616_15680 : List CellEndpoint := screenA322300Rows15616_15648++screenA322300Rows15648_15680
theorem screenA322300Block15616_15680 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15616 screenA322300Boundary15680 screenA322300Rows15616_15680 :=
  screenA322300Block15616_15648.append screenA322300Block15648_15680

def screenA322300Rows15680_15744 : List CellEndpoint := screenA322300Rows15680_15712++screenA322300Rows15712_15744
theorem screenA322300Block15680_15744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15680 screenA322300Boundary15744 screenA322300Rows15680_15744 :=
  screenA322300Block15680_15712.append screenA322300Block15712_15744

def screenA322300Rows15616_15744 : List CellEndpoint := screenA322300Rows15616_15680++screenA322300Rows15680_15744
theorem screenA322300Block15616_15744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15616 screenA322300Boundary15744 screenA322300Rows15616_15744 :=
  screenA322300Block15616_15680.append screenA322300Block15680_15744

def screenA322300Rows15744_15808 : List CellEndpoint := screenA322300Rows15744_15776++screenA322300Rows15776_15808
theorem screenA322300Block15744_15808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15744 screenA322300Boundary15808 screenA322300Rows15744_15808 :=
  screenA322300Block15744_15776.append screenA322300Block15776_15808

def screenA322300Rows15808_15872 : List CellEndpoint := screenA322300Rows15808_15840++screenA322300Rows15840_15872
theorem screenA322300Block15808_15872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15808 screenA322300Boundary15872 screenA322300Rows15808_15872 :=
  screenA322300Block15808_15840.append screenA322300Block15840_15872

def screenA322300Rows15744_15872 : List CellEndpoint := screenA322300Rows15744_15808++screenA322300Rows15808_15872
theorem screenA322300Block15744_15872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15744 screenA322300Boundary15872 screenA322300Rows15744_15872 :=
  screenA322300Block15744_15808.append screenA322300Block15808_15872

def screenA322300Rows15616_15872 : List CellEndpoint := screenA322300Rows15616_15744++screenA322300Rows15744_15872
theorem screenA322300Block15616_15872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15616 screenA322300Boundary15872 screenA322300Rows15616_15872 :=
  screenA322300Block15616_15744.append screenA322300Block15744_15872

def screenA322300Rows15360_15872 : List CellEndpoint := screenA322300Rows15360_15616++screenA322300Rows15616_15872
theorem screenA322300Block15360_15872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary15360 screenA322300Boundary15872 screenA322300Rows15360_15872 :=
  screenA322300Block15360_15616.append screenA322300Block15616_15872

end V8.RealModel.ScreenGrid
