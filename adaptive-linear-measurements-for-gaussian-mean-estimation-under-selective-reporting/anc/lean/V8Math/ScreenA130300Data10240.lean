import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows10240_10272 : List CellEndpoint := [
  ⟨3327004,3625112⟩,
  ⟨3326948,3625061⟩,
  ⟨3326893,3625011⟩,
  ⟨3326837,3624960⟩,
  ⟨3326781,3624910⟩,
  ⟨3326725,3624859⟩,
  ⟨3326669,3624809⟩,
  ⟨3326614,3624758⟩,
  ⟨3326558,3624708⟩,
  ⟨3326502,3624658⟩,
  ⟨3326446,3624607⟩,
  ⟨3326391,3624557⟩,
  ⟨3326335,3624506⟩,
  ⟨3326279,3624456⟩,
  ⟨3326223,3624405⟩,
  ⟨3326168,3624355⟩,
  ⟨3326112,3624305⟩,
  ⟨3326056,3624254⟩,
  ⟨3326000,3624204⟩,
  ⟨3325945,3624153⟩,
  ⟨3325889,3624103⟩,
  ⟨3325833,3624053⟩,
  ⟨3325777,3624002⟩,
  ⟨3325722,3623952⟩,
  ⟨3325666,3623901⟩,
  ⟨3325610,3623851⟩,
  ⟨3325555,3623801⟩,
  ⟨3325499,3623750⟩,
  ⟨3325443,3623700⟩,
  ⟨3325388,3623650⟩,
  ⟨3325332,3623599⟩,
  ⟨3325276,3623549⟩
]

theorem screenA130300Block10240_10272 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary10272 screenA130300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10240 screenA130300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10272_10304 : List CellEndpoint := [
  ⟨3325221,3623499⟩,
  ⟨3325165,3623448⟩,
  ⟨3325109,3623398⟩,
  ⟨3325053,3623348⟩,
  ⟨3324998,3623297⟩,
  ⟨3324942,3623247⟩,
  ⟨3324887,3623197⟩,
  ⟨3324831,3623146⟩,
  ⟨3324775,3623096⟩,
  ⟨3324720,3623046⟩,
  ⟨3324664,3622995⟩,
  ⟨3324608,3622945⟩,
  ⟨3324553,3622895⟩,
  ⟨3324497,3622845⟩,
  ⟨3324441,3622794⟩,
  ⟨3324386,3622744⟩,
  ⟨3324330,3622694⟩,
  ⟨3324275,3622644⟩,
  ⟨3324219,3622593⟩,
  ⟨3324163,3622543⟩,
  ⟨3324108,3622493⟩,
  ⟨3324052,3622443⟩,
  ⟨3323997,3622392⟩,
  ⟨3323941,3622342⟩,
  ⟨3323885,3622292⟩,
  ⟨3323830,3622242⟩,
  ⟨3323774,3622191⟩,
  ⟨3323719,3622141⟩,
  ⟨3323663,3622091⟩,
  ⟨3323608,3622041⟩,
  ⟨3323552,3621990⟩,
  ⟨3323497,3621940⟩
]

theorem screenA130300Block10272_10304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10272 screenA130300Boundary10304 screenA130300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10272 screenA130300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10304_10336 : List CellEndpoint := [
  ⟨3323441,3621890⟩,
  ⟨3323386,3621840⟩,
  ⟨3323330,3621790⟩,
  ⟨3323274,3621739⟩,
  ⟨3323219,3621689⟩,
  ⟨3323163,3621639⟩,
  ⟨3323108,3621589⟩,
  ⟨3323052,3621539⟩,
  ⟨3322997,3621489⟩,
  ⟨3322941,3621438⟩,
  ⟨3322886,3621388⟩,
  ⟨3322830,3621338⟩,
  ⟨3322775,3621288⟩,
  ⟨3322719,3621238⟩,
  ⟨3322664,3621188⟩,
  ⟨3322609,3621138⟩,
  ⟨3322553,3621087⟩,
  ⟨3322498,3621037⟩,
  ⟨3322442,3620987⟩,
  ⟨3322387,3620937⟩,
  ⟨3322331,3620887⟩,
  ⟨3322276,3620837⟩,
  ⟨3322220,3620787⟩,
  ⟨3322165,3620737⟩,
  ⟨3322109,3620686⟩,
  ⟨3322054,3620636⟩,
  ⟨3321999,3620586⟩,
  ⟨3321943,3620536⟩,
  ⟨3321888,3620486⟩,
  ⟨3321832,3620436⟩,
  ⟨3321777,3620386⟩,
  ⟨3321722,3620336⟩
]

theorem screenA130300Block10304_10336 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10304 screenA130300Boundary10336 screenA130300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10304 screenA130300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10336_10368 : List CellEndpoint := [
  ⟨3321666,3620286⟩,
  ⟨3321611,3620236⟩,
  ⟨3321555,3620186⟩,
  ⟨3321500,3620136⟩,
  ⟨3321445,3620086⟩,
  ⟨3321389,3620036⟩,
  ⟨3321334,3619986⟩,
  ⟨3321278,3619935⟩,
  ⟨3321223,3619885⟩,
  ⟨3321168,3619835⟩,
  ⟨3321112,3619785⟩,
  ⟨3321057,3619735⟩,
  ⟨3321002,3619685⟩,
  ⟨3320946,3619635⟩,
  ⟨3320891,3619585⟩,
  ⟨3320836,3619535⟩,
  ⟨3320780,3619485⟩,
  ⟨3320725,3619435⟩,
  ⟨3320670,3619385⟩,
  ⟨3320614,3619335⟩,
  ⟨3320559,3619285⟩,
  ⟨3320504,3619235⟩,
  ⟨3320448,3619185⟩,
  ⟨3320393,3619135⟩,
  ⟨3320338,3619085⟩,
  ⟨3320282,3619036⟩,
  ⟨3320227,3618986⟩,
  ⟨3320172,3618936⟩,
  ⟨3320116,3618886⟩,
  ⟨3320061,3618836⟩,
  ⟨3320006,3618786⟩,
  ⟨3319950,3618736⟩
]

theorem screenA130300Block10336_10368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10336 screenA130300Boundary10368 screenA130300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10336 screenA130300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10368_10400 : List CellEndpoint := [
  ⟨3319895,3618686⟩,
  ⟨3319840,3618636⟩,
  ⟨3319785,3618586⟩,
  ⟨3319729,3618536⟩,
  ⟨3319674,3618486⟩,
  ⟨3319619,3618436⟩,
  ⟨3319564,3618386⟩,
  ⟨3319508,3618337⟩,
  ⟨3319453,3618287⟩,
  ⟨3319398,3618237⟩,
  ⟨3319343,3618187⟩,
  ⟨3319287,3618137⟩,
  ⟨3319232,3618087⟩,
  ⟨3319177,3618037⟩,
  ⟨3319122,3617987⟩,
  ⟨3319067,3617937⟩,
  ⟨3319011,3617888⟩,
  ⟨3318956,3617838⟩,
  ⟨3318901,3617788⟩,
  ⟨3318846,3617738⟩,
  ⟨3318791,3617688⟩,
  ⟨3318735,3617638⟩,
  ⟨3318680,3617588⟩,
  ⟨3318625,3617539⟩,
  ⟨3318570,3617489⟩,
  ⟨3318515,3617439⟩,
  ⟨3318459,3617389⟩,
  ⟨3318404,3617339⟩,
  ⟨3318349,3617290⟩,
  ⟨3318294,3617240⟩,
  ⟨3318239,3617190⟩,
  ⟨3318184,3617140⟩
]

theorem screenA130300Block10368_10400 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10368 screenA130300Boundary10400 screenA130300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10368 screenA130300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10400_10432 : List CellEndpoint := [
  ⟨3318129,3617090⟩,
  ⟨3318073,3617041⟩,
  ⟨3318018,3616991⟩,
  ⟨3317963,3616941⟩,
  ⟨3317908,3616891⟩,
  ⟨3317853,3616841⟩,
  ⟨3317798,3616792⟩,
  ⟨3317743,3616742⟩,
  ⟨3317688,3616692⟩,
  ⟨3317632,3616642⟩,
  ⟨3317577,3616593⟩,
  ⟨3317522,3616543⟩,
  ⟨3317467,3616493⟩,
  ⟨3317412,3616443⟩,
  ⟨3317357,3616394⟩,
  ⟨3317302,3616344⟩,
  ⟨3317247,3616294⟩,
  ⟨3317192,3616244⟩,
  ⟨3317137,3616195⟩,
  ⟨3317082,3616145⟩,
  ⟨3317027,3616095⟩,
  ⟨3316972,3616046⟩,
  ⟨3316916,3615996⟩,
  ⟨3316861,3615946⟩,
  ⟨3316806,3615896⟩,
  ⟨3316751,3615847⟩,
  ⟨3316696,3615797⟩,
  ⟨3316641,3615747⟩,
  ⟨3316586,3615698⟩,
  ⟨3316531,3615648⟩,
  ⟨3316476,3615598⟩,
  ⟨3316421,3615549⟩
]

theorem screenA130300Block10400_10432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10400 screenA130300Boundary10432 screenA130300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10400 screenA130300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10432_10464 : List CellEndpoint := [
  ⟨3316366,3615499⟩,
  ⟨3316311,3615449⟩,
  ⟨3316256,3615400⟩,
  ⟨3316201,3615350⟩,
  ⟨3316146,3615300⟩,
  ⟨3316091,3615251⟩,
  ⟨3316036,3615201⟩,
  ⟨3315981,3615151⟩,
  ⟨3315926,3615102⟩,
  ⟨3315871,3615052⟩,
  ⟨3315816,3615003⟩,
  ⟨3315761,3614953⟩,
  ⟨3315706,3614903⟩,
  ⟨3315651,3614854⟩,
  ⟨3315597,3614804⟩,
  ⟨3315542,3614755⟩,
  ⟨3315487,3614705⟩,
  ⟨3315432,3614655⟩,
  ⟨3315377,3614606⟩,
  ⟨3315322,3614556⟩,
  ⟨3315267,3614507⟩,
  ⟨3315212,3614457⟩,
  ⟨3315157,3614407⟩,
  ⟨3315102,3614358⟩,
  ⟨3315047,3614308⟩,
  ⟨3314992,3614259⟩,
  ⟨3314937,3614209⟩,
  ⟨3314882,3614160⟩,
  ⟨3314827,3614110⟩,
  ⟨3314773,3614061⟩,
  ⟨3314718,3614011⟩,
  ⟨3314663,3613961⟩
]

theorem screenA130300Block10432_10464 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10432 screenA130300Boundary10464 screenA130300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10432 screenA130300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10464_10496 : List CellEndpoint := [
  ⟨3314608,3613912⟩,
  ⟨3314553,3613862⟩,
  ⟨3314498,3613813⟩,
  ⟨3314443,3613763⟩,
  ⟨3314388,3613714⟩,
  ⟨3314334,3613664⟩,
  ⟨3314279,3613615⟩,
  ⟨3314224,3613565⟩,
  ⟨3314169,3613516⟩,
  ⟨3314114,3613466⟩,
  ⟨3314059,3613417⟩,
  ⟨3314004,3613367⟩,
  ⟨3313950,3613318⟩,
  ⟨3313895,3613268⟩,
  ⟨3313840,3613219⟩,
  ⟨3313785,3613169⟩,
  ⟨3313730,3613120⟩,
  ⟨3313675,3613071⟩,
  ⟨3313621,3613021⟩,
  ⟨3313566,3612972⟩,
  ⟨3313511,3612922⟩,
  ⟨3313456,3612873⟩,
  ⟨3313401,3612823⟩,
  ⟨3313347,3612774⟩,
  ⟨3313292,3612724⟩,
  ⟨3313237,3612675⟩,
  ⟨3313182,3612626⟩,
  ⟨3313128,3612576⟩,
  ⟨3313073,3612527⟩,
  ⟨3313018,3612477⟩,
  ⟨3312963,3612428⟩,
  ⟨3312908,3612379⟩
]

theorem screenA130300Block10464_10496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10464 screenA130300Boundary10496 screenA130300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10464 screenA130300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10496_10528 : List CellEndpoint := [
  ⟨3312854,3612329⟩,
  ⟨3312799,3612280⟩,
  ⟨3312744,3612230⟩,
  ⟨3312689,3612181⟩,
  ⟨3312635,3612132⟩,
  ⟨3312580,3612082⟩,
  ⟨3312525,3612033⟩,
  ⟨3312471,3611983⟩,
  ⟨3312416,3611934⟩,
  ⟨3312361,3611885⟩,
  ⟨3312306,3611835⟩,
  ⟨3312252,3611786⟩,
  ⟨3312197,3611737⟩,
  ⟨3312142,3611687⟩,
  ⟨3312088,3611638⟩,
  ⟨3312033,3611589⟩,
  ⟨3311978,3611539⟩,
  ⟨3311924,3611490⟩,
  ⟨3311869,3611441⟩,
  ⟨3311814,3611391⟩,
  ⟨3311760,3611342⟩,
  ⟨3311705,3611293⟩,
  ⟨3311650,3611243⟩,
  ⟨3311596,3611194⟩,
  ⟨3311541,3611145⟩,
  ⟨3311486,3611095⟩,
  ⟨3311432,3611046⟩,
  ⟨3311377,3610997⟩,
  ⟨3311322,3610948⟩,
  ⟨3311268,3610898⟩,
  ⟨3311213,3610849⟩,
  ⟨3311159,3610800⟩
]

theorem screenA130300Block10496_10528 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10496 screenA130300Boundary10528 screenA130300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10496 screenA130300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10528_10560 : List CellEndpoint := [
  ⟨3311104,3610751⟩,
  ⟨3311049,3610701⟩,
  ⟨3310995,3610652⟩,
  ⟨3310940,3610603⟩,
  ⟨3310885,3610553⟩,
  ⟨3310831,3610504⟩,
  ⟨3310776,3610455⟩,
  ⟨3310722,3610406⟩,
  ⟨3310667,3610357⟩,
  ⟨3310613,3610307⟩,
  ⟨3310558,3610258⟩,
  ⟨3310503,3610209⟩,
  ⟨3310449,3610160⟩,
  ⟨3310394,3610110⟩,
  ⟨3310340,3610061⟩,
  ⟨3310285,3610012⟩,
  ⟨3310230,3609963⟩,
  ⟨3310176,3609914⟩,
  ⟨3310121,3609864⟩,
  ⟨3310067,3609815⟩,
  ⟨3310012,3609766⟩,
  ⟨3309958,3609717⟩,
  ⟨3309903,3609668⟩,
  ⟨3309849,3609618⟩,
  ⟨3309794,3609569⟩,
  ⟨3309740,3609520⟩,
  ⟨3309685,3609471⟩,
  ⟨3309631,3609422⟩,
  ⟨3309576,3609373⟩,
  ⟨3309522,3609324⟩,
  ⟨3309467,3609274⟩,
  ⟨3309413,3609225⟩
]

theorem screenA130300Block10528_10560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10528 screenA130300Boundary10560 screenA130300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10528 screenA130300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10560_10592 : List CellEndpoint := [
  ⟨3309358,3609176⟩,
  ⟨3309304,3609127⟩,
  ⟨3309249,3609078⟩,
  ⟨3309195,3609029⟩,
  ⟨3309140,3608980⟩,
  ⟨3309086,3608930⟩,
  ⟨3309031,3608881⟩,
  ⟨3308977,3608832⟩,
  ⟨3308922,3608783⟩,
  ⟨3308868,3608734⟩,
  ⟨3308813,3608685⟩,
  ⟨3308759,3608636⟩,
  ⟨3308704,3608587⟩,
  ⟨3308650,3608538⟩,
  ⟨3308595,3608489⟩,
  ⟨3308541,3608440⟩,
  ⟨3308486,3608390⟩,
  ⟨3308432,3608341⟩,
  ⟨3308378,3608292⟩,
  ⟨3308323,3608243⟩,
  ⟨3308269,3608194⟩,
  ⟨3308214,3608145⟩,
  ⟨3308160,3608096⟩,
  ⟨3308106,3608047⟩,
  ⟨3308051,3607998⟩,
  ⟨3307997,3607949⟩,
  ⟨3307942,3607900⟩,
  ⟨3307888,3607851⟩,
  ⟨3307834,3607802⟩,
  ⟨3307779,3607753⟩,
  ⟨3307725,3607704⟩,
  ⟨3307670,3607655⟩
]

theorem screenA130300Block10560_10592 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10560 screenA130300Boundary10592 screenA130300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10560 screenA130300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10592_10624 : List CellEndpoint := [
  ⟨3307616,3607606⟩,
  ⟨3307562,3607557⟩,
  ⟨3307507,3607508⟩,
  ⟨3307453,3607459⟩,
  ⟨3307399,3607410⟩,
  ⟨3307344,3607361⟩,
  ⟨3307290,3607312⟩,
  ⟨3307236,3607263⟩,
  ⟨3307181,3607214⟩,
  ⟨3307127,3607165⟩,
  ⟨3307073,3607116⟩,
  ⟨3307018,3607067⟩,
  ⟨3306964,3607018⟩,
  ⟨3306910,3606969⟩,
  ⟨3306855,3606920⟩,
  ⟨3306801,3606871⟩,
  ⟨3306747,3606822⟩,
  ⟨3306692,3606773⟩,
  ⟨3306638,3606724⟩,
  ⟨3306584,3606675⟩,
  ⟨3306529,3606626⟩,
  ⟨3306475,3606578⟩,
  ⟨3306421,3606529⟩,
  ⟨3306367,3606480⟩,
  ⟨3306312,3606431⟩,
  ⟨3306258,3606382⟩,
  ⟨3306204,3606333⟩,
  ⟨3306150,3606284⟩,
  ⟨3306095,3606235⟩,
  ⟨3306041,3606186⟩,
  ⟨3305987,3606137⟩,
  ⟨3305933,3606089⟩
]

theorem screenA130300Block10592_10624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10592 screenA130300Boundary10624 screenA130300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10592 screenA130300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10624_10656 : List CellEndpoint := [
  ⟨3305878,3606040⟩,
  ⟨3305824,3605991⟩,
  ⟨3305770,3605942⟩,
  ⟨3305716,3605893⟩,
  ⟨3305661,3605844⟩,
  ⟨3305607,3605795⟩,
  ⟨3305553,3605746⟩,
  ⟨3305499,3605698⟩,
  ⟨3305444,3605649⟩,
  ⟨3305390,3605600⟩,
  ⟨3305336,3605551⟩,
  ⟨3305282,3605502⟩,
  ⟨3305228,3605453⟩,
  ⟨3305173,3605405⟩,
  ⟨3305119,3605356⟩,
  ⟨3305065,3605307⟩,
  ⟨3305011,3605258⟩,
  ⟨3304957,3605209⟩,
  ⟨3304903,3605161⟩,
  ⟨3304848,3605112⟩,
  ⟨3304794,3605063⟩,
  ⟨3304740,3605014⟩,
  ⟨3304686,3604965⟩,
  ⟨3304632,3604917⟩,
  ⟨3304578,3604868⟩,
  ⟨3304523,3604819⟩,
  ⟨3304469,3604770⟩,
  ⟨3304415,3604721⟩,
  ⟨3304361,3604673⟩,
  ⟨3304307,3604624⟩,
  ⟨3304253,3604575⟩,
  ⟨3304199,3604526⟩
]

theorem screenA130300Block10624_10656 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10624 screenA130300Boundary10656 screenA130300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10624 screenA130300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10656_10688 : List CellEndpoint := [
  ⟨3304145,3604478⟩,
  ⟨3304090,3604429⟩,
  ⟨3304036,3604380⟩,
  ⟨3303982,3604331⟩,
  ⟨3303928,3604283⟩,
  ⟨3303874,3604234⟩,
  ⟨3303820,3604185⟩,
  ⟨3303766,3604136⟩,
  ⟨3303712,3604088⟩,
  ⟨3303658,3604039⟩,
  ⟨3303604,3603990⟩,
  ⟨3303550,3603942⟩,
  ⟨3303496,3603893⟩,
  ⟨3303441,3603844⟩,
  ⟨3303387,3603796⟩,
  ⟨3303333,3603747⟩,
  ⟨3303279,3603698⟩,
  ⟨3303225,3603649⟩,
  ⟨3303171,3603601⟩,
  ⟨3303117,3603552⟩,
  ⟨3303063,3603503⟩,
  ⟨3303009,3603455⟩,
  ⟨3302955,3603406⟩,
  ⟨3302901,3603357⟩,
  ⟨3302847,3603309⟩,
  ⟨3302793,3603260⟩,
  ⟨3302739,3603212⟩,
  ⟨3302685,3603163⟩,
  ⟨3302631,3603114⟩,
  ⟨3302577,3603066⟩,
  ⟨3302523,3603017⟩,
  ⟨3302469,3602968⟩
]

theorem screenA130300Block10656_10688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10656 screenA130300Boundary10688 screenA130300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10656 screenA130300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10688_10720 : List CellEndpoint := [
  ⟨3302415,3602920⟩,
  ⟨3302361,3602871⟩,
  ⟨3302307,3602822⟩,
  ⟨3302253,3602774⟩,
  ⟨3302199,3602725⟩,
  ⟨3302145,3602677⟩,
  ⟨3302091,3602628⟩,
  ⟨3302037,3602579⟩,
  ⟨3301983,3602531⟩,
  ⟨3301929,3602482⟩,
  ⟨3301875,3602434⟩,
  ⟨3301821,3602385⟩,
  ⟨3301767,3602337⟩,
  ⟨3301713,3602288⟩,
  ⟨3301659,3602239⟩,
  ⟨3301605,3602191⟩,
  ⟨3301551,3602142⟩,
  ⟨3301497,3602094⟩,
  ⟨3301444,3602045⟩,
  ⟨3301390,3601997⟩,
  ⟨3301336,3601948⟩,
  ⟨3301282,3601900⟩,
  ⟨3301228,3601851⟩,
  ⟨3301174,3601802⟩,
  ⟨3301120,3601754⟩,
  ⟨3301066,3601705⟩,
  ⟨3301012,3601657⟩,
  ⟨3300958,3601608⟩,
  ⟨3300904,3601560⟩,
  ⟨3300851,3601511⟩,
  ⟨3300797,3601463⟩,
  ⟨3300743,3601414⟩
]

theorem screenA130300Block10688_10720 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10688 screenA130300Boundary10720 screenA130300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10688 screenA130300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10720_10752 : List CellEndpoint := [
  ⟨3300689,3601366⟩,
  ⟨3300635,3601317⟩,
  ⟨3300581,3601269⟩,
  ⟨3300527,3601220⟩,
  ⟨3300473,3601172⟩,
  ⟨3300420,3601123⟩,
  ⟨3300366,3601075⟩,
  ⟨3300312,3601026⟩,
  ⟨3300258,3600978⟩,
  ⟨3300204,3600930⟩,
  ⟨3300150,3600881⟩,
  ⟨3300097,3600833⟩,
  ⟨3300043,3600784⟩,
  ⟨3299989,3600736⟩,
  ⟨3299935,3600687⟩,
  ⟨3299881,3600639⟩,
  ⟨3299827,3600590⟩,
  ⟨3299774,3600542⟩,
  ⟨3299720,3600494⟩,
  ⟨3299666,3600445⟩,
  ⟨3299612,3600397⟩,
  ⟨3299558,3600348⟩,
  ⟨3299505,3600300⟩,
  ⟨3299451,3600251⟩,
  ⟨3299397,3600203⟩,
  ⟨3299343,3600155⟩,
  ⟨3299290,3600106⟩,
  ⟨3299236,3600058⟩,
  ⟨3299182,3600009⟩,
  ⟨3299128,3599961⟩,
  ⟨3299075,3599913⟩,
  ⟨3299021,3599864⟩
]

theorem screenA130300Block10720_10752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10720 screenA130300Boundary10752 screenA130300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 10720 screenA130300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows10240_10304 : List CellEndpoint := screenA130300Rows10240_10272++screenA130300Rows10272_10304
theorem screenA130300Block10240_10304 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary10304 screenA130300Rows10240_10304 :=
  screenA130300Block10240_10272.append screenA130300Block10272_10304

def screenA130300Rows10304_10368 : List CellEndpoint := screenA130300Rows10304_10336++screenA130300Rows10336_10368
theorem screenA130300Block10304_10368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10304 screenA130300Boundary10368 screenA130300Rows10304_10368 :=
  screenA130300Block10304_10336.append screenA130300Block10336_10368

def screenA130300Rows10240_10368 : List CellEndpoint := screenA130300Rows10240_10304++screenA130300Rows10304_10368
theorem screenA130300Block10240_10368 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary10368 screenA130300Rows10240_10368 :=
  screenA130300Block10240_10304.append screenA130300Block10304_10368

def screenA130300Rows10368_10432 : List CellEndpoint := screenA130300Rows10368_10400++screenA130300Rows10400_10432
theorem screenA130300Block10368_10432 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10368 screenA130300Boundary10432 screenA130300Rows10368_10432 :=
  screenA130300Block10368_10400.append screenA130300Block10400_10432

def screenA130300Rows10432_10496 : List CellEndpoint := screenA130300Rows10432_10464++screenA130300Rows10464_10496
theorem screenA130300Block10432_10496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10432 screenA130300Boundary10496 screenA130300Rows10432_10496 :=
  screenA130300Block10432_10464.append screenA130300Block10464_10496

def screenA130300Rows10368_10496 : List CellEndpoint := screenA130300Rows10368_10432++screenA130300Rows10432_10496
theorem screenA130300Block10368_10496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10368 screenA130300Boundary10496 screenA130300Rows10368_10496 :=
  screenA130300Block10368_10432.append screenA130300Block10432_10496

def screenA130300Rows10240_10496 : List CellEndpoint := screenA130300Rows10240_10368++screenA130300Rows10368_10496
theorem screenA130300Block10240_10496 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary10496 screenA130300Rows10240_10496 :=
  screenA130300Block10240_10368.append screenA130300Block10368_10496

def screenA130300Rows10496_10560 : List CellEndpoint := screenA130300Rows10496_10528++screenA130300Rows10528_10560
theorem screenA130300Block10496_10560 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10496 screenA130300Boundary10560 screenA130300Rows10496_10560 :=
  screenA130300Block10496_10528.append screenA130300Block10528_10560

def screenA130300Rows10560_10624 : List CellEndpoint := screenA130300Rows10560_10592++screenA130300Rows10592_10624
theorem screenA130300Block10560_10624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10560 screenA130300Boundary10624 screenA130300Rows10560_10624 :=
  screenA130300Block10560_10592.append screenA130300Block10592_10624

def screenA130300Rows10496_10624 : List CellEndpoint := screenA130300Rows10496_10560++screenA130300Rows10560_10624
theorem screenA130300Block10496_10624 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10496 screenA130300Boundary10624 screenA130300Rows10496_10624 :=
  screenA130300Block10496_10560.append screenA130300Block10560_10624

def screenA130300Rows10624_10688 : List CellEndpoint := screenA130300Rows10624_10656++screenA130300Rows10656_10688
theorem screenA130300Block10624_10688 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10624 screenA130300Boundary10688 screenA130300Rows10624_10688 :=
  screenA130300Block10624_10656.append screenA130300Block10656_10688

def screenA130300Rows10688_10752 : List CellEndpoint := screenA130300Rows10688_10720++screenA130300Rows10720_10752
theorem screenA130300Block10688_10752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10688 screenA130300Boundary10752 screenA130300Rows10688_10752 :=
  screenA130300Block10688_10720.append screenA130300Block10720_10752

def screenA130300Rows10624_10752 : List CellEndpoint := screenA130300Rows10624_10688++screenA130300Rows10688_10752
theorem screenA130300Block10624_10752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10624 screenA130300Boundary10752 screenA130300Rows10624_10752 :=
  screenA130300Block10624_10688.append screenA130300Block10688_10752

def screenA130300Rows10496_10752 : List CellEndpoint := screenA130300Rows10496_10624++screenA130300Rows10624_10752
theorem screenA130300Block10496_10752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10496 screenA130300Boundary10752 screenA130300Rows10496_10752 :=
  screenA130300Block10496_10624.append screenA130300Block10624_10752

def screenA130300Rows10240_10752 : List CellEndpoint := screenA130300Rows10240_10496++screenA130300Rows10496_10752
theorem screenA130300Block10240_10752 : GridCertificateBlock screenA130300Parameters screenA130300Boundary10240 screenA130300Boundary10752 screenA130300Rows10240_10752 :=
  screenA130300Block10240_10496.append screenA130300Block10496_10752

end V8.RealModel.ScreenGrid
