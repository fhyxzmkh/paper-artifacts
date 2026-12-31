import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows15360_15392 : List CellEndpoint := [
  ⟨3522774,3811988⟩,
  ⟨3522738,3811955⟩,
  ⟨3522702,3811923⟩,
  ⟨3522666,3811891⟩,
  ⟨3522629,3811859⟩,
  ⟨3522593,3811827⟩,
  ⟨3522557,3811794⟩,
  ⟨3522521,3811762⟩,
  ⟨3522485,3811730⟩,
  ⟨3522449,3811698⟩,
  ⟨3522412,3811666⟩,
  ⟨3522376,3811634⟩,
  ⟨3522340,3811602⟩,
  ⟨3522304,3811569⟩,
  ⟨3522268,3811537⟩,
  ⟨3522232,3811505⟩,
  ⟨3522195,3811473⟩,
  ⟨3522159,3811441⟩,
  ⟨3522123,3811409⟩,
  ⟨3522087,3811377⟩,
  ⟨3522051,3811344⟩,
  ⟨3522015,3811312⟩,
  ⟨3521978,3811280⟩,
  ⟨3521942,3811248⟩,
  ⟨3521906,3811216⟩,
  ⟨3521870,3811184⟩,
  ⟨3521834,3811152⟩,
  ⟨3521798,3811119⟩,
  ⟨3521761,3811087⟩,
  ⟨3521725,3811055⟩,
  ⟨3521689,3811023⟩,
  ⟨3521653,3810991⟩
]

theorem screenB564600Block15360_15392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary15392 screenB564600Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15360 screenB564600Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15392_15424 : List CellEndpoint := [
  ⟨3521617,3810959⟩,
  ⟨3521581,3810927⟩,
  ⟨3521545,3810895⟩,
  ⟨3521509,3810862⟩,
  ⟨3521472,3810830⟩,
  ⟨3521436,3810798⟩,
  ⟨3521400,3810766⟩,
  ⟨3521364,3810734⟩,
  ⟨3521328,3810702⟩,
  ⟨3521292,3810670⟩,
  ⟨3521256,3810638⟩,
  ⟨3521220,3810606⟩,
  ⟨3521183,3810574⟩,
  ⟨3521147,3810541⟩,
  ⟨3521111,3810509⟩,
  ⟨3521075,3810477⟩,
  ⟨3521039,3810445⟩,
  ⟨3521003,3810413⟩,
  ⟨3520967,3810381⟩,
  ⟨3520931,3810349⟩,
  ⟨3520895,3810317⟩,
  ⟨3520859,3810285⟩,
  ⟨3520822,3810253⟩,
  ⟨3520786,3810221⟩,
  ⟨3520750,3810189⟩,
  ⟨3520714,3810156⟩,
  ⟨3520678,3810124⟩,
  ⟨3520642,3810092⟩,
  ⟨3520606,3810060⟩,
  ⟨3520570,3810028⟩,
  ⟨3520534,3809996⟩,
  ⟨3520498,3809964⟩
]

theorem screenB564600Block15392_15424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15392 screenB564600Boundary15424 screenB564600Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15392 screenB564600Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15424_15456 : List CellEndpoint := [
  ⟨3520462,3809932⟩,
  ⟨3520425,3809900⟩,
  ⟨3520389,3809868⟩,
  ⟨3520353,3809836⟩,
  ⟨3520317,3809804⟩,
  ⟨3520281,3809772⟩,
  ⟨3520245,3809740⟩,
  ⟨3520209,3809708⟩,
  ⟨3520173,3809676⟩,
  ⟨3520137,3809644⟩,
  ⟨3520101,3809612⟩,
  ⟨3520065,3809579⟩,
  ⟨3520029,3809547⟩,
  ⟨3519993,3809515⟩,
  ⟨3519957,3809483⟩,
  ⟨3519921,3809451⟩,
  ⟨3519885,3809419⟩,
  ⟨3519848,3809387⟩,
  ⟨3519812,3809355⟩,
  ⟨3519776,3809323⟩,
  ⟨3519740,3809291⟩,
  ⟨3519704,3809259⟩,
  ⟨3519668,3809227⟩,
  ⟨3519632,3809195⟩,
  ⟨3519596,3809163⟩,
  ⟨3519560,3809131⟩,
  ⟨3519524,3809099⟩,
  ⟨3519488,3809067⟩,
  ⟨3519452,3809035⟩,
  ⟨3519416,3809003⟩,
  ⟨3519380,3808971⟩,
  ⟨3519344,3808939⟩
]

theorem screenB564600Block15424_15456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15424 screenB564600Boundary15456 screenB564600Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15424 screenB564600Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15456_15488 : List CellEndpoint := [
  ⟨3519308,3808907⟩,
  ⟨3519272,3808875⟩,
  ⟨3519236,3808843⟩,
  ⟨3519200,3808811⟩,
  ⟨3519164,3808779⟩,
  ⟨3519128,3808747⟩,
  ⟨3519092,3808715⟩,
  ⟨3519056,3808683⟩,
  ⟨3519020,3808651⟩,
  ⟨3518984,3808619⟩,
  ⟨3518948,3808587⟩,
  ⟨3518912,3808555⟩,
  ⟨3518876,3808523⟩,
  ⟨3518840,3808491⟩,
  ⟨3518804,3808459⟩,
  ⟨3518768,3808427⟩,
  ⟨3518732,3808395⟩,
  ⟨3518696,3808363⟩,
  ⟨3518660,3808331⟩,
  ⟨3518624,3808299⟩,
  ⟨3518588,3808267⟩,
  ⟨3518552,3808235⟩,
  ⟨3518516,3808204⟩,
  ⟨3518480,3808172⟩,
  ⟨3518444,3808140⟩,
  ⟨3518408,3808108⟩,
  ⟨3518372,3808076⟩,
  ⟨3518336,3808044⟩,
  ⟨3518300,3808012⟩,
  ⟨3518264,3807980⟩,
  ⟨3518228,3807948⟩,
  ⟨3518192,3807916⟩
]

theorem screenB564600Block15456_15488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15456 screenB564600Boundary15488 screenB564600Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15456 screenB564600Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15488_15520 : List CellEndpoint := [
  ⟨3518156,3807884⟩,
  ⟨3518120,3807852⟩,
  ⟨3518084,3807820⟩,
  ⟨3518048,3807788⟩,
  ⟨3518013,3807756⟩,
  ⟨3517977,3807724⟩,
  ⟨3517941,3807692⟩,
  ⟨3517905,3807660⟩,
  ⟨3517869,3807629⟩,
  ⟨3517833,3807597⟩,
  ⟨3517797,3807565⟩,
  ⟨3517761,3807533⟩,
  ⟨3517725,3807501⟩,
  ⟨3517689,3807469⟩,
  ⟨3517653,3807437⟩,
  ⟨3517617,3807405⟩,
  ⟨3517581,3807373⟩,
  ⟨3517545,3807341⟩,
  ⟨3517509,3807309⟩,
  ⟨3517473,3807277⟩,
  ⟨3517437,3807246⟩,
  ⟨3517402,3807214⟩,
  ⟨3517366,3807182⟩,
  ⟨3517330,3807150⟩,
  ⟨3517294,3807118⟩,
  ⟨3517258,3807086⟩,
  ⟨3517222,3807054⟩,
  ⟨3517186,3807022⟩,
  ⟨3517150,3806990⟩,
  ⟨3517114,3806958⟩,
  ⟨3517078,3806927⟩,
  ⟨3517042,3806895⟩
]

theorem screenB564600Block15488_15520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15488 screenB564600Boundary15520 screenB564600Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15488 screenB564600Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15520_15552 : List CellEndpoint := [
  ⟨3517006,3806863⟩,
  ⟨3516971,3806831⟩,
  ⟨3516935,3806799⟩,
  ⟨3516899,3806767⟩,
  ⟨3516863,3806735⟩,
  ⟨3516827,3806703⟩,
  ⟨3516791,3806672⟩,
  ⟨3516755,3806640⟩,
  ⟨3516719,3806608⟩,
  ⟨3516683,3806576⟩,
  ⟨3516647,3806544⟩,
  ⟨3516612,3806512⟩,
  ⟨3516576,3806480⟩,
  ⟨3516540,3806449⟩,
  ⟨3516504,3806417⟩,
  ⟨3516468,3806385⟩,
  ⟨3516432,3806353⟩,
  ⟨3516396,3806321⟩,
  ⟨3516360,3806289⟩,
  ⟨3516325,3806257⟩,
  ⟨3516289,3806226⟩,
  ⟨3516253,3806194⟩,
  ⟨3516217,3806162⟩,
  ⟨3516181,3806130⟩,
  ⟨3516145,3806098⟩,
  ⟨3516109,3806066⟩,
  ⟨3516073,3806034⟩,
  ⟨3516038,3806003⟩,
  ⟨3516002,3805971⟩,
  ⟨3515966,3805939⟩,
  ⟨3515930,3805907⟩,
  ⟨3515894,3805875⟩
]

theorem screenB564600Block15520_15552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15520 screenB564600Boundary15552 screenB564600Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15520 screenB564600Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15552_15584 : List CellEndpoint := [
  ⟨3515858,3805844⟩,
  ⟨3515823,3805812⟩,
  ⟨3515787,3805780⟩,
  ⟨3515751,3805748⟩,
  ⟨3515715,3805716⟩,
  ⟨3515679,3805684⟩,
  ⟨3515643,3805653⟩,
  ⟨3515607,3805621⟩,
  ⟨3515572,3805589⟩,
  ⟨3515536,3805557⟩,
  ⟨3515500,3805525⟩,
  ⟨3515464,3805494⟩,
  ⟨3515428,3805462⟩,
  ⟨3515392,3805430⟩,
  ⟨3515357,3805398⟩,
  ⟨3515321,3805366⟩,
  ⟨3515285,3805335⟩,
  ⟨3515249,3805303⟩,
  ⟨3515213,3805271⟩,
  ⟨3515178,3805239⟩,
  ⟨3515142,3805207⟩,
  ⟨3515106,3805176⟩,
  ⟨3515070,3805144⟩,
  ⟨3515034,3805112⟩,
  ⟨3514998,3805080⟩,
  ⟨3514963,3805048⟩,
  ⟨3514927,3805017⟩,
  ⟨3514891,3804985⟩,
  ⟨3514855,3804953⟩,
  ⟨3514819,3804921⟩,
  ⟨3514784,3804890⟩,
  ⟨3514748,3804858⟩
]

theorem screenB564600Block15552_15584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15552 screenB564600Boundary15584 screenB564600Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15552 screenB564600Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15584_15616 : List CellEndpoint := [
  ⟨3514712,3804826⟩,
  ⟨3514676,3804794⟩,
  ⟨3514641,3804762⟩,
  ⟨3514605,3804731⟩,
  ⟨3514569,3804699⟩,
  ⟨3514533,3804667⟩,
  ⟨3514497,3804635⟩,
  ⟨3514462,3804604⟩,
  ⟨3514426,3804572⟩,
  ⟨3514390,3804540⟩,
  ⟨3514354,3804508⟩,
  ⟨3514318,3804477⟩,
  ⟨3514283,3804445⟩,
  ⟨3514247,3804413⟩,
  ⟨3514211,3804381⟩,
  ⟨3514175,3804350⟩,
  ⟨3514140,3804318⟩,
  ⟨3514104,3804286⟩,
  ⟨3514068,3804255⟩,
  ⟨3514032,3804223⟩,
  ⟨3513997,3804191⟩,
  ⟨3513961,3804159⟩,
  ⟨3513925,3804128⟩,
  ⟨3513889,3804096⟩,
  ⟨3513854,3804064⟩,
  ⟨3513818,3804032⟩,
  ⟨3513782,3804001⟩,
  ⟨3513746,3803969⟩,
  ⟨3513711,3803937⟩,
  ⟨3513675,3803906⟩,
  ⟨3513639,3803874⟩,
  ⟨3513603,3803842⟩
]

theorem screenB564600Block15584_15616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15584 screenB564600Boundary15616 screenB564600Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15584 screenB564600Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15616_15648 : List CellEndpoint := [
  ⟨3513568,3803810⟩,
  ⟨3513532,3803779⟩,
  ⟨3513496,3803747⟩,
  ⟨3513461,3803715⟩,
  ⟨3513425,3803684⟩,
  ⟨3513389,3803652⟩,
  ⟨3513353,3803620⟩,
  ⟨3513318,3803588⟩,
  ⟨3513282,3803557⟩,
  ⟨3513246,3803525⟩,
  ⟨3513210,3803493⟩,
  ⟨3513175,3803462⟩,
  ⟨3513139,3803430⟩,
  ⟨3513103,3803398⟩,
  ⟨3513068,3803367⟩,
  ⟨3513032,3803335⟩,
  ⟨3512996,3803303⟩,
  ⟨3512961,3803272⟩,
  ⟨3512925,3803240⟩,
  ⟨3512889,3803208⟩,
  ⟨3512853,3803177⟩,
  ⟨3512818,3803145⟩,
  ⟨3512782,3803113⟩,
  ⟨3512746,3803082⟩,
  ⟨3512711,3803050⟩,
  ⟨3512675,3803018⟩,
  ⟨3512639,3802987⟩,
  ⟨3512604,3802955⟩,
  ⟨3512568,3802923⟩,
  ⟨3512532,3802892⟩,
  ⟨3512497,3802860⟩,
  ⟨3512461,3802828⟩
]

theorem screenB564600Block15616_15648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15616 screenB564600Boundary15648 screenB564600Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15616 screenB564600Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15648_15680 : List CellEndpoint := [
  ⟨3512425,3802797⟩,
  ⟨3512390,3802765⟩,
  ⟨3512354,3802733⟩,
  ⟨3512318,3802702⟩,
  ⟨3512283,3802670⟩,
  ⟨3512247,3802638⟩,
  ⟨3512211,3802607⟩,
  ⟨3512176,3802575⟩,
  ⟨3512140,3802543⟩,
  ⟨3512104,3802512⟩,
  ⟨3512069,3802480⟩,
  ⟨3512033,3802449⟩,
  ⟨3511997,3802417⟩,
  ⟨3511962,3802385⟩,
  ⟨3511926,3802354⟩,
  ⟨3511890,3802322⟩,
  ⟨3511855,3802290⟩,
  ⟨3511819,3802259⟩,
  ⟨3511783,3802227⟩,
  ⟨3511748,3802196⟩,
  ⟨3511712,3802164⟩,
  ⟨3511676,3802132⟩,
  ⟨3511641,3802101⟩,
  ⟨3511605,3802069⟩,
  ⟨3511570,3802037⟩,
  ⟨3511534,3802006⟩,
  ⟨3511498,3801974⟩,
  ⟨3511463,3801943⟩,
  ⟨3511427,3801911⟩,
  ⟨3511391,3801879⟩,
  ⟨3511356,3801848⟩,
  ⟨3511320,3801816⟩
]

theorem screenB564600Block15648_15680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15648 screenB564600Boundary15680 screenB564600Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15648 screenB564600Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15680_15712 : List CellEndpoint := [
  ⟨3511284,3801785⟩,
  ⟨3511249,3801753⟩,
  ⟨3511213,3801721⟩,
  ⟨3511178,3801690⟩,
  ⟨3511142,3801658⟩,
  ⟨3511106,3801627⟩,
  ⟨3511071,3801595⟩,
  ⟨3511035,3801564⟩,
  ⟨3511000,3801532⟩,
  ⟨3510964,3801500⟩,
  ⟨3510928,3801469⟩,
  ⟨3510893,3801437⟩,
  ⟨3510857,3801406⟩,
  ⟨3510822,3801374⟩,
  ⟨3510786,3801342⟩,
  ⟨3510750,3801311⟩,
  ⟨3510715,3801279⟩,
  ⟨3510679,3801248⟩,
  ⟨3510644,3801216⟩,
  ⟨3510608,3801185⟩,
  ⟨3510572,3801153⟩,
  ⟨3510537,3801122⟩,
  ⟨3510501,3801090⟩,
  ⟨3510466,3801058⟩,
  ⟨3510430,3801027⟩,
  ⟨3510394,3800995⟩,
  ⟨3510359,3800964⟩,
  ⟨3510323,3800932⟩,
  ⟨3510288,3800901⟩,
  ⟨3510252,3800869⟩,
  ⟨3510217,3800838⟩,
  ⟨3510181,3800806⟩
]

theorem screenB564600Block15680_15712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15680 screenB564600Boundary15712 screenB564600Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15680 screenB564600Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15712_15744 : List CellEndpoint := [
  ⟨3510145,3800774⟩,
  ⟨3510110,3800743⟩,
  ⟨3510074,3800711⟩,
  ⟨3510039,3800680⟩,
  ⟨3510003,3800648⟩,
  ⟨3509968,3800617⟩,
  ⟨3509932,3800585⟩,
  ⟨3509897,3800554⟩,
  ⟨3509861,3800522⟩,
  ⟨3509825,3800491⟩,
  ⟨3509790,3800459⟩,
  ⟨3509754,3800428⟩,
  ⟨3509719,3800396⟩,
  ⟨3509683,3800365⟩,
  ⟨3509648,3800333⟩,
  ⟨3509612,3800302⟩,
  ⟨3509577,3800270⟩,
  ⟨3509541,3800239⟩,
  ⟨3509505,3800207⟩,
  ⟨3509470,3800176⟩,
  ⟨3509434,3800144⟩,
  ⟨3509399,3800113⟩,
  ⟨3509363,3800081⟩,
  ⟨3509328,3800050⟩,
  ⟨3509292,3800018⟩,
  ⟨3509257,3799987⟩,
  ⟨3509221,3799955⟩,
  ⟨3509186,3799924⟩,
  ⟨3509150,3799892⟩,
  ⟨3509115,3799861⟩,
  ⟨3509079,3799829⟩,
  ⟨3509044,3799798⟩
]

theorem screenB564600Block15712_15744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15712 screenB564600Boundary15744 screenB564600Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15712 screenB564600Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15744_15776 : List CellEndpoint := [
  ⟨3509008,3799766⟩,
  ⟨3508973,3799735⟩,
  ⟨3508937,3799703⟩,
  ⟨3508902,3799672⟩,
  ⟨3508866,3799640⟩,
  ⟨3508831,3799609⟩,
  ⟨3508795,3799577⟩,
  ⟨3508760,3799546⟩,
  ⟨3508724,3799514⟩,
  ⟨3508689,3799483⟩,
  ⟨3508653,3799451⟩,
  ⟨3508618,3799420⟩,
  ⟨3508582,3799388⟩,
  ⟨3508547,3799357⟩,
  ⟨3508511,3799326⟩,
  ⟨3508476,3799294⟩,
  ⟨3508440,3799263⟩,
  ⟨3508405,3799231⟩,
  ⟨3508369,3799200⟩,
  ⟨3508334,3799168⟩,
  ⟨3508298,3799137⟩,
  ⟨3508263,3799105⟩,
  ⟨3508227,3799074⟩,
  ⟨3508192,3799043⟩,
  ⟨3508156,3799011⟩,
  ⟨3508121,3798980⟩,
  ⟨3508085,3798948⟩,
  ⟨3508050,3798917⟩,
  ⟨3508015,3798885⟩,
  ⟨3507979,3798854⟩,
  ⟨3507944,3798822⟩,
  ⟨3507908,3798791⟩
]

theorem screenB564600Block15744_15776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15744 screenB564600Boundary15776 screenB564600Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15744 screenB564600Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15776_15808 : List CellEndpoint := [
  ⟨3507873,3798760⟩,
  ⟨3507837,3798728⟩,
  ⟨3507802,3798697⟩,
  ⟨3507766,3798665⟩,
  ⟨3507731,3798634⟩,
  ⟨3507695,3798603⟩,
  ⟨3507660,3798571⟩,
  ⟨3507625,3798540⟩,
  ⟨3507589,3798508⟩,
  ⟨3507554,3798477⟩,
  ⟨3507518,3798445⟩,
  ⟨3507483,3798414⟩,
  ⟨3507447,3798383⟩,
  ⟨3507412,3798351⟩,
  ⟨3507377,3798320⟩,
  ⟨3507341,3798288⟩,
  ⟨3507306,3798257⟩,
  ⟨3507270,3798226⟩,
  ⟨3507235,3798194⟩,
  ⟨3507199,3798163⟩,
  ⟨3507164,3798131⟩,
  ⟨3507129,3798100⟩,
  ⟨3507093,3798069⟩,
  ⟨3507058,3798037⟩,
  ⟨3507022,3798006⟩,
  ⟨3506987,3797975⟩,
  ⟨3506952,3797943⟩,
  ⟨3506916,3797912⟩,
  ⟨3506881,3797880⟩,
  ⟨3506845,3797849⟩,
  ⟨3506810,3797818⟩,
  ⟨3506775,3797786⟩
]

theorem screenB564600Block15776_15808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15776 screenB564600Boundary15808 screenB564600Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15776 screenB564600Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15808_15840 : List CellEndpoint := [
  ⟨3506739,3797755⟩,
  ⟨3506704,3797724⟩,
  ⟨3506668,3797692⟩,
  ⟨3506633,3797661⟩,
  ⟨3506598,3797629⟩,
  ⟨3506562,3797598⟩,
  ⟨3506527,3797567⟩,
  ⟨3506491,3797535⟩,
  ⟨3506456,3797504⟩,
  ⟨3506421,3797473⟩,
  ⟨3506385,3797441⟩,
  ⟨3506350,3797410⟩,
  ⟨3506315,3797379⟩,
  ⟨3506279,3797347⟩,
  ⟨3506244,3797316⟩,
  ⟨3506208,3797285⟩,
  ⟨3506173,3797253⟩,
  ⟨3506138,3797222⟩,
  ⟨3506102,3797191⟩,
  ⟨3506067,3797159⟩,
  ⟨3506032,3797128⟩,
  ⟨3505996,3797097⟩,
  ⟨3505961,3797065⟩,
  ⟨3505926,3797034⟩,
  ⟨3505890,3797003⟩,
  ⟨3505855,3796971⟩,
  ⟨3505819,3796940⟩,
  ⟨3505784,3796909⟩,
  ⟨3505749,3796877⟩,
  ⟨3505713,3796846⟩,
  ⟨3505678,3796815⟩,
  ⟨3505643,3796783⟩
]

theorem screenB564600Block15808_15840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15808 screenB564600Boundary15840 screenB564600Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15808 screenB564600Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15840_15872 : List CellEndpoint := [
  ⟨3505607,3796752⟩,
  ⟨3505572,3796721⟩,
  ⟨3505537,3796689⟩,
  ⟨3505501,3796658⟩,
  ⟨3505466,3796627⟩,
  ⟨3505431,3796595⟩,
  ⟨3505395,3796564⟩,
  ⟨3505360,3796533⟩,
  ⟨3505325,3796502⟩,
  ⟨3505289,3796470⟩,
  ⟨3505254,3796439⟩,
  ⟨3505219,3796408⟩,
  ⟨3505183,3796376⟩,
  ⟨3505148,3796345⟩,
  ⟨3505113,3796314⟩,
  ⟨3505077,3796282⟩,
  ⟨3505042,3796251⟩,
  ⟨3505007,3796220⟩,
  ⟨3504971,3796189⟩,
  ⟨3504936,3796157⟩,
  ⟨3504901,3796126⟩,
  ⟨3504865,3796095⟩,
  ⟨3504830,3796064⟩,
  ⟨3504795,3796032⟩,
  ⟨3504760,3796001⟩,
  ⟨3504724,3795970⟩,
  ⟨3504689,3795938⟩,
  ⟨3504654,3795907⟩,
  ⟨3504618,3795876⟩,
  ⟨3504583,3795845⟩,
  ⟨3504548,3795813⟩,
  ⟨3504512,3795782⟩
]

theorem screenB564600Block15840_15872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15840 screenB564600Boundary15872 screenB564600Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15840 screenB564600Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15872_15904 : List CellEndpoint := [
  ⟨3504477,3795751⟩,
  ⟨3504442,3795720⟩,
  ⟨3504407,3795688⟩,
  ⟨3504371,3795657⟩,
  ⟨3504336,3795626⟩,
  ⟨3504301,3795595⟩,
  ⟨3504265,3795563⟩,
  ⟨3504230,3795532⟩,
  ⟨3504195,3795501⟩,
  ⟨3504160,3795470⟩,
  ⟨3504124,3795438⟩,
  ⟨3504089,3795407⟩,
  ⟨3504054,3795376⟩,
  ⟨3504019,3795345⟩,
  ⟨3503983,3795313⟩,
  ⟨3503948,3795282⟩,
  ⟨3503913,3795251⟩,
  ⟨3503878,3795220⟩,
  ⟨3503842,3795189⟩,
  ⟨3503807,3795157⟩,
  ⟨3503772,3795126⟩,
  ⟨3503737,3795095⟩,
  ⟨3503701,3795064⟩,
  ⟨3503666,3795032⟩,
  ⟨3503631,3795001⟩,
  ⟨3503596,3794970⟩,
  ⟨3503560,3794939⟩,
  ⟨3503525,3794908⟩,
  ⟨3503490,3794876⟩,
  ⟨3503455,3794845⟩,
  ⟨3503419,3794814⟩,
  ⟨3503384,3794783⟩
]

theorem screenB564600Block15872_15904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15872 screenB564600Boundary15904 screenB564600Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15872 screenB564600Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15904_15936 : List CellEndpoint := [
  ⟨3503349,3794752⟩,
  ⟨3503314,3794720⟩,
  ⟨3503278,3794689⟩,
  ⟨3503243,3794658⟩,
  ⟨3503208,3794627⟩,
  ⟨3503173,3794596⟩,
  ⟨3503137,3794564⟩,
  ⟨3503102,3794533⟩,
  ⟨3503067,3794502⟩,
  ⟨3503032,3794471⟩,
  ⟨3502997,3794440⟩,
  ⟨3502961,3794408⟩,
  ⟨3502926,3794377⟩,
  ⟨3502891,3794346⟩,
  ⟨3502856,3794315⟩,
  ⟨3502821,3794284⟩,
  ⟨3502785,3794252⟩,
  ⟨3502750,3794221⟩,
  ⟨3502715,3794190⟩,
  ⟨3502680,3794159⟩,
  ⟨3502645,3794128⟩,
  ⟨3502609,3794097⟩,
  ⟨3502574,3794065⟩,
  ⟨3502539,3794034⟩,
  ⟨3502504,3794003⟩,
  ⟨3502469,3793972⟩,
  ⟨3502433,3793941⟩,
  ⟨3502398,3793910⟩,
  ⟨3502363,3793879⟩,
  ⟨3502328,3793847⟩,
  ⟨3502293,3793816⟩,
  ⟨3502257,3793785⟩
]

theorem screenB564600Block15904_15936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15904 screenB564600Boundary15936 screenB564600Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15904 screenB564600Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15936_15968 : List CellEndpoint := [
  ⟨3502222,3793754⟩,
  ⟨3502187,3793723⟩,
  ⟨3502152,3793692⟩,
  ⟨3502117,3793660⟩,
  ⟨3502082,3793629⟩,
  ⟨3502046,3793598⟩,
  ⟨3502011,3793567⟩,
  ⟨3501976,3793536⟩,
  ⟨3501941,3793505⟩,
  ⟨3501906,3793474⟩,
  ⟨3501871,3793443⟩,
  ⟨3501835,3793411⟩,
  ⟨3501800,3793380⟩,
  ⟨3501765,3793349⟩,
  ⟨3501730,3793318⟩,
  ⟨3501695,3793287⟩,
  ⟨3501660,3793256⟩,
  ⟨3501624,3793225⟩,
  ⟨3501589,3793194⟩,
  ⟨3501554,3793162⟩,
  ⟨3501519,3793131⟩,
  ⟨3501484,3793100⟩,
  ⟨3501449,3793069⟩,
  ⟨3501414,3793038⟩,
  ⟨3501378,3793007⟩,
  ⟨3501343,3792976⟩,
  ⟨3501308,3792945⟩,
  ⟨3501273,3792914⟩,
  ⟨3501238,3792882⟩,
  ⟨3501203,3792851⟩,
  ⟨3501168,3792820⟩,
  ⟨3501133,3792789⟩
]

theorem screenB564600Block15936_15968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15936 screenB564600Boundary15968 screenB564600Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15936 screenB564600Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15968_16000 : List CellEndpoint := [
  ⟨3501097,3792758⟩,
  ⟨3501062,3792727⟩,
  ⟨3501027,3792696⟩,
  ⟨3500992,3792665⟩,
  ⟨3500957,3792634⟩,
  ⟨3500922,3792603⟩,
  ⟨3500887,3792572⟩,
  ⟨3500852,3792541⟩,
  ⟨3500817,3792509⟩,
  ⟨3500781,3792478⟩,
  ⟨3500746,3792447⟩,
  ⟨3500711,3792416⟩,
  ⟨3500676,3792385⟩,
  ⟨3500641,3792354⟩,
  ⟨3500606,3792323⟩,
  ⟨3500571,3792292⟩,
  ⟨3500536,3792261⟩,
  ⟨3500501,3792230⟩,
  ⟨3500466,3792199⟩,
  ⟨3500430,3792168⟩,
  ⟨3500395,3792137⟩,
  ⟨3500360,3792106⟩,
  ⟨3500325,3792075⟩,
  ⟨3500290,3792043⟩,
  ⟨3500255,3792012⟩,
  ⟨3500220,3791981⟩,
  ⟨3500185,3791950⟩,
  ⟨3500150,3791919⟩,
  ⟨3500115,3791888⟩,
  ⟨3500080,3791857⟩,
  ⟨3500044,3791826⟩,
  ⟨3500009,3791795⟩
]

theorem screenB564600Block15968_16000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15968 screenB564600Boundary16000 screenB564600Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 15968 screenB564600Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16000_16032 : List CellEndpoint := [
  ⟨3499974,3791764⟩,
  ⟨3499939,3791733⟩,
  ⟨3499904,3791702⟩,
  ⟨3499869,3791671⟩,
  ⟨3499834,3791640⟩,
  ⟨3499799,3791609⟩,
  ⟨3499764,3791578⟩,
  ⟨3499729,3791547⟩,
  ⟨3499694,3791516⟩,
  ⟨3499659,3791485⟩,
  ⟨3499624,3791454⟩,
  ⟨3499589,3791423⟩,
  ⟨3499554,3791392⟩,
  ⟨3499518,3791361⟩,
  ⟨3499483,3791330⟩,
  ⟨3499448,3791299⟩,
  ⟨3499413,3791268⟩,
  ⟨3499378,3791237⟩,
  ⟨3499343,3791206⟩,
  ⟨3499308,3791175⟩,
  ⟨3499273,3791144⟩,
  ⟨3499238,3791113⟩,
  ⟨3499203,3791082⟩,
  ⟨3499168,3791051⟩,
  ⟨3499133,3791020⟩,
  ⟨3499098,3790989⟩,
  ⟨3499063,3790958⟩,
  ⟨3499028,3790927⟩,
  ⟨3498993,3790896⟩,
  ⟨3498958,3790865⟩,
  ⟨3498923,3790834⟩,
  ⟨3498888,3790803⟩
]

theorem screenB564600Block16000_16032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16000 screenB564600Boundary16032 screenB564600Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16000 screenB564600Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16032_16064 : List CellEndpoint := [
  ⟨3498853,3790772⟩,
  ⟨3498818,3790741⟩,
  ⟨3498783,3790710⟩,
  ⟨3498748,3790679⟩,
  ⟨3498713,3790648⟩,
  ⟨3498678,3790617⟩,
  ⟨3498643,3790586⟩,
  ⟨3498608,3790555⟩,
  ⟨3498573,3790524⟩,
  ⟨3498538,3790493⟩,
  ⟨3498503,3790462⟩,
  ⟨3498468,3790431⟩,
  ⟨3498433,3790400⟩,
  ⟨3498398,3790369⟩,
  ⟨3498363,3790338⟩,
  ⟨3498328,3790307⟩,
  ⟨3498293,3790276⟩,
  ⟨3498258,3790245⟩,
  ⟨3498223,3790214⟩,
  ⟨3498188,3790183⟩,
  ⟨3498153,3790152⟩,
  ⟨3498118,3790122⟩,
  ⟨3498083,3790091⟩,
  ⟨3498048,3790060⟩,
  ⟨3498013,3790029⟩,
  ⟨3497978,3789998⟩,
  ⟨3497943,3789967⟩,
  ⟨3497908,3789936⟩,
  ⟨3497873,3789905⟩,
  ⟨3497838,3789874⟩,
  ⟨3497803,3789843⟩,
  ⟨3497768,3789812⟩
]

theorem screenB564600Block16032_16064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16032 screenB564600Boundary16064 screenB564600Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16032 screenB564600Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16064_16096 : List CellEndpoint := [
  ⟨3497733,3789781⟩,
  ⟨3497698,3789750⟩,
  ⟨3497663,3789719⟩,
  ⟨3497628,3789688⟩,
  ⟨3497593,3789658⟩,
  ⟨3497558,3789627⟩,
  ⟨3497523,3789596⟩,
  ⟨3497488,3789565⟩,
  ⟨3497454,3789534⟩,
  ⟨3497419,3789503⟩,
  ⟨3497384,3789472⟩,
  ⟨3497349,3789441⟩,
  ⟨3497314,3789410⟩,
  ⟨3497279,3789379⟩,
  ⟨3497244,3789348⟩,
  ⟨3497209,3789317⟩,
  ⟨3497174,3789287⟩,
  ⟨3497139,3789256⟩,
  ⟨3497104,3789225⟩,
  ⟨3497069,3789194⟩,
  ⟨3497034,3789163⟩,
  ⟨3496999,3789132⟩,
  ⟨3496964,3789101⟩,
  ⟨3496930,3789070⟩,
  ⟨3496895,3789039⟩,
  ⟨3496860,3789009⟩,
  ⟨3496825,3788978⟩,
  ⟨3496790,3788947⟩,
  ⟨3496755,3788916⟩,
  ⟨3496720,3788885⟩,
  ⟨3496685,3788854⟩,
  ⟨3496650,3788823⟩
]

theorem screenB564600Block16064_16096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16064 screenB564600Boundary16096 screenB564600Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16064 screenB564600Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16096_16128 : List CellEndpoint := [
  ⟨3496615,3788792⟩,
  ⟨3496580,3788762⟩,
  ⟨3496545,3788731⟩,
  ⟨3496511,3788700⟩,
  ⟨3496476,3788669⟩,
  ⟨3496441,3788638⟩,
  ⟨3496406,3788607⟩,
  ⟨3496371,3788576⟩,
  ⟨3496336,3788545⟩,
  ⟨3496301,3788515⟩,
  ⟨3496266,3788484⟩,
  ⟨3496231,3788453⟩,
  ⟨3496197,3788422⟩,
  ⟨3496162,3788391⟩,
  ⟨3496127,3788360⟩,
  ⟨3496092,3788329⟩,
  ⟨3496057,3788299⟩,
  ⟨3496022,3788268⟩,
  ⟨3495987,3788237⟩,
  ⟨3495952,3788206⟩,
  ⟨3495918,3788175⟩,
  ⟨3495883,3788144⟩,
  ⟨3495848,3788114⟩,
  ⟨3495813,3788083⟩,
  ⟨3495778,3788052⟩,
  ⟨3495743,3788021⟩,
  ⟨3495708,3787990⟩,
  ⟨3495673,3787959⟩,
  ⟨3495639,3787929⟩,
  ⟨3495604,3787898⟩,
  ⟨3495569,3787867⟩,
  ⟨3495534,3787836⟩
]

theorem screenB564600Block16096_16128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16096 screenB564600Boundary16128 screenB564600Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16096 screenB564600Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16128_16160 : List CellEndpoint := [
  ⟨3495499,3787805⟩,
  ⟨3495464,3787775⟩,
  ⟨3495429,3787744⟩,
  ⟨3495395,3787713⟩,
  ⟨3495360,3787682⟩,
  ⟨3495325,3787651⟩,
  ⟨3495290,3787620⟩,
  ⟨3495255,3787590⟩,
  ⟨3495220,3787559⟩,
  ⟨3495186,3787528⟩,
  ⟨3495151,3787497⟩,
  ⟨3495116,3787466⟩,
  ⟨3495081,3787436⟩,
  ⟨3495046,3787405⟩,
  ⟨3495011,3787374⟩,
  ⟨3494977,3787343⟩,
  ⟨3494942,3787312⟩,
  ⟨3494907,3787282⟩,
  ⟨3494872,3787251⟩,
  ⟨3494837,3787220⟩,
  ⟨3494802,3787189⟩,
  ⟨3494768,3787158⟩,
  ⟨3494733,3787128⟩,
  ⟨3494698,3787097⟩,
  ⟨3494663,3787066⟩,
  ⟨3494628,3787035⟩,
  ⟨3494593,3787005⟩,
  ⟨3494559,3786974⟩,
  ⟨3494524,3786943⟩,
  ⟨3494489,3786912⟩,
  ⟨3494454,3786882⟩,
  ⟨3494419,3786851⟩
]

theorem screenB564600Block16128_16160 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16128 screenB564600Boundary16160 screenB564600Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16128 screenB564600Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16160_16192 : List CellEndpoint := [
  ⟨3494385,3786820⟩,
  ⟨3494350,3786789⟩,
  ⟨3494315,3786758⟩,
  ⟨3494280,3786728⟩,
  ⟨3494245,3786697⟩,
  ⟨3494211,3786666⟩,
  ⟨3494176,3786635⟩,
  ⟨3494141,3786605⟩,
  ⟨3494106,3786574⟩,
  ⟨3494071,3786543⟩,
  ⟨3494037,3786512⟩,
  ⟨3494002,3786482⟩,
  ⟨3493967,3786451⟩,
  ⟨3493932,3786420⟩,
  ⟨3493897,3786389⟩,
  ⟨3493863,3786359⟩,
  ⟨3493828,3786328⟩,
  ⟨3493793,3786297⟩,
  ⟨3493758,3786266⟩,
  ⟨3493724,3786236⟩,
  ⟨3493689,3786205⟩,
  ⟨3493654,3786174⟩,
  ⟨3493619,3786144⟩,
  ⟨3493584,3786113⟩,
  ⟨3493550,3786082⟩,
  ⟨3493515,3786051⟩,
  ⟨3493480,3786021⟩,
  ⟨3493445,3785990⟩,
  ⟨3493411,3785959⟩,
  ⟨3493376,3785928⟩,
  ⟨3493341,3785898⟩,
  ⟨3493306,3785867⟩
]

theorem screenB564600Block16160_16192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16160 screenB564600Boundary16192 screenB564600Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16160 screenB564600Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16192_16224 : List CellEndpoint := [
  ⟨3493272,3785836⟩,
  ⟨3493237,3785806⟩,
  ⟨3493202,3785775⟩,
  ⟨3493167,3785744⟩,
  ⟨3493133,3785714⟩,
  ⟨3493098,3785683⟩,
  ⟨3493063,3785652⟩,
  ⟨3493028,3785621⟩,
  ⟨3492994,3785591⟩,
  ⟨3492959,3785560⟩,
  ⟨3492924,3785529⟩,
  ⟨3492889,3785499⟩,
  ⟨3492855,3785468⟩,
  ⟨3492820,3785437⟩,
  ⟨3492785,3785407⟩,
  ⟨3492751,3785376⟩,
  ⟨3492716,3785345⟩,
  ⟨3492681,3785314⟩,
  ⟨3492646,3785284⟩,
  ⟨3492612,3785253⟩,
  ⟨3492577,3785222⟩,
  ⟨3492542,3785192⟩,
  ⟨3492508,3785161⟩,
  ⟨3492473,3785130⟩,
  ⟨3492438,3785100⟩,
  ⟨3492403,3785069⟩,
  ⟨3492369,3785038⟩,
  ⟨3492334,3785008⟩,
  ⟨3492299,3784977⟩,
  ⟨3492265,3784946⟩,
  ⟨3492230,3784916⟩,
  ⟨3492195,3784885⟩
]

theorem screenB564600Block16192_16224 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16192 screenB564600Boundary16224 screenB564600Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16192 screenB564600Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16224_16256 : List CellEndpoint := [
  ⟨3492160,3784854⟩,
  ⟨3492126,3784824⟩,
  ⟨3492091,3784793⟩,
  ⟨3492056,3784762⟩,
  ⟨3492022,3784732⟩,
  ⟨3491987,3784701⟩,
  ⟨3491952,3784671⟩,
  ⟨3491918,3784640⟩,
  ⟨3491883,3784609⟩,
  ⟨3491848,3784579⟩,
  ⟨3491814,3784548⟩,
  ⟨3491779,3784517⟩,
  ⟨3491744,3784487⟩,
  ⟨3491710,3784456⟩,
  ⟨3491675,3784425⟩,
  ⟨3491640,3784395⟩,
  ⟨3491606,3784364⟩,
  ⟨3491571,3784333⟩,
  ⟨3491536,3784303⟩,
  ⟨3491502,3784272⟩,
  ⟨3491467,3784242⟩,
  ⟨3491432,3784211⟩,
  ⟨3491398,3784180⟩,
  ⟨3491363,3784150⟩,
  ⟨3491328,3784119⟩,
  ⟨3491294,3784088⟩,
  ⟨3491259,3784058⟩,
  ⟨3491224,3784027⟩,
  ⟨3491190,3783997⟩,
  ⟨3491155,3783966⟩,
  ⟨3491120,3783935⟩,
  ⟨3491086,3783905⟩
]

theorem screenB564600Block16224_16256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16224 screenB564600Boundary16256 screenB564600Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16224 screenB564600Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16256_16288 : List CellEndpoint := [
  ⟨3491051,3783874⟩,
  ⟨3491016,3783844⟩,
  ⟨3490982,3783813⟩,
  ⟨3490947,3783782⟩,
  ⟨3490912,3783752⟩,
  ⟨3490878,3783721⟩,
  ⟨3490843,3783691⟩,
  ⟨3490809,3783660⟩,
  ⟨3490774,3783629⟩,
  ⟨3490739,3783599⟩,
  ⟨3490705,3783568⟩,
  ⟨3490670,3783538⟩,
  ⟨3490635,3783507⟩,
  ⟨3490601,3783477⟩,
  ⟨3490566,3783446⟩,
  ⟨3490532,3783415⟩,
  ⟨3490497,3783385⟩,
  ⟨3490462,3783354⟩,
  ⟨3490428,3783324⟩,
  ⟨3490393,3783293⟩,
  ⟨3490358,3783262⟩,
  ⟨3490324,3783232⟩,
  ⟨3490289,3783201⟩,
  ⟨3490255,3783171⟩,
  ⟨3490220,3783140⟩,
  ⟨3490185,3783110⟩,
  ⟨3490151,3783079⟩,
  ⟨3490116,3783048⟩,
  ⟨3490082,3783018⟩,
  ⟨3490047,3782987⟩,
  ⟨3490012,3782957⟩,
  ⟨3489978,3782926⟩
]

theorem screenB564600Block16256_16288 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16256 screenB564600Boundary16288 screenB564600Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16256 screenB564600Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16288_16320 : List CellEndpoint := [
  ⟨3489943,3782896⟩,
  ⟨3489909,3782865⟩,
  ⟨3489874,3782835⟩,
  ⟨3489840,3782804⟩,
  ⟨3489805,3782774⟩,
  ⟨3489770,3782743⟩,
  ⟨3489736,3782712⟩,
  ⟨3489701,3782682⟩,
  ⟨3489667,3782651⟩,
  ⟨3489632,3782621⟩,
  ⟨3489597,3782590⟩,
  ⟨3489563,3782560⟩,
  ⟨3489528,3782529⟩,
  ⟨3489494,3782499⟩,
  ⟨3489459,3782468⟩,
  ⟨3489425,3782438⟩,
  ⟨3489390,3782407⟩,
  ⟨3489356,3782377⟩,
  ⟨3489321,3782346⟩,
  ⟨3489286,3782316⟩,
  ⟨3489252,3782285⟩,
  ⟨3489217,3782254⟩,
  ⟨3489183,3782224⟩,
  ⟨3489148,3782193⟩,
  ⟨3489114,3782163⟩,
  ⟨3489079,3782132⟩,
  ⟨3489045,3782102⟩,
  ⟨3489010,3782071⟩,
  ⟨3488975,3782041⟩,
  ⟨3488941,3782010⟩,
  ⟨3488906,3781980⟩,
  ⟨3488872,3781949⟩
]

theorem screenB564600Block16288_16320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16288 screenB564600Boundary16320 screenB564600Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16288 screenB564600Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16320_16352 : List CellEndpoint := [
  ⟨3488837,3781919⟩,
  ⟨3488803,3781888⟩,
  ⟨3488768,3781858⟩,
  ⟨3488734,3781827⟩,
  ⟨3488699,3781797⟩,
  ⟨3488665,3781766⟩,
  ⟨3488630,3781736⟩,
  ⟨3488596,3781705⟩,
  ⟨3488561,3781675⟩,
  ⟨3488526,3781644⟩,
  ⟨3488492,3781614⟩,
  ⟨3488457,3781584⟩,
  ⟨3488423,3781553⟩,
  ⟨3488388,3781523⟩,
  ⟨3488354,3781492⟩,
  ⟨3488319,3781462⟩,
  ⟨3488285,3781431⟩,
  ⟨3488250,3781401⟩,
  ⟨3488216,3781370⟩,
  ⟨3488181,3781340⟩,
  ⟨3488147,3781309⟩,
  ⟨3488112,3781279⟩,
  ⟨3488078,3781248⟩,
  ⟨3488043,3781218⟩,
  ⟨3488009,3781187⟩,
  ⟨3487974,3781157⟩,
  ⟨3487940,3781126⟩,
  ⟨3487905,3781096⟩,
  ⟨3487871,3781066⟩,
  ⟨3487836,3781035⟩,
  ⟨3487802,3781005⟩,
  ⟨3487767,3780974⟩
]

theorem screenB564600Block16320_16352 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16320 screenB564600Boundary16352 screenB564600Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16320 screenB564600Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows16352_16384 : List CellEndpoint := [
  ⟨3487733,3780944⟩,
  ⟨3487698,3780913⟩,
  ⟨3487664,3780883⟩,
  ⟨3487629,3780852⟩,
  ⟨3487595,3780822⟩,
  ⟨3487560,3780792⟩,
  ⟨3487526,3780761⟩,
  ⟨3487491,3780731⟩,
  ⟨3487457,3780700⟩,
  ⟨3487422,3780670⟩,
  ⟨3487388,3780639⟩,
  ⟨3487353,3780609⟩,
  ⟨3487319,3780579⟩,
  ⟨3487285,3780548⟩,
  ⟨3487250,3780518⟩,
  ⟨3487216,3780487⟩,
  ⟨3487181,3780457⟩,
  ⟨3487147,3780426⟩,
  ⟨3487112,3780396⟩,
  ⟨3487078,3780366⟩,
  ⟨3487043,3780335⟩,
  ⟨3487009,3780305⟩,
  ⟨3486974,3780274⟩,
  ⟨3486940,3780244⟩,
  ⟨3486905,3780214⟩,
  ⟨3486871,3780183⟩,
  ⟨3486837,3780153⟩,
  ⟨3486802,3780122⟩,
  ⟨3486768,3780092⟩,
  ⟨3486733,3780062⟩,
  ⟨3486699,3780031⟩,
  ⟨3486664,3780001⟩
]

theorem screenB564600Block16352_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16352 screenB564600Boundary16384 screenB564600Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 16352 screenB564600Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows15360_15424 : List CellEndpoint := screenB564600Rows15360_15392++screenB564600Rows15392_15424
theorem screenB564600Block15360_15424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary15424 screenB564600Rows15360_15424 :=
  screenB564600Block15360_15392.append screenB564600Block15392_15424

def screenB564600Rows15424_15488 : List CellEndpoint := screenB564600Rows15424_15456++screenB564600Rows15456_15488
theorem screenB564600Block15424_15488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15424 screenB564600Boundary15488 screenB564600Rows15424_15488 :=
  screenB564600Block15424_15456.append screenB564600Block15456_15488

def screenB564600Rows15360_15488 : List CellEndpoint := screenB564600Rows15360_15424++screenB564600Rows15424_15488
theorem screenB564600Block15360_15488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary15488 screenB564600Rows15360_15488 :=
  screenB564600Block15360_15424.append screenB564600Block15424_15488

def screenB564600Rows15488_15552 : List CellEndpoint := screenB564600Rows15488_15520++screenB564600Rows15520_15552
theorem screenB564600Block15488_15552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15488 screenB564600Boundary15552 screenB564600Rows15488_15552 :=
  screenB564600Block15488_15520.append screenB564600Block15520_15552

def screenB564600Rows15552_15616 : List CellEndpoint := screenB564600Rows15552_15584++screenB564600Rows15584_15616
theorem screenB564600Block15552_15616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15552 screenB564600Boundary15616 screenB564600Rows15552_15616 :=
  screenB564600Block15552_15584.append screenB564600Block15584_15616

def screenB564600Rows15488_15616 : List CellEndpoint := screenB564600Rows15488_15552++screenB564600Rows15552_15616
theorem screenB564600Block15488_15616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15488 screenB564600Boundary15616 screenB564600Rows15488_15616 :=
  screenB564600Block15488_15552.append screenB564600Block15552_15616

def screenB564600Rows15360_15616 : List CellEndpoint := screenB564600Rows15360_15488++screenB564600Rows15488_15616
theorem screenB564600Block15360_15616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary15616 screenB564600Rows15360_15616 :=
  screenB564600Block15360_15488.append screenB564600Block15488_15616

def screenB564600Rows15616_15680 : List CellEndpoint := screenB564600Rows15616_15648++screenB564600Rows15648_15680
theorem screenB564600Block15616_15680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15616 screenB564600Boundary15680 screenB564600Rows15616_15680 :=
  screenB564600Block15616_15648.append screenB564600Block15648_15680

def screenB564600Rows15680_15744 : List CellEndpoint := screenB564600Rows15680_15712++screenB564600Rows15712_15744
theorem screenB564600Block15680_15744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15680 screenB564600Boundary15744 screenB564600Rows15680_15744 :=
  screenB564600Block15680_15712.append screenB564600Block15712_15744

def screenB564600Rows15616_15744 : List CellEndpoint := screenB564600Rows15616_15680++screenB564600Rows15680_15744
theorem screenB564600Block15616_15744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15616 screenB564600Boundary15744 screenB564600Rows15616_15744 :=
  screenB564600Block15616_15680.append screenB564600Block15680_15744

def screenB564600Rows15744_15808 : List CellEndpoint := screenB564600Rows15744_15776++screenB564600Rows15776_15808
theorem screenB564600Block15744_15808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15744 screenB564600Boundary15808 screenB564600Rows15744_15808 :=
  screenB564600Block15744_15776.append screenB564600Block15776_15808

def screenB564600Rows15808_15872 : List CellEndpoint := screenB564600Rows15808_15840++screenB564600Rows15840_15872
theorem screenB564600Block15808_15872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15808 screenB564600Boundary15872 screenB564600Rows15808_15872 :=
  screenB564600Block15808_15840.append screenB564600Block15840_15872

def screenB564600Rows15744_15872 : List CellEndpoint := screenB564600Rows15744_15808++screenB564600Rows15808_15872
theorem screenB564600Block15744_15872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15744 screenB564600Boundary15872 screenB564600Rows15744_15872 :=
  screenB564600Block15744_15808.append screenB564600Block15808_15872

def screenB564600Rows15616_15872 : List CellEndpoint := screenB564600Rows15616_15744++screenB564600Rows15744_15872
theorem screenB564600Block15616_15872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15616 screenB564600Boundary15872 screenB564600Rows15616_15872 :=
  screenB564600Block15616_15744.append screenB564600Block15744_15872

def screenB564600Rows15360_15872 : List CellEndpoint := screenB564600Rows15360_15616++screenB564600Rows15616_15872
theorem screenB564600Block15360_15872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary15872 screenB564600Rows15360_15872 :=
  screenB564600Block15360_15616.append screenB564600Block15616_15872

def screenB564600Rows15872_15936 : List CellEndpoint := screenB564600Rows15872_15904++screenB564600Rows15904_15936
theorem screenB564600Block15872_15936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15872 screenB564600Boundary15936 screenB564600Rows15872_15936 :=
  screenB564600Block15872_15904.append screenB564600Block15904_15936

def screenB564600Rows15936_16000 : List CellEndpoint := screenB564600Rows15936_15968++screenB564600Rows15968_16000
theorem screenB564600Block15936_16000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15936 screenB564600Boundary16000 screenB564600Rows15936_16000 :=
  screenB564600Block15936_15968.append screenB564600Block15968_16000

def screenB564600Rows15872_16000 : List CellEndpoint := screenB564600Rows15872_15936++screenB564600Rows15936_16000
theorem screenB564600Block15872_16000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15872 screenB564600Boundary16000 screenB564600Rows15872_16000 :=
  screenB564600Block15872_15936.append screenB564600Block15936_16000

def screenB564600Rows16000_16064 : List CellEndpoint := screenB564600Rows16000_16032++screenB564600Rows16032_16064
theorem screenB564600Block16000_16064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16000 screenB564600Boundary16064 screenB564600Rows16000_16064 :=
  screenB564600Block16000_16032.append screenB564600Block16032_16064

def screenB564600Rows16064_16128 : List CellEndpoint := screenB564600Rows16064_16096++screenB564600Rows16096_16128
theorem screenB564600Block16064_16128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16064 screenB564600Boundary16128 screenB564600Rows16064_16128 :=
  screenB564600Block16064_16096.append screenB564600Block16096_16128

def screenB564600Rows16000_16128 : List CellEndpoint := screenB564600Rows16000_16064++screenB564600Rows16064_16128
theorem screenB564600Block16000_16128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16000 screenB564600Boundary16128 screenB564600Rows16000_16128 :=
  screenB564600Block16000_16064.append screenB564600Block16064_16128

def screenB564600Rows15872_16128 : List CellEndpoint := screenB564600Rows15872_16000++screenB564600Rows16000_16128
theorem screenB564600Block15872_16128 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15872 screenB564600Boundary16128 screenB564600Rows15872_16128 :=
  screenB564600Block15872_16000.append screenB564600Block16000_16128

def screenB564600Rows16128_16192 : List CellEndpoint := screenB564600Rows16128_16160++screenB564600Rows16160_16192
theorem screenB564600Block16128_16192 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16128 screenB564600Boundary16192 screenB564600Rows16128_16192 :=
  screenB564600Block16128_16160.append screenB564600Block16160_16192

def screenB564600Rows16192_16256 : List CellEndpoint := screenB564600Rows16192_16224++screenB564600Rows16224_16256
theorem screenB564600Block16192_16256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16192 screenB564600Boundary16256 screenB564600Rows16192_16256 :=
  screenB564600Block16192_16224.append screenB564600Block16224_16256

def screenB564600Rows16128_16256 : List CellEndpoint := screenB564600Rows16128_16192++screenB564600Rows16192_16256
theorem screenB564600Block16128_16256 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16128 screenB564600Boundary16256 screenB564600Rows16128_16256 :=
  screenB564600Block16128_16192.append screenB564600Block16192_16256

def screenB564600Rows16256_16320 : List CellEndpoint := screenB564600Rows16256_16288++screenB564600Rows16288_16320
theorem screenB564600Block16256_16320 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16256 screenB564600Boundary16320 screenB564600Rows16256_16320 :=
  screenB564600Block16256_16288.append screenB564600Block16288_16320

def screenB564600Rows16320_16384 : List CellEndpoint := screenB564600Rows16320_16352++screenB564600Rows16352_16384
theorem screenB564600Block16320_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16320 screenB564600Boundary16384 screenB564600Rows16320_16384 :=
  screenB564600Block16320_16352.append screenB564600Block16352_16384

def screenB564600Rows16256_16384 : List CellEndpoint := screenB564600Rows16256_16320++screenB564600Rows16320_16384
theorem screenB564600Block16256_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16256 screenB564600Boundary16384 screenB564600Rows16256_16384 :=
  screenB564600Block16256_16320.append screenB564600Block16320_16384

def screenB564600Rows16128_16384 : List CellEndpoint := screenB564600Rows16128_16256++screenB564600Rows16256_16384
theorem screenB564600Block16128_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary16128 screenB564600Boundary16384 screenB564600Rows16128_16384 :=
  screenB564600Block16128_16256.append screenB564600Block16256_16384

def screenB564600Rows15872_16384 : List CellEndpoint := screenB564600Rows15872_16128++screenB564600Rows16128_16384
theorem screenB564600Block15872_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15872 screenB564600Boundary16384 screenB564600Rows15872_16384 :=
  screenB564600Block15872_16128.append screenB564600Block16128_16384

def screenB564600Rows15360_16384 : List CellEndpoint := screenB564600Rows15360_15872++screenB564600Rows15872_16384
theorem screenB564600Block15360_16384 : GridCertificateBlock screenB564600Parameters screenB564600Boundary15360 screenB564600Boundary16384 screenB564600Rows15360_16384 :=
  screenB564600Block15360_15872.append screenB564600Block15872_16384

end V8.RealModel.ScreenGrid
