import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows15360_15392 : List CellEndpoint := [
  ⟨3536243,3823977⟩,
  ⟨3536207,3823944⟩,
  ⟨3536171,3823912⟩,
  ⟨3536135,3823880⟩,
  ⟨3536099,3823848⟩,
  ⟨3536063,3823816⟩,
  ⟨3536027,3823784⟩,
  ⟨3535991,3823752⟩,
  ⟨3535955,3823720⟩,
  ⟨3535919,3823688⟩,
  ⟨3535883,3823656⟩,
  ⟨3535847,3823624⟩,
  ⟨3535811,3823592⟩,
  ⟨3535775,3823560⟩,
  ⟨3535739,3823527⟩,
  ⟨3535704,3823495⟩,
  ⟨3535668,3823463⟩,
  ⟨3535632,3823431⟩,
  ⟨3535596,3823399⟩,
  ⟨3535560,3823367⟩,
  ⟨3535524,3823335⟩,
  ⟨3535488,3823303⟩,
  ⟨3535452,3823271⟩,
  ⟨3535416,3823239⟩,
  ⟨3535380,3823207⟩,
  ⟨3535344,3823175⟩,
  ⟨3535308,3823143⟩,
  ⟨3535272,3823111⟩,
  ⟨3535236,3823079⟩,
  ⟨3535200,3823047⟩,
  ⟨3535164,3823015⟩,
  ⟨3535128,3822983⟩
]

theorem screenB592400Block15360_15392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary15392 screenB592400Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15360 screenB592400Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15392_15424 : List CellEndpoint := [
  ⟨3535092,3822951⟩,
  ⟨3535056,3822919⟩,
  ⟨3535020,3822887⟩,
  ⟨3534985,3822855⟩,
  ⟨3534949,3822823⟩,
  ⟨3534913,3822791⟩,
  ⟨3534877,3822759⟩,
  ⟨3534841,3822727⟩,
  ⟨3534805,3822695⟩,
  ⟨3534769,3822663⟩,
  ⟨3534733,3822631⟩,
  ⟨3534697,3822599⟩,
  ⟨3534661,3822566⟩,
  ⟨3534625,3822534⟩,
  ⟨3534589,3822502⟩,
  ⟨3534553,3822470⟩,
  ⟨3534517,3822438⟩,
  ⟨3534482,3822406⟩,
  ⟨3534446,3822374⟩,
  ⟨3534410,3822343⟩,
  ⟨3534374,3822311⟩,
  ⟨3534338,3822279⟩,
  ⟨3534302,3822247⟩,
  ⟨3534266,3822215⟩,
  ⟨3534230,3822183⟩,
  ⟨3534194,3822151⟩,
  ⟨3534158,3822119⟩,
  ⟨3534123,3822087⟩,
  ⟨3534087,3822055⟩,
  ⟨3534051,3822023⟩,
  ⟨3534015,3821991⟩,
  ⟨3533979,3821959⟩
]

theorem screenB592400Block15392_15424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15392 screenB592400Boundary15424 screenB592400Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15392 screenB592400Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15424_15456 : List CellEndpoint := [
  ⟨3533943,3821927⟩,
  ⟨3533907,3821895⟩,
  ⟨3533871,3821863⟩,
  ⟨3533835,3821831⟩,
  ⟨3533800,3821799⟩,
  ⟨3533764,3821767⟩,
  ⟨3533728,3821735⟩,
  ⟨3533692,3821703⟩,
  ⟨3533656,3821671⟩,
  ⟨3533620,3821639⟩,
  ⟨3533584,3821607⟩,
  ⟨3533549,3821575⟩,
  ⟨3533513,3821543⟩,
  ⟨3533477,3821511⟩,
  ⟨3533441,3821479⟩,
  ⟨3533405,3821447⟩,
  ⟨3533369,3821416⟩,
  ⟨3533333,3821384⟩,
  ⟨3533298,3821352⟩,
  ⟨3533262,3821320⟩,
  ⟨3533226,3821288⟩,
  ⟨3533190,3821256⟩,
  ⟨3533154,3821224⟩,
  ⟨3533118,3821192⟩,
  ⟨3533082,3821160⟩,
  ⟨3533047,3821128⟩,
  ⟨3533011,3821096⟩,
  ⟨3532975,3821064⟩,
  ⟨3532939,3821032⟩,
  ⟨3532903,3821000⟩,
  ⟨3532867,3820969⟩,
  ⟨3532832,3820937⟩
]

theorem screenB592400Block15424_15456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15424 screenB592400Boundary15456 screenB592400Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15424 screenB592400Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15456_15488 : List CellEndpoint := [
  ⟨3532796,3820905⟩,
  ⟨3532760,3820873⟩,
  ⟨3532724,3820841⟩,
  ⟨3532688,3820809⟩,
  ⟨3532652,3820777⟩,
  ⟨3532617,3820745⟩,
  ⟨3532581,3820713⟩,
  ⟨3532545,3820681⟩,
  ⟨3532509,3820649⟩,
  ⟨3532473,3820618⟩,
  ⟨3532438,3820586⟩,
  ⟨3532402,3820554⟩,
  ⟨3532366,3820522⟩,
  ⟨3532330,3820490⟩,
  ⟨3532294,3820458⟩,
  ⟨3532259,3820426⟩,
  ⟨3532223,3820394⟩,
  ⟨3532187,3820363⟩,
  ⟨3532151,3820331⟩,
  ⟨3532115,3820299⟩,
  ⟨3532080,3820267⟩,
  ⟨3532044,3820235⟩,
  ⟨3532008,3820203⟩,
  ⟨3531972,3820171⟩,
  ⟨3531937,3820139⟩,
  ⟨3531901,3820108⟩,
  ⟨3531865,3820076⟩,
  ⟨3531829,3820044⟩,
  ⟨3531793,3820012⟩,
  ⟨3531758,3819980⟩,
  ⟨3531722,3819948⟩,
  ⟨3531686,3819916⟩
]

theorem screenB592400Block15456_15488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15456 screenB592400Boundary15488 screenB592400Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15456 screenB592400Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15488_15520 : List CellEndpoint := [
  ⟨3531650,3819885⟩,
  ⟨3531615,3819853⟩,
  ⟨3531579,3819821⟩,
  ⟨3531543,3819789⟩,
  ⟨3531507,3819757⟩,
  ⟨3531472,3819725⟩,
  ⟨3531436,3819693⟩,
  ⟨3531400,3819662⟩,
  ⟨3531364,3819630⟩,
  ⟨3531329,3819598⟩,
  ⟨3531293,3819566⟩,
  ⟨3531257,3819534⟩,
  ⟨3531221,3819502⟩,
  ⟨3531186,3819471⟩,
  ⟨3531150,3819439⟩,
  ⟨3531114,3819407⟩,
  ⟨3531078,3819375⟩,
  ⟨3531043,3819343⟩,
  ⟨3531007,3819311⟩,
  ⟨3530971,3819280⟩,
  ⟨3530935,3819248⟩,
  ⟨3530900,3819216⟩,
  ⟨3530864,3819184⟩,
  ⟨3530828,3819152⟩,
  ⟨3530793,3819121⟩,
  ⟨3530757,3819089⟩,
  ⟨3530721,3819057⟩,
  ⟨3530685,3819025⟩,
  ⟨3530650,3818993⟩,
  ⟨3530614,3818962⟩,
  ⟨3530578,3818930⟩,
  ⟨3530542,3818898⟩
]

theorem screenB592400Block15488_15520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15488 screenB592400Boundary15520 screenB592400Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15488 screenB592400Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15520_15552 : List CellEndpoint := [
  ⟨3530507,3818866⟩,
  ⟨3530471,3818834⟩,
  ⟨3530435,3818803⟩,
  ⟨3530400,3818771⟩,
  ⟨3530364,3818739⟩,
  ⟨3530328,3818707⟩,
  ⟨3530293,3818675⟩,
  ⟨3530257,3818644⟩,
  ⟨3530221,3818612⟩,
  ⟨3530185,3818580⟩,
  ⟨3530150,3818548⟩,
  ⟨3530114,3818517⟩,
  ⟨3530078,3818485⟩,
  ⟨3530043,3818453⟩,
  ⟨3530007,3818421⟩,
  ⟨3529971,3818390⟩,
  ⟨3529936,3818358⟩,
  ⟨3529900,3818326⟩,
  ⟨3529864,3818294⟩,
  ⟨3529829,3818262⟩,
  ⟨3529793,3818231⟩,
  ⟨3529757,3818199⟩,
  ⟨3529722,3818167⟩,
  ⟨3529686,3818135⟩,
  ⟨3529650,3818104⟩,
  ⟨3529615,3818072⟩,
  ⟨3529579,3818040⟩,
  ⟨3529543,3818008⟩,
  ⟨3529508,3817977⟩,
  ⟨3529472,3817945⟩,
  ⟨3529436,3817913⟩,
  ⟨3529401,3817881⟩
]

theorem screenB592400Block15520_15552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15520 screenB592400Boundary15552 screenB592400Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15520 screenB592400Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15552_15584 : List CellEndpoint := [
  ⟨3529365,3817850⟩,
  ⟨3529329,3817818⟩,
  ⟨3529294,3817786⟩,
  ⟨3529258,3817755⟩,
  ⟨3529222,3817723⟩,
  ⟨3529187,3817691⟩,
  ⟨3529151,3817659⟩,
  ⟨3529116,3817628⟩,
  ⟨3529080,3817596⟩,
  ⟨3529044,3817564⟩,
  ⟨3529009,3817532⟩,
  ⟨3528973,3817501⟩,
  ⟨3528937,3817469⟩,
  ⟨3528902,3817437⟩,
  ⟨3528866,3817406⟩,
  ⟨3528830,3817374⟩,
  ⟨3528795,3817342⟩,
  ⟨3528759,3817311⟩,
  ⟨3528724,3817279⟩,
  ⟨3528688,3817247⟩,
  ⟨3528652,3817215⟩,
  ⟨3528617,3817184⟩,
  ⟨3528581,3817152⟩,
  ⟨3528546,3817120⟩,
  ⟨3528510,3817089⟩,
  ⟨3528474,3817057⟩,
  ⟨3528439,3817025⟩,
  ⟨3528403,3816994⟩,
  ⟨3528367,3816962⟩,
  ⟨3528332,3816930⟩,
  ⟨3528296,3816898⟩,
  ⟨3528261,3816867⟩
]

theorem screenB592400Block15552_15584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15552 screenB592400Boundary15584 screenB592400Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15552 screenB592400Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15584_15616 : List CellEndpoint := [
  ⟨3528225,3816835⟩,
  ⟨3528189,3816803⟩,
  ⟨3528154,3816772⟩,
  ⟨3528118,3816740⟩,
  ⟨3528083,3816708⟩,
  ⟨3528047,3816677⟩,
  ⟨3528012,3816645⟩,
  ⟨3527976,3816613⟩,
  ⟨3527940,3816582⟩,
  ⟨3527905,3816550⟩,
  ⟨3527869,3816518⟩,
  ⟨3527834,3816487⟩,
  ⟨3527798,3816455⟩,
  ⟨3527762,3816423⟩,
  ⟨3527727,3816392⟩,
  ⟨3527691,3816360⟩,
  ⟨3527656,3816329⟩,
  ⟨3527620,3816297⟩,
  ⟨3527585,3816265⟩,
  ⟨3527549,3816234⟩,
  ⟨3527514,3816202⟩,
  ⟨3527478,3816170⟩,
  ⟨3527442,3816139⟩,
  ⟨3527407,3816107⟩,
  ⟨3527371,3816075⟩,
  ⟨3527336,3816044⟩,
  ⟨3527300,3816012⟩,
  ⟨3527265,3815980⟩,
  ⟨3527229,3815949⟩,
  ⟨3527194,3815917⟩,
  ⟨3527158,3815886⟩,
  ⟨3527122,3815854⟩
]

theorem screenB592400Block15584_15616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15584 screenB592400Boundary15616 screenB592400Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15584 screenB592400Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15616_15648 : List CellEndpoint := [
  ⟨3527087,3815822⟩,
  ⟨3527051,3815791⟩,
  ⟨3527016,3815759⟩,
  ⟨3526980,3815728⟩,
  ⟨3526945,3815696⟩,
  ⟨3526909,3815664⟩,
  ⟨3526874,3815633⟩,
  ⟨3526838,3815601⟩,
  ⟨3526803,3815569⟩,
  ⟨3526767,3815538⟩,
  ⟨3526732,3815506⟩,
  ⟨3526696,3815475⟩,
  ⟨3526661,3815443⟩,
  ⟨3526625,3815411⟩,
  ⟨3526590,3815380⟩,
  ⟨3526554,3815348⟩,
  ⟨3526519,3815317⟩,
  ⟨3526483,3815285⟩,
  ⟨3526448,3815253⟩,
  ⟨3526412,3815222⟩,
  ⟨3526377,3815190⟩,
  ⟨3526341,3815159⟩,
  ⟨3526306,3815127⟩,
  ⟨3526270,3815096⟩,
  ⟨3526235,3815064⟩,
  ⟨3526199,3815032⟩,
  ⟨3526164,3815001⟩,
  ⟨3526128,3814969⟩,
  ⟨3526093,3814938⟩,
  ⟨3526057,3814906⟩,
  ⟨3526022,3814875⟩,
  ⟨3525986,3814843⟩
]

theorem screenB592400Block15616_15648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15616 screenB592400Boundary15648 screenB592400Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15616 screenB592400Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15648_15680 : List CellEndpoint := [
  ⟨3525951,3814811⟩,
  ⟨3525915,3814780⟩,
  ⟨3525880,3814748⟩,
  ⟨3525844,3814717⟩,
  ⟨3525809,3814685⟩,
  ⟨3525773,3814654⟩,
  ⟨3525738,3814622⟩,
  ⟨3525702,3814591⟩,
  ⟨3525667,3814559⟩,
  ⟨3525631,3814527⟩,
  ⟨3525596,3814496⟩,
  ⟨3525560,3814464⟩,
  ⟨3525525,3814433⟩,
  ⟨3525490,3814401⟩,
  ⟨3525454,3814370⟩,
  ⟨3525419,3814338⟩,
  ⟨3525383,3814307⟩,
  ⟨3525348,3814275⟩,
  ⟨3525312,3814244⟩,
  ⟨3525277,3814212⟩,
  ⟨3525241,3814181⟩,
  ⟨3525206,3814149⟩,
  ⟨3525170,3814117⟩,
  ⟨3525135,3814086⟩,
  ⟨3525100,3814054⟩,
  ⟨3525064,3814023⟩,
  ⟨3525029,3813991⟩,
  ⟨3524993,3813960⟩,
  ⟨3524958,3813928⟩,
  ⟨3524922,3813897⟩,
  ⟨3524887,3813865⟩,
  ⟨3524852,3813834⟩
]

theorem screenB592400Block15648_15680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15648 screenB592400Boundary15680 screenB592400Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15648 screenB592400Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15680_15712 : List CellEndpoint := [
  ⟨3524816,3813802⟩,
  ⟨3524781,3813771⟩,
  ⟨3524745,3813739⟩,
  ⟨3524710,3813708⟩,
  ⟨3524674,3813676⟩,
  ⟨3524639,3813645⟩,
  ⟨3524604,3813613⟩,
  ⟨3524568,3813582⟩,
  ⟨3524533,3813550⟩,
  ⟨3524497,3813519⟩,
  ⟨3524462,3813487⟩,
  ⟨3524427,3813456⟩,
  ⟨3524391,3813424⟩,
  ⟨3524356,3813393⟩,
  ⟨3524320,3813361⟩,
  ⟨3524285,3813330⟩,
  ⟨3524250,3813298⟩,
  ⟨3524214,3813267⟩,
  ⟨3524179,3813235⟩,
  ⟨3524143,3813204⟩,
  ⟨3524108,3813173⟩,
  ⟨3524073,3813141⟩,
  ⟨3524037,3813110⟩,
  ⟨3524002,3813078⟩,
  ⟨3523966,3813047⟩,
  ⟨3523931,3813015⟩,
  ⟨3523896,3812984⟩,
  ⟨3523860,3812952⟩,
  ⟨3523825,3812921⟩,
  ⟨3523789,3812889⟩,
  ⟨3523754,3812858⟩,
  ⟨3523719,3812826⟩
]

theorem screenB592400Block15680_15712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15680 screenB592400Boundary15712 screenB592400Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15680 screenB592400Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15712_15744 : List CellEndpoint := [
  ⟨3523683,3812795⟩,
  ⟨3523648,3812764⟩,
  ⟨3523613,3812732⟩,
  ⟨3523577,3812701⟩,
  ⟨3523542,3812669⟩,
  ⟨3523507,3812638⟩,
  ⟨3523471,3812606⟩,
  ⟨3523436,3812575⟩,
  ⟨3523400,3812543⟩,
  ⟨3523365,3812512⟩,
  ⟨3523330,3812481⟩,
  ⟨3523294,3812449⟩,
  ⟨3523259,3812418⟩,
  ⟨3523224,3812386⟩,
  ⟨3523188,3812355⟩,
  ⟨3523153,3812323⟩,
  ⟨3523118,3812292⟩,
  ⟨3523082,3812261⟩,
  ⟨3523047,3812229⟩,
  ⟨3523012,3812198⟩,
  ⟨3522976,3812166⟩,
  ⟨3522941,3812135⟩,
  ⟨3522906,3812104⟩,
  ⟨3522870,3812072⟩,
  ⟨3522835,3812041⟩,
  ⟨3522800,3812009⟩,
  ⟨3522764,3811978⟩,
  ⟨3522729,3811947⟩,
  ⟨3522694,3811915⟩,
  ⟨3522658,3811884⟩,
  ⟨3522623,3811852⟩,
  ⟨3522588,3811821⟩
]

theorem screenB592400Block15712_15744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15712 screenB592400Boundary15744 screenB592400Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15712 screenB592400Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15744_15776 : List CellEndpoint := [
  ⟨3522552,3811790⟩,
  ⟨3522517,3811758⟩,
  ⟨3522482,3811727⟩,
  ⟨3522446,3811695⟩,
  ⟨3522411,3811664⟩,
  ⟨3522376,3811633⟩,
  ⟨3522341,3811601⟩,
  ⟨3522305,3811570⟩,
  ⟨3522270,3811538⟩,
  ⟨3522235,3811507⟩,
  ⟨3522199,3811476⟩,
  ⟨3522164,3811444⟩,
  ⟨3522129,3811413⟩,
  ⟨3522093,3811382⟩,
  ⟨3522058,3811350⟩,
  ⟨3522023,3811319⟩,
  ⟨3521988,3811287⟩,
  ⟨3521952,3811256⟩,
  ⟨3521917,3811225⟩,
  ⟨3521882,3811193⟩,
  ⟨3521846,3811162⟩,
  ⟨3521811,3811131⟩,
  ⟨3521776,3811099⟩,
  ⟨3521741,3811068⟩,
  ⟨3521705,3811037⟩,
  ⟨3521670,3811005⟩,
  ⟨3521635,3810974⟩,
  ⟨3521599,3810943⟩,
  ⟨3521564,3810911⟩,
  ⟨3521529,3810880⟩,
  ⟨3521494,3810849⟩,
  ⟨3521458,3810817⟩
]

theorem screenB592400Block15744_15776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15744 screenB592400Boundary15776 screenB592400Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15744 screenB592400Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15776_15808 : List CellEndpoint := [
  ⟨3521423,3810786⟩,
  ⟨3521388,3810755⟩,
  ⟨3521353,3810723⟩,
  ⟨3521317,3810692⟩,
  ⟨3521282,3810661⟩,
  ⟨3521247,3810629⟩,
  ⟨3521212,3810598⟩,
  ⟨3521176,3810567⟩,
  ⟨3521141,3810535⟩,
  ⟨3521106,3810504⟩,
  ⟨3521071,3810473⟩,
  ⟨3521035,3810441⟩,
  ⟨3521000,3810410⟩,
  ⟨3520965,3810379⟩,
  ⟨3520930,3810347⟩,
  ⟨3520895,3810316⟩,
  ⟨3520859,3810285⟩,
  ⟨3520824,3810253⟩,
  ⟨3520789,3810222⟩,
  ⟨3520754,3810191⟩,
  ⟨3520718,3810159⟩,
  ⟨3520683,3810128⟩,
  ⟨3520648,3810097⟩,
  ⟨3520613,3810066⟩,
  ⟨3520577,3810034⟩,
  ⟨3520542,3810003⟩,
  ⟨3520507,3809972⟩,
  ⟨3520472,3809940⟩,
  ⟨3520437,3809909⟩,
  ⟨3520401,3809878⟩,
  ⟨3520366,3809847⟩,
  ⟨3520331,3809815⟩
]

theorem screenB592400Block15776_15808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15776 screenB592400Boundary15808 screenB592400Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15776 screenB592400Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15808_15840 : List CellEndpoint := [
  ⟨3520296,3809784⟩,
  ⟨3520261,3809753⟩,
  ⟨3520225,3809721⟩,
  ⟨3520190,3809690⟩,
  ⟨3520155,3809659⟩,
  ⟨3520120,3809628⟩,
  ⟨3520085,3809596⟩,
  ⟨3520049,3809565⟩,
  ⟨3520014,3809534⟩,
  ⟨3519979,3809503⟩,
  ⟨3519944,3809471⟩,
  ⟨3519909,3809440⟩,
  ⟨3519873,3809409⟩,
  ⟨3519838,3809377⟩,
  ⟨3519803,3809346⟩,
  ⟨3519768,3809315⟩,
  ⟨3519733,3809284⟩,
  ⟨3519698,3809252⟩,
  ⟨3519662,3809221⟩,
  ⟨3519627,3809190⟩,
  ⟨3519592,3809159⟩,
  ⟨3519557,3809127⟩,
  ⟨3519522,3809096⟩,
  ⟨3519487,3809065⟩,
  ⟨3519451,3809034⟩,
  ⟨3519416,3809002⟩,
  ⟨3519381,3808971⟩,
  ⟨3519346,3808940⟩,
  ⟨3519311,3808909⟩,
  ⟨3519276,3808878⟩,
  ⟨3519240,3808846⟩,
  ⟨3519205,3808815⟩
]

theorem screenB592400Block15808_15840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15808 screenB592400Boundary15840 screenB592400Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15808 screenB592400Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15840_15872 : List CellEndpoint := [
  ⟨3519170,3808784⟩,
  ⟨3519135,3808753⟩,
  ⟨3519100,3808721⟩,
  ⟨3519065,3808690⟩,
  ⟨3519030,3808659⟩,
  ⟨3518994,3808628⟩,
  ⟨3518959,3808597⟩,
  ⟨3518924,3808565⟩,
  ⟨3518889,3808534⟩,
  ⟨3518854,3808503⟩,
  ⟨3518819,3808472⟩,
  ⟨3518784,3808441⟩,
  ⟨3518749,3808409⟩,
  ⟨3518713,3808378⟩,
  ⟨3518678,3808347⟩,
  ⟨3518643,3808316⟩,
  ⟨3518608,3808285⟩,
  ⟨3518573,3808253⟩,
  ⟨3518538,3808222⟩,
  ⟨3518503,3808191⟩,
  ⟨3518468,3808160⟩,
  ⟨3518432,3808129⟩,
  ⟨3518397,3808097⟩,
  ⟨3518362,3808066⟩,
  ⟨3518327,3808035⟩,
  ⟨3518292,3808004⟩,
  ⟨3518257,3807973⟩,
  ⟨3518222,3807941⟩,
  ⟨3518187,3807910⟩,
  ⟨3518152,3807879⟩,
  ⟨3518117,3807848⟩,
  ⟨3518081,3807817⟩
]

theorem screenB592400Block15840_15872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15840 screenB592400Boundary15872 screenB592400Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15840 screenB592400Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15872_15904 : List CellEndpoint := [
  ⟨3518046,3807786⟩,
  ⟨3518011,3807754⟩,
  ⟨3517976,3807723⟩,
  ⟨3517941,3807692⟩,
  ⟨3517906,3807661⟩,
  ⟨3517871,3807630⟩,
  ⟨3517836,3807599⟩,
  ⟨3517801,3807567⟩,
  ⟨3517766,3807536⟩,
  ⟨3517731,3807505⟩,
  ⟨3517696,3807474⟩,
  ⟨3517660,3807443⟩,
  ⟨3517625,3807412⟩,
  ⟨3517590,3807381⟩,
  ⟨3517555,3807349⟩,
  ⟨3517520,3807318⟩,
  ⟨3517485,3807287⟩,
  ⟨3517450,3807256⟩,
  ⟨3517415,3807225⟩,
  ⟨3517380,3807194⟩,
  ⟨3517345,3807163⟩,
  ⟨3517310,3807131⟩,
  ⟨3517275,3807100⟩,
  ⟨3517240,3807069⟩,
  ⟨3517205,3807038⟩,
  ⟨3517170,3807007⟩,
  ⟨3517134,3806976⟩,
  ⟨3517099,3806945⟩,
  ⟨3517064,3806914⟩,
  ⟨3517029,3806882⟩,
  ⟨3516994,3806851⟩,
  ⟨3516959,3806820⟩
]

theorem screenB592400Block15872_15904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15872 screenB592400Boundary15904 screenB592400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15872 screenB592400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15904_15936 : List CellEndpoint := [
  ⟨3516924,3806789⟩,
  ⟨3516889,3806758⟩,
  ⟨3516854,3806727⟩,
  ⟨3516819,3806696⟩,
  ⟨3516784,3806665⟩,
  ⟨3516749,3806633⟩,
  ⟨3516714,3806602⟩,
  ⟨3516679,3806571⟩,
  ⟨3516644,3806540⟩,
  ⟨3516609,3806509⟩,
  ⟨3516574,3806478⟩,
  ⟨3516539,3806447⟩,
  ⟨3516504,3806416⟩,
  ⟨3516469,3806385⟩,
  ⟨3516434,3806354⟩,
  ⟨3516399,3806323⟩,
  ⟨3516364,3806291⟩,
  ⟨3516329,3806260⟩,
  ⟨3516294,3806229⟩,
  ⟨3516259,3806198⟩,
  ⟨3516224,3806167⟩,
  ⟨3516189,3806136⟩,
  ⟨3516154,3806105⟩,
  ⟨3516119,3806074⟩,
  ⟨3516084,3806043⟩,
  ⟨3516049,3806012⟩,
  ⟨3516014,3805981⟩,
  ⟨3515979,3805950⟩,
  ⟨3515944,3805919⟩,
  ⟨3515909,3805887⟩,
  ⟨3515874,3805856⟩,
  ⟨3515839,3805825⟩
]

theorem screenB592400Block15904_15936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15904 screenB592400Boundary15936 screenB592400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15904 screenB592400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15936_15968 : List CellEndpoint := [
  ⟨3515804,3805794⟩,
  ⟨3515769,3805763⟩,
  ⟨3515734,3805732⟩,
  ⟨3515699,3805701⟩,
  ⟨3515664,3805670⟩,
  ⟨3515629,3805639⟩,
  ⟨3515594,3805608⟩,
  ⟨3515559,3805577⟩,
  ⟨3515524,3805546⟩,
  ⟨3515489,3805515⟩,
  ⟨3515454,3805484⟩,
  ⟨3515419,3805453⟩,
  ⟨3515384,3805422⟩,
  ⟨3515349,3805391⟩,
  ⟨3515314,3805360⟩,
  ⟨3515279,3805329⟩,
  ⟨3515244,3805298⟩,
  ⟨3515209,3805267⟩,
  ⟨3515174,3805236⟩,
  ⟨3515139,3805204⟩,
  ⟨3515104,3805173⟩,
  ⟨3515069,3805142⟩,
  ⟨3515034,3805111⟩,
  ⟨3515000,3805080⟩,
  ⟨3514965,3805049⟩,
  ⟨3514930,3805018⟩,
  ⟨3514895,3804987⟩,
  ⟨3514860,3804956⟩,
  ⟨3514825,3804925⟩,
  ⟨3514790,3804894⟩,
  ⟨3514755,3804863⟩,
  ⟨3514720,3804832⟩
]

theorem screenB592400Block15936_15968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15936 screenB592400Boundary15968 screenB592400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15936 screenB592400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15968_16000 : List CellEndpoint := [
  ⟨3514685,3804801⟩,
  ⟨3514650,3804770⟩,
  ⟨3514615,3804739⟩,
  ⟨3514580,3804708⟩,
  ⟨3514545,3804677⟩,
  ⟨3514510,3804646⟩,
  ⟨3514476,3804615⟩,
  ⟨3514441,3804584⟩,
  ⟨3514406,3804553⟩,
  ⟨3514371,3804522⟩,
  ⟨3514336,3804491⟩,
  ⟨3514301,3804460⟩,
  ⟨3514266,3804429⟩,
  ⟨3514231,3804398⟩,
  ⟨3514196,3804367⟩,
  ⟨3514161,3804336⟩,
  ⟨3514126,3804305⟩,
  ⟨3514091,3804274⟩,
  ⟨3514057,3804244⟩,
  ⟨3514022,3804213⟩,
  ⟨3513987,3804182⟩,
  ⟨3513952,3804151⟩,
  ⟨3513917,3804120⟩,
  ⟨3513882,3804089⟩,
  ⟨3513847,3804058⟩,
  ⟨3513812,3804027⟩,
  ⟨3513777,3803996⟩,
  ⟨3513743,3803965⟩,
  ⟨3513708,3803934⟩,
  ⟨3513673,3803903⟩,
  ⟨3513638,3803872⟩,
  ⟨3513603,3803841⟩
]

theorem screenB592400Block15968_16000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15968 screenB592400Boundary16000 screenB592400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 15968 screenB592400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16000_16032 : List CellEndpoint := [
  ⟨3513568,3803810⟩,
  ⟨3513533,3803779⟩,
  ⟨3513498,3803748⟩,
  ⟨3513464,3803717⟩,
  ⟨3513429,3803686⟩,
  ⟨3513394,3803655⟩,
  ⟨3513359,3803624⟩,
  ⟨3513324,3803593⟩,
  ⟨3513289,3803563⟩,
  ⟨3513254,3803532⟩,
  ⟨3513220,3803501⟩,
  ⟨3513185,3803470⟩,
  ⟨3513150,3803439⟩,
  ⟨3513115,3803408⟩,
  ⟨3513080,3803377⟩,
  ⟨3513045,3803346⟩,
  ⟨3513010,3803315⟩,
  ⟨3512976,3803284⟩,
  ⟨3512941,3803253⟩,
  ⟨3512906,3803222⟩,
  ⟨3512871,3803191⟩,
  ⟨3512836,3803161⟩,
  ⟨3512801,3803130⟩,
  ⟨3512767,3803099⟩,
  ⟨3512732,3803068⟩,
  ⟨3512697,3803037⟩,
  ⟨3512662,3803006⟩,
  ⟨3512627,3802975⟩,
  ⟨3512592,3802944⟩,
  ⟨3512558,3802913⟩,
  ⟨3512523,3802882⟩,
  ⟨3512488,3802851⟩
]

theorem screenB592400Block16000_16032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16000 screenB592400Boundary16032 screenB592400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16000 screenB592400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16032_16064 : List CellEndpoint := [
  ⟨3512453,3802821⟩,
  ⟨3512418,3802790⟩,
  ⟨3512383,3802759⟩,
  ⟨3512349,3802728⟩,
  ⟨3512314,3802697⟩,
  ⟨3512279,3802666⟩,
  ⟨3512244,3802635⟩,
  ⟨3512209,3802604⟩,
  ⟨3512175,3802573⟩,
  ⟨3512140,3802543⟩,
  ⟨3512105,3802512⟩,
  ⟨3512070,3802481⟩,
  ⟨3512035,3802450⟩,
  ⟨3512001,3802419⟩,
  ⟨3511966,3802388⟩,
  ⟨3511931,3802357⟩,
  ⟨3511896,3802326⟩,
  ⟨3511861,3802296⟩,
  ⟨3511827,3802265⟩,
  ⟨3511792,3802234⟩,
  ⟨3511757,3802203⟩,
  ⟨3511722,3802172⟩,
  ⟨3511687,3802141⟩,
  ⟨3511653,3802110⟩,
  ⟨3511618,3802080⟩,
  ⟨3511583,3802049⟩,
  ⟨3511548,3802018⟩,
  ⟨3511514,3801987⟩,
  ⟨3511479,3801956⟩,
  ⟨3511444,3801925⟩,
  ⟨3511409,3801895⟩,
  ⟨3511374,3801864⟩
]

theorem screenB592400Block16032_16064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16032 screenB592400Boundary16064 screenB592400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16032 screenB592400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16064_16096 : List CellEndpoint := [
  ⟨3511340,3801833⟩,
  ⟨3511305,3801802⟩,
  ⟨3511270,3801771⟩,
  ⟨3511235,3801740⟩,
  ⟨3511201,3801709⟩,
  ⟨3511166,3801679⟩,
  ⟨3511131,3801648⟩,
  ⟨3511096,3801617⟩,
  ⟨3511062,3801586⟩,
  ⟨3511027,3801555⟩,
  ⟨3510992,3801525⟩,
  ⟨3510957,3801494⟩,
  ⟨3510923,3801463⟩,
  ⟨3510888,3801432⟩,
  ⟨3510853,3801401⟩,
  ⟨3510818,3801370⟩,
  ⟨3510784,3801340⟩,
  ⟨3510749,3801309⟩,
  ⟨3510714,3801278⟩,
  ⟨3510679,3801247⟩,
  ⟨3510645,3801216⟩,
  ⟨3510610,3801186⟩,
  ⟨3510575,3801155⟩,
  ⟨3510540,3801124⟩,
  ⟨3510506,3801093⟩,
  ⟨3510471,3801062⟩,
  ⟨3510436,3801032⟩,
  ⟨3510401,3801001⟩,
  ⟨3510367,3800970⟩,
  ⟨3510332,3800939⟩,
  ⟨3510297,3800908⟩,
  ⟨3510263,3800878⟩
]

theorem screenB592400Block16064_16096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16064 screenB592400Boundary16096 screenB592400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16064 screenB592400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16096_16128 : List CellEndpoint := [
  ⟨3510228,3800847⟩,
  ⟨3510193,3800816⟩,
  ⟨3510158,3800785⟩,
  ⟨3510124,3800754⟩,
  ⟨3510089,3800724⟩,
  ⟨3510054,3800693⟩,
  ⟨3510020,3800662⟩,
  ⟨3509985,3800631⟩,
  ⟨3509950,3800601⟩,
  ⟨3509915,3800570⟩,
  ⟨3509881,3800539⟩,
  ⟨3509846,3800508⟩,
  ⟨3509811,3800478⟩,
  ⟨3509777,3800447⟩,
  ⟨3509742,3800416⟩,
  ⟨3509707,3800385⟩,
  ⟨3509673,3800354⟩,
  ⟨3509638,3800324⟩,
  ⟨3509603,3800293⟩,
  ⟨3509569,3800262⟩,
  ⟨3509534,3800231⟩,
  ⟨3509499,3800201⟩,
  ⟨3509464,3800170⟩,
  ⟨3509430,3800139⟩,
  ⟨3509395,3800108⟩,
  ⟨3509360,3800078⟩,
  ⟨3509326,3800047⟩,
  ⟨3509291,3800016⟩,
  ⟨3509256,3799985⟩,
  ⟨3509222,3799955⟩,
  ⟨3509187,3799924⟩,
  ⟨3509152,3799893⟩
]

theorem screenB592400Block16096_16128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16096 screenB592400Boundary16128 screenB592400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16096 screenB592400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16128_16160 : List CellEndpoint := [
  ⟨3509118,3799863⟩,
  ⟨3509083,3799832⟩,
  ⟨3509048,3799801⟩,
  ⟨3509014,3799770⟩,
  ⟨3508979,3799740⟩,
  ⟨3508944,3799709⟩,
  ⟨3508910,3799678⟩,
  ⟨3508875,3799647⟩,
  ⟨3508840,3799617⟩,
  ⟨3508806,3799586⟩,
  ⟨3508771,3799555⟩,
  ⟨3508737,3799525⟩,
  ⟨3508702,3799494⟩,
  ⟨3508667,3799463⟩,
  ⟨3508633,3799432⟩,
  ⟨3508598,3799402⟩,
  ⟨3508563,3799371⟩,
  ⟨3508529,3799340⟩,
  ⟨3508494,3799310⟩,
  ⟨3508459,3799279⟩,
  ⟨3508425,3799248⟩,
  ⟨3508390,3799218⟩,
  ⟨3508356,3799187⟩,
  ⟨3508321,3799156⟩,
  ⟨3508286,3799125⟩,
  ⟨3508252,3799095⟩,
  ⟨3508217,3799064⟩,
  ⟨3508182,3799033⟩,
  ⟨3508148,3799003⟩,
  ⟨3508113,3798972⟩,
  ⟨3508079,3798941⟩,
  ⟨3508044,3798911⟩
]

theorem screenB592400Block16128_16160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16128 screenB592400Boundary16160 screenB592400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16128 screenB592400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16160_16192 : List CellEndpoint := [
  ⟨3508009,3798880⟩,
  ⟨3507975,3798849⟩,
  ⟨3507940,3798819⟩,
  ⟨3507906,3798788⟩,
  ⟨3507871,3798757⟩,
  ⟨3507836,3798727⟩,
  ⟨3507802,3798696⟩,
  ⟨3507767,3798665⟩,
  ⟨3507733,3798635⟩,
  ⟨3507698,3798604⟩,
  ⟨3507663,3798573⟩,
  ⟨3507629,3798543⟩,
  ⟨3507594,3798512⟩,
  ⟨3507560,3798481⟩,
  ⟨3507525,3798451⟩,
  ⟨3507490,3798420⟩,
  ⟨3507456,3798389⟩,
  ⟨3507421,3798359⟩,
  ⟨3507387,3798328⟩,
  ⟨3507352,3798297⟩,
  ⟨3507318,3798267⟩,
  ⟨3507283,3798236⟩,
  ⟨3507248,3798205⟩,
  ⟨3507214,3798175⟩,
  ⟨3507179,3798144⟩,
  ⟨3507145,3798114⟩,
  ⟨3507110,3798083⟩,
  ⟨3507076,3798052⟩,
  ⟨3507041,3798022⟩,
  ⟨3507006,3797991⟩,
  ⟨3506972,3797960⟩,
  ⟨3506937,3797930⟩
]

theorem screenB592400Block16160_16192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16160 screenB592400Boundary16192 screenB592400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16160 screenB592400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16192_16224 : List CellEndpoint := [
  ⟨3506903,3797899⟩,
  ⟨3506868,3797869⟩,
  ⟨3506834,3797838⟩,
  ⟨3506799,3797807⟩,
  ⟨3506765,3797777⟩,
  ⟨3506730,3797746⟩,
  ⟨3506695,3797715⟩,
  ⟨3506661,3797685⟩,
  ⟨3506626,3797654⟩,
  ⟨3506592,3797624⟩,
  ⟨3506557,3797593⟩,
  ⟨3506523,3797562⟩,
  ⟨3506488,3797532⟩,
  ⟨3506454,3797501⟩,
  ⟨3506419,3797471⟩,
  ⟨3506385,3797440⟩,
  ⟨3506350,3797409⟩,
  ⟨3506316,3797379⟩,
  ⟨3506281,3797348⟩,
  ⟨3506247,3797318⟩,
  ⟨3506212,3797287⟩,
  ⟨3506178,3797256⟩,
  ⟨3506143,3797226⟩,
  ⟨3506108,3797195⟩,
  ⟨3506074,3797165⟩,
  ⟨3506039,3797134⟩,
  ⟨3506005,3797103⟩,
  ⟨3505970,3797073⟩,
  ⟨3505936,3797042⟩,
  ⟨3505901,3797012⟩,
  ⟨3505867,3796981⟩,
  ⟨3505832,3796951⟩
]

theorem screenB592400Block16192_16224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16192 screenB592400Boundary16224 screenB592400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16192 screenB592400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16224_16256 : List CellEndpoint := [
  ⟨3505798,3796920⟩,
  ⟨3505763,3796889⟩,
  ⟨3505729,3796859⟩,
  ⟨3505694,3796828⟩,
  ⟨3505660,3796798⟩,
  ⟨3505625,3796767⟩,
  ⟨3505591,3796737⟩,
  ⟨3505556,3796706⟩,
  ⟨3505522,3796676⟩,
  ⟨3505487,3796645⟩,
  ⟨3505453,3796614⟩,
  ⟨3505418,3796584⟩,
  ⟨3505384,3796553⟩,
  ⟨3505349,3796523⟩,
  ⟨3505315,3796492⟩,
  ⟨3505280,3796462⟩,
  ⟨3505246,3796431⟩,
  ⟨3505211,3796401⟩,
  ⟨3505177,3796370⟩,
  ⟨3505143,3796339⟩,
  ⟨3505108,3796309⟩,
  ⟨3505074,3796278⟩,
  ⟨3505039,3796248⟩,
  ⟨3505005,3796217⟩,
  ⟨3504970,3796187⟩,
  ⟨3504936,3796156⟩,
  ⟨3504901,3796126⟩,
  ⟨3504867,3796095⟩,
  ⟨3504832,3796065⟩,
  ⟨3504798,3796034⟩,
  ⟨3504763,3796004⟩,
  ⟨3504729,3795973⟩
]

theorem screenB592400Block16224_16256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16224 screenB592400Boundary16256 screenB592400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16224 screenB592400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16256_16288 : List CellEndpoint := [
  ⟨3504694,3795943⟩,
  ⟨3504660,3795912⟩,
  ⟨3504626,3795882⟩,
  ⟨3504591,3795851⟩,
  ⟨3504557,3795821⟩,
  ⟨3504522,3795790⟩,
  ⟨3504488,3795760⟩,
  ⟨3504453,3795729⟩,
  ⟨3504419,3795699⟩,
  ⟨3504384,3795668⟩,
  ⟨3504350,3795638⟩,
  ⟨3504316,3795607⟩,
  ⟨3504281,3795577⟩,
  ⟨3504247,3795546⟩,
  ⟨3504212,3795516⟩,
  ⟨3504178,3795485⟩,
  ⟨3504143,3795455⟩,
  ⟨3504109,3795424⟩,
  ⟨3504075,3795394⟩,
  ⟨3504040,3795363⟩,
  ⟨3504006,3795333⟩,
  ⟨3503971,3795302⟩,
  ⟨3503937,3795272⟩,
  ⟨3503903,3795241⟩,
  ⟨3503868,3795211⟩,
  ⟨3503834,3795180⟩,
  ⟨3503799,3795150⟩,
  ⟨3503765,3795119⟩,
  ⟨3503730,3795089⟩,
  ⟨3503696,3795058⟩,
  ⟨3503662,3795028⟩,
  ⟨3503627,3794997⟩
]

theorem screenB592400Block16256_16288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16256 screenB592400Boundary16288 screenB592400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16256 screenB592400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16288_16320 : List CellEndpoint := [
  ⟨3503593,3794967⟩,
  ⟨3503558,3794936⟩,
  ⟨3503524,3794906⟩,
  ⟨3503490,3794875⟩,
  ⟨3503455,3794845⟩,
  ⟨3503421,3794815⟩,
  ⟨3503387,3794784⟩,
  ⟨3503352,3794754⟩,
  ⟨3503318,3794723⟩,
  ⟨3503283,3794693⟩,
  ⟨3503249,3794662⟩,
  ⟨3503215,3794632⟩,
  ⟨3503180,3794601⟩,
  ⟨3503146,3794571⟩,
  ⟨3503111,3794541⟩,
  ⟨3503077,3794510⟩,
  ⟨3503043,3794480⟩,
  ⟨3503008,3794449⟩,
  ⟨3502974,3794419⟩,
  ⟨3502940,3794388⟩,
  ⟨3502905,3794358⟩,
  ⟨3502871,3794327⟩,
  ⟨3502837,3794297⟩,
  ⟨3502802,3794267⟩,
  ⟨3502768,3794236⟩,
  ⟨3502733,3794206⟩,
  ⟨3502699,3794175⟩,
  ⟨3502665,3794145⟩,
  ⟨3502630,3794115⟩,
  ⟨3502596,3794084⟩,
  ⟨3502562,3794054⟩,
  ⟨3502527,3794023⟩
]

theorem screenB592400Block16288_16320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16288 screenB592400Boundary16320 screenB592400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16288 screenB592400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16320_16352 : List CellEndpoint := [
  ⟨3502493,3793993⟩,
  ⟨3502459,3793962⟩,
  ⟨3502424,3793932⟩,
  ⟨3502390,3793902⟩,
  ⟨3502356,3793871⟩,
  ⟨3502321,3793841⟩,
  ⟨3502287,3793810⟩,
  ⟨3502253,3793780⟩,
  ⟨3502218,3793750⟩,
  ⟨3502184,3793719⟩,
  ⟨3502150,3793689⟩,
  ⟨3502115,3793658⟩,
  ⟨3502081,3793628⟩,
  ⟨3502047,3793598⟩,
  ⟨3502012,3793567⟩,
  ⟨3501978,3793537⟩,
  ⟨3501944,3793506⟩,
  ⟨3501909,3793476⟩,
  ⟨3501875,3793446⟩,
  ⟨3501841,3793415⟩,
  ⟨3501806,3793385⟩,
  ⟨3501772,3793355⟩,
  ⟨3501738,3793324⟩,
  ⟨3501703,3793294⟩,
  ⟨3501669,3793263⟩,
  ⟨3501635,3793233⟩,
  ⟨3501600,3793203⟩,
  ⟨3501566,3793172⟩,
  ⟨3501532,3793142⟩,
  ⟨3501498,3793112⟩,
  ⟨3501463,3793081⟩,
  ⟨3501429,3793051⟩
]

theorem screenB592400Block16320_16352 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16320 screenB592400Boundary16352 screenB592400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16320 screenB592400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows16352_16384 : List CellEndpoint := [
  ⟨3501395,3793020⟩,
  ⟨3501360,3792990⟩,
  ⟨3501326,3792960⟩,
  ⟨3501292,3792929⟩,
  ⟨3501258,3792899⟩,
  ⟨3501223,3792869⟩,
  ⟨3501189,3792838⟩,
  ⟨3501155,3792808⟩,
  ⟨3501120,3792778⟩,
  ⟨3501086,3792747⟩,
  ⟨3501052,3792717⟩,
  ⟨3501018,3792687⟩,
  ⟨3500983,3792656⟩,
  ⟨3500949,3792626⟩,
  ⟨3500915,3792596⟩,
  ⟨3500880,3792565⟩,
  ⟨3500846,3792535⟩,
  ⟨3500812,3792505⟩,
  ⟨3500778,3792474⟩,
  ⟨3500743,3792444⟩,
  ⟨3500709,3792414⟩,
  ⟨3500675,3792383⟩,
  ⟨3500641,3792353⟩,
  ⟨3500606,3792323⟩,
  ⟨3500572,3792292⟩,
  ⟨3500538,3792262⟩,
  ⟨3500504,3792232⟩,
  ⟨3500469,3792201⟩,
  ⟨3500435,3792171⟩,
  ⟨3500401,3792141⟩,
  ⟨3500367,3792110⟩,
  ⟨3500332,3792080⟩
]

theorem screenB592400Block16352_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16352 screenB592400Boundary16384 screenB592400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 16352 screenB592400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows15360_15424 : List CellEndpoint := screenB592400Rows15360_15392++screenB592400Rows15392_15424
theorem screenB592400Block15360_15424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary15424 screenB592400Rows15360_15424 :=
  screenB592400Block15360_15392.append screenB592400Block15392_15424

def screenB592400Rows15424_15488 : List CellEndpoint := screenB592400Rows15424_15456++screenB592400Rows15456_15488
theorem screenB592400Block15424_15488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15424 screenB592400Boundary15488 screenB592400Rows15424_15488 :=
  screenB592400Block15424_15456.append screenB592400Block15456_15488

def screenB592400Rows15360_15488 : List CellEndpoint := screenB592400Rows15360_15424++screenB592400Rows15424_15488
theorem screenB592400Block15360_15488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary15488 screenB592400Rows15360_15488 :=
  screenB592400Block15360_15424.append screenB592400Block15424_15488

def screenB592400Rows15488_15552 : List CellEndpoint := screenB592400Rows15488_15520++screenB592400Rows15520_15552
theorem screenB592400Block15488_15552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15488 screenB592400Boundary15552 screenB592400Rows15488_15552 :=
  screenB592400Block15488_15520.append screenB592400Block15520_15552

def screenB592400Rows15552_15616 : List CellEndpoint := screenB592400Rows15552_15584++screenB592400Rows15584_15616
theorem screenB592400Block15552_15616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15552 screenB592400Boundary15616 screenB592400Rows15552_15616 :=
  screenB592400Block15552_15584.append screenB592400Block15584_15616

def screenB592400Rows15488_15616 : List CellEndpoint := screenB592400Rows15488_15552++screenB592400Rows15552_15616
theorem screenB592400Block15488_15616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15488 screenB592400Boundary15616 screenB592400Rows15488_15616 :=
  screenB592400Block15488_15552.append screenB592400Block15552_15616

def screenB592400Rows15360_15616 : List CellEndpoint := screenB592400Rows15360_15488++screenB592400Rows15488_15616
theorem screenB592400Block15360_15616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary15616 screenB592400Rows15360_15616 :=
  screenB592400Block15360_15488.append screenB592400Block15488_15616

def screenB592400Rows15616_15680 : List CellEndpoint := screenB592400Rows15616_15648++screenB592400Rows15648_15680
theorem screenB592400Block15616_15680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15616 screenB592400Boundary15680 screenB592400Rows15616_15680 :=
  screenB592400Block15616_15648.append screenB592400Block15648_15680

def screenB592400Rows15680_15744 : List CellEndpoint := screenB592400Rows15680_15712++screenB592400Rows15712_15744
theorem screenB592400Block15680_15744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15680 screenB592400Boundary15744 screenB592400Rows15680_15744 :=
  screenB592400Block15680_15712.append screenB592400Block15712_15744

def screenB592400Rows15616_15744 : List CellEndpoint := screenB592400Rows15616_15680++screenB592400Rows15680_15744
theorem screenB592400Block15616_15744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15616 screenB592400Boundary15744 screenB592400Rows15616_15744 :=
  screenB592400Block15616_15680.append screenB592400Block15680_15744

def screenB592400Rows15744_15808 : List CellEndpoint := screenB592400Rows15744_15776++screenB592400Rows15776_15808
theorem screenB592400Block15744_15808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15744 screenB592400Boundary15808 screenB592400Rows15744_15808 :=
  screenB592400Block15744_15776.append screenB592400Block15776_15808

def screenB592400Rows15808_15872 : List CellEndpoint := screenB592400Rows15808_15840++screenB592400Rows15840_15872
theorem screenB592400Block15808_15872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15808 screenB592400Boundary15872 screenB592400Rows15808_15872 :=
  screenB592400Block15808_15840.append screenB592400Block15840_15872

def screenB592400Rows15744_15872 : List CellEndpoint := screenB592400Rows15744_15808++screenB592400Rows15808_15872
theorem screenB592400Block15744_15872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15744 screenB592400Boundary15872 screenB592400Rows15744_15872 :=
  screenB592400Block15744_15808.append screenB592400Block15808_15872

def screenB592400Rows15616_15872 : List CellEndpoint := screenB592400Rows15616_15744++screenB592400Rows15744_15872
theorem screenB592400Block15616_15872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15616 screenB592400Boundary15872 screenB592400Rows15616_15872 :=
  screenB592400Block15616_15744.append screenB592400Block15744_15872

def screenB592400Rows15360_15872 : List CellEndpoint := screenB592400Rows15360_15616++screenB592400Rows15616_15872
theorem screenB592400Block15360_15872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary15872 screenB592400Rows15360_15872 :=
  screenB592400Block15360_15616.append screenB592400Block15616_15872

def screenB592400Rows15872_15936 : List CellEndpoint := screenB592400Rows15872_15904++screenB592400Rows15904_15936
theorem screenB592400Block15872_15936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15872 screenB592400Boundary15936 screenB592400Rows15872_15936 :=
  screenB592400Block15872_15904.append screenB592400Block15904_15936

def screenB592400Rows15936_16000 : List CellEndpoint := screenB592400Rows15936_15968++screenB592400Rows15968_16000
theorem screenB592400Block15936_16000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15936 screenB592400Boundary16000 screenB592400Rows15936_16000 :=
  screenB592400Block15936_15968.append screenB592400Block15968_16000

def screenB592400Rows15872_16000 : List CellEndpoint := screenB592400Rows15872_15936++screenB592400Rows15936_16000
theorem screenB592400Block15872_16000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15872 screenB592400Boundary16000 screenB592400Rows15872_16000 :=
  screenB592400Block15872_15936.append screenB592400Block15936_16000

def screenB592400Rows16000_16064 : List CellEndpoint := screenB592400Rows16000_16032++screenB592400Rows16032_16064
theorem screenB592400Block16000_16064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16000 screenB592400Boundary16064 screenB592400Rows16000_16064 :=
  screenB592400Block16000_16032.append screenB592400Block16032_16064

def screenB592400Rows16064_16128 : List CellEndpoint := screenB592400Rows16064_16096++screenB592400Rows16096_16128
theorem screenB592400Block16064_16128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16064 screenB592400Boundary16128 screenB592400Rows16064_16128 :=
  screenB592400Block16064_16096.append screenB592400Block16096_16128

def screenB592400Rows16000_16128 : List CellEndpoint := screenB592400Rows16000_16064++screenB592400Rows16064_16128
theorem screenB592400Block16000_16128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16000 screenB592400Boundary16128 screenB592400Rows16000_16128 :=
  screenB592400Block16000_16064.append screenB592400Block16064_16128

def screenB592400Rows15872_16128 : List CellEndpoint := screenB592400Rows15872_16000++screenB592400Rows16000_16128
theorem screenB592400Block15872_16128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15872 screenB592400Boundary16128 screenB592400Rows15872_16128 :=
  screenB592400Block15872_16000.append screenB592400Block16000_16128

def screenB592400Rows16128_16192 : List CellEndpoint := screenB592400Rows16128_16160++screenB592400Rows16160_16192
theorem screenB592400Block16128_16192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16128 screenB592400Boundary16192 screenB592400Rows16128_16192 :=
  screenB592400Block16128_16160.append screenB592400Block16160_16192

def screenB592400Rows16192_16256 : List CellEndpoint := screenB592400Rows16192_16224++screenB592400Rows16224_16256
theorem screenB592400Block16192_16256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16192 screenB592400Boundary16256 screenB592400Rows16192_16256 :=
  screenB592400Block16192_16224.append screenB592400Block16224_16256

def screenB592400Rows16128_16256 : List CellEndpoint := screenB592400Rows16128_16192++screenB592400Rows16192_16256
theorem screenB592400Block16128_16256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16128 screenB592400Boundary16256 screenB592400Rows16128_16256 :=
  screenB592400Block16128_16192.append screenB592400Block16192_16256

def screenB592400Rows16256_16320 : List CellEndpoint := screenB592400Rows16256_16288++screenB592400Rows16288_16320
theorem screenB592400Block16256_16320 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16256 screenB592400Boundary16320 screenB592400Rows16256_16320 :=
  screenB592400Block16256_16288.append screenB592400Block16288_16320

def screenB592400Rows16320_16384 : List CellEndpoint := screenB592400Rows16320_16352++screenB592400Rows16352_16384
theorem screenB592400Block16320_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16320 screenB592400Boundary16384 screenB592400Rows16320_16384 :=
  screenB592400Block16320_16352.append screenB592400Block16352_16384

def screenB592400Rows16256_16384 : List CellEndpoint := screenB592400Rows16256_16320++screenB592400Rows16320_16384
theorem screenB592400Block16256_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16256 screenB592400Boundary16384 screenB592400Rows16256_16384 :=
  screenB592400Block16256_16320.append screenB592400Block16320_16384

def screenB592400Rows16128_16384 : List CellEndpoint := screenB592400Rows16128_16256++screenB592400Rows16256_16384
theorem screenB592400Block16128_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary16128 screenB592400Boundary16384 screenB592400Rows16128_16384 :=
  screenB592400Block16128_16256.append screenB592400Block16256_16384

def screenB592400Rows15872_16384 : List CellEndpoint := screenB592400Rows15872_16128++screenB592400Rows16128_16384
theorem screenB592400Block15872_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15872 screenB592400Boundary16384 screenB592400Rows15872_16384 :=
  screenB592400Block15872_16128.append screenB592400Block16128_16384

def screenB592400Rows15360_16384 : List CellEndpoint := screenB592400Rows15360_15872++screenB592400Rows15872_16384
theorem screenB592400Block15360_16384 : GridCertificateBlock screenB592400Parameters screenB592400Boundary15360 screenB592400Boundary16384 screenB592400Rows15360_16384 :=
  screenB592400Block15360_15872.append screenB592400Block15872_16384

end V8.RealModel.ScreenGrid
