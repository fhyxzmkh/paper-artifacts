import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows10240_10272 : List CellEndpoint := [
  ⟨3586270,3865188⟩,
  ⟨3586218,3865140⟩,
  ⟨3586166,3865092⟩,
  ⟨3586114,3865045⟩,
  ⟨3586063,3864997⟩,
  ⟨3586011,3864949⟩,
  ⟨3585959,3864902⟩,
  ⟨3585907,3864854⟩,
  ⟨3585855,3864806⟩,
  ⟨3585804,3864759⟩,
  ⟨3585752,3864711⟩,
  ⟨3585700,3864663⟩,
  ⟨3585648,3864616⟩,
  ⟨3585597,3864568⟩,
  ⟨3585545,3864521⟩,
  ⟨3585493,3864473⟩,
  ⟨3585441,3864425⟩,
  ⟨3585389,3864378⟩,
  ⟨3585338,3864330⟩,
  ⟨3585286,3864283⟩,
  ⟨3585234,3864235⟩,
  ⟨3585182,3864187⟩,
  ⟨3585131,3864140⟩,
  ⟨3585079,3864092⟩,
  ⟨3585027,3864045⟩,
  ⟨3584975,3863997⟩,
  ⟨3584924,3863950⟩,
  ⟨3584872,3863902⟩,
  ⟨3584820,3863854⟩,
  ⟨3584769,3863807⟩,
  ⟨3584717,3863759⟩,
  ⟨3584665,3863712⟩
]

theorem screenA322300Block10240_10272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary10272 screenA322300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10240 screenA322300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10272_10304 : List CellEndpoint := [
  ⟨3584614,3863664⟩,
  ⟨3584562,3863617⟩,
  ⟨3584510,3863569⟩,
  ⟨3584458,3863522⟩,
  ⟨3584407,3863474⟩,
  ⟨3584355,3863427⟩,
  ⟨3584303,3863379⟩,
  ⟨3584252,3863332⟩,
  ⟨3584200,3863284⟩,
  ⟨3584148,3863237⟩,
  ⟨3584097,3863189⟩,
  ⟨3584045,3863142⟩,
  ⟨3583993,3863094⟩,
  ⟨3583942,3863047⟩,
  ⟨3583890,3862999⟩,
  ⟨3583839,3862952⟩,
  ⟨3583787,3862904⟩,
  ⟨3583735,3862857⟩,
  ⟨3583684,3862809⟩,
  ⟨3583632,3862762⟩,
  ⟨3583580,3862714⟩,
  ⟨3583529,3862667⟩,
  ⟨3583477,3862619⟩,
  ⟨3583426,3862572⟩,
  ⟨3583374,3862525⟩,
  ⟨3583322,3862477⟩,
  ⟨3583271,3862430⟩,
  ⟨3583219,3862382⟩,
  ⟨3583168,3862335⟩,
  ⟨3583116,3862287⟩,
  ⟨3583065,3862240⟩,
  ⟨3583013,3862193⟩
]

theorem screenA322300Block10272_10304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10272 screenA322300Boundary10304 screenA322300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10272 screenA322300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10304_10336 : List CellEndpoint := [
  ⟨3582961,3862145⟩,
  ⟨3582910,3862098⟩,
  ⟨3582858,3862050⟩,
  ⟨3582807,3862003⟩,
  ⟨3582755,3861956⟩,
  ⟨3582704,3861908⟩,
  ⟨3582652,3861861⟩,
  ⟨3582601,3861813⟩,
  ⟨3582549,3861766⟩,
  ⟨3582498,3861719⟩,
  ⟨3582446,3861671⟩,
  ⟨3582394,3861624⟩,
  ⟨3582343,3861577⟩,
  ⟨3582291,3861529⟩,
  ⟨3582240,3861482⟩,
  ⟨3582188,3861435⟩,
  ⟨3582137,3861387⟩,
  ⟨3582085,3861340⟩,
  ⟨3582034,3861292⟩,
  ⟨3581982,3861245⟩,
  ⟨3581931,3861198⟩,
  ⟨3581879,3861151⟩,
  ⟨3581828,3861103⟩,
  ⟨3581777,3861056⟩,
  ⟨3581725,3861009⟩,
  ⟨3581674,3860961⟩,
  ⟨3581622,3860914⟩,
  ⟨3581571,3860867⟩,
  ⟨3581519,3860819⟩,
  ⟨3581468,3860772⟩,
  ⟨3581416,3860725⟩,
  ⟨3581365,3860678⟩
]

theorem screenA322300Block10304_10336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10304 screenA322300Boundary10336 screenA322300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10304 screenA322300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10336_10368 : List CellEndpoint := [
  ⟨3581313,3860630⟩,
  ⟨3581262,3860583⟩,
  ⟨3581211,3860536⟩,
  ⟨3581159,3860488⟩,
  ⟨3581108,3860441⟩,
  ⟨3581056,3860394⟩,
  ⟨3581005,3860347⟩,
  ⟨3580953,3860299⟩,
  ⟨3580902,3860252⟩,
  ⟨3580851,3860205⟩,
  ⟨3580799,3860158⟩,
  ⟨3580748,3860110⟩,
  ⟨3580696,3860063⟩,
  ⟨3580645,3860016⟩,
  ⟨3580594,3859969⟩,
  ⟨3580542,3859922⟩,
  ⟨3580491,3859874⟩,
  ⟨3580439,3859827⟩,
  ⟨3580388,3859780⟩,
  ⟨3580337,3859733⟩,
  ⟨3580285,3859686⟩,
  ⟨3580234,3859638⟩,
  ⟨3580183,3859591⟩,
  ⟨3580131,3859544⟩,
  ⟨3580080,3859497⟩,
  ⟨3580029,3859450⟩,
  ⟨3579977,3859402⟩,
  ⟨3579926,3859355⟩,
  ⟨3579875,3859308⟩,
  ⟨3579823,3859261⟩,
  ⟨3579772,3859214⟩,
  ⟨3579721,3859167⟩
]

theorem screenA322300Block10336_10368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10336 screenA322300Boundary10368 screenA322300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10336 screenA322300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10368_10400 : List CellEndpoint := [
  ⟨3579669,3859119⟩,
  ⟨3579618,3859072⟩,
  ⟨3579567,3859025⟩,
  ⟨3579515,3858978⟩,
  ⟨3579464,3858931⟩,
  ⟨3579413,3858884⟩,
  ⟨3579362,3858837⟩,
  ⟨3579310,3858790⟩,
  ⟨3579259,3858742⟩,
  ⟨3579208,3858695⟩,
  ⟨3579156,3858648⟩,
  ⟨3579105,3858601⟩,
  ⟨3579054,3858554⟩,
  ⟨3579003,3858507⟩,
  ⟨3578951,3858460⟩,
  ⟨3578900,3858413⟩,
  ⟨3578849,3858366⟩,
  ⟨3578798,3858319⟩,
  ⟨3578746,3858271⟩,
  ⟨3578695,3858224⟩,
  ⟨3578644,3858177⟩,
  ⟨3578593,3858130⟩,
  ⟨3578541,3858083⟩,
  ⟨3578490,3858036⟩,
  ⟨3578439,3857989⟩,
  ⟨3578388,3857942⟩,
  ⟨3578337,3857895⟩,
  ⟨3578285,3857848⟩,
  ⟨3578234,3857801⟩,
  ⟨3578183,3857754⟩,
  ⟨3578132,3857707⟩,
  ⟨3578081,3857660⟩
]

theorem screenA322300Block10368_10400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10368 screenA322300Boundary10400 screenA322300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10368 screenA322300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10400_10432 : List CellEndpoint := [
  ⟨3578029,3857613⟩,
  ⟨3577978,3857566⟩,
  ⟨3577927,3857519⟩,
  ⟨3577876,3857472⟩,
  ⟨3577825,3857425⟩,
  ⟨3577774,3857378⟩,
  ⟨3577722,3857331⟩,
  ⟨3577671,3857284⟩,
  ⟨3577620,3857237⟩,
  ⟨3577569,3857190⟩,
  ⟨3577518,3857143⟩,
  ⟨3577467,3857096⟩,
  ⟨3577415,3857049⟩,
  ⟨3577364,3857002⟩,
  ⟨3577313,3856955⟩,
  ⟨3577262,3856908⟩,
  ⟨3577211,3856861⟩,
  ⟨3577160,3856814⟩,
  ⟨3577109,3856767⟩,
  ⟨3577058,3856720⟩,
  ⟨3577007,3856673⟩,
  ⟨3576955,3856626⟩,
  ⟨3576904,3856579⟩,
  ⟨3576853,3856532⟩,
  ⟨3576802,3856486⟩,
  ⟨3576751,3856439⟩,
  ⟨3576700,3856392⟩,
  ⟨3576649,3856345⟩,
  ⟨3576598,3856298⟩,
  ⟨3576547,3856251⟩,
  ⟨3576496,3856204⟩,
  ⟨3576445,3856157⟩
]

theorem screenA322300Block10400_10432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10400 screenA322300Boundary10432 screenA322300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10400 screenA322300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10432_10464 : List CellEndpoint := [
  ⟨3576394,3856110⟩,
  ⟨3576343,3856063⟩,
  ⟨3576291,3856016⟩,
  ⟨3576240,3855970⟩,
  ⟨3576189,3855923⟩,
  ⟨3576138,3855876⟩,
  ⟨3576087,3855829⟩,
  ⟨3576036,3855782⟩,
  ⟨3575985,3855735⟩,
  ⟨3575934,3855688⟩,
  ⟨3575883,3855642⟩,
  ⟨3575832,3855595⟩,
  ⟨3575781,3855548⟩,
  ⟨3575730,3855501⟩,
  ⟨3575679,3855454⟩,
  ⟨3575628,3855407⟩,
  ⟨3575577,3855361⟩,
  ⟨3575526,3855314⟩,
  ⟨3575475,3855267⟩,
  ⟨3575424,3855220⟩,
  ⟨3575373,3855173⟩,
  ⟨3575322,3855126⟩,
  ⟨3575271,3855080⟩,
  ⟨3575220,3855033⟩,
  ⟨3575169,3854986⟩,
  ⟨3575118,3854939⟩,
  ⟨3575067,3854892⟩,
  ⟨3575016,3854846⟩,
  ⟨3574966,3854799⟩,
  ⟨3574915,3854752⟩,
  ⟨3574864,3854705⟩,
  ⟨3574813,3854659⟩
]

theorem screenA322300Block10432_10464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10432 screenA322300Boundary10464 screenA322300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10432 screenA322300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10464_10496 : List CellEndpoint := [
  ⟨3574762,3854612⟩,
  ⟨3574711,3854565⟩,
  ⟨3574660,3854518⟩,
  ⟨3574609,3854472⟩,
  ⟨3574558,3854425⟩,
  ⟨3574507,3854378⟩,
  ⟨3574456,3854331⟩,
  ⟨3574405,3854285⟩,
  ⟨3574354,3854238⟩,
  ⟨3574304,3854191⟩,
  ⟨3574253,3854144⟩,
  ⟨3574202,3854098⟩,
  ⟨3574151,3854051⟩,
  ⟨3574100,3854004⟩,
  ⟨3574049,3853958⟩,
  ⟨3573998,3853911⟩,
  ⟨3573947,3853864⟩,
  ⟨3573897,3853817⟩,
  ⟨3573846,3853771⟩,
  ⟨3573795,3853724⟩,
  ⟨3573744,3853677⟩,
  ⟨3573693,3853631⟩,
  ⟨3573642,3853584⟩,
  ⟨3573591,3853537⟩,
  ⟨3573541,3853491⟩,
  ⟨3573490,3853444⟩,
  ⟨3573439,3853397⟩,
  ⟨3573388,3853351⟩,
  ⟨3573337,3853304⟩,
  ⟨3573286,3853257⟩,
  ⟨3573236,3853211⟩,
  ⟨3573185,3853164⟩
]

theorem screenA322300Block10464_10496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10464 screenA322300Boundary10496 screenA322300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10464 screenA322300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10496_10528 : List CellEndpoint := [
  ⟨3573134,3853117⟩,
  ⟨3573083,3853071⟩,
  ⟨3573032,3853024⟩,
  ⟨3572982,3852978⟩,
  ⟨3572931,3852931⟩,
  ⟨3572880,3852884⟩,
  ⟨3572829,3852838⟩,
  ⟨3572778,3852791⟩,
  ⟨3572728,3852744⟩,
  ⟨3572677,3852698⟩,
  ⟨3572626,3852651⟩,
  ⟨3572575,3852605⟩,
  ⟨3572525,3852558⟩,
  ⟨3572474,3852511⟩,
  ⟨3572423,3852465⟩,
  ⟨3572372,3852418⟩,
  ⟨3572322,3852372⟩,
  ⟨3572271,3852325⟩,
  ⟨3572220,3852279⟩,
  ⟨3572169,3852232⟩,
  ⟨3572119,3852185⟩,
  ⟨3572068,3852139⟩,
  ⟨3572017,3852092⟩,
  ⟨3571966,3852046⟩,
  ⟨3571916,3851999⟩,
  ⟨3571865,3851953⟩,
  ⟨3571814,3851906⟩,
  ⟨3571764,3851860⟩,
  ⟨3571713,3851813⟩,
  ⟨3571662,3851767⟩,
  ⟨3571611,3851720⟩,
  ⟨3571561,3851674⟩
]

theorem screenA322300Block10496_10528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10496 screenA322300Boundary10528 screenA322300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10496 screenA322300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10528_10560 : List CellEndpoint := [
  ⟨3571510,3851627⟩,
  ⟨3571459,3851581⟩,
  ⟨3571409,3851534⟩,
  ⟨3571358,3851488⟩,
  ⟨3571307,3851441⟩,
  ⟨3571257,3851395⟩,
  ⟨3571206,3851348⟩,
  ⟨3571155,3851302⟩,
  ⟨3571105,3851255⟩,
  ⟨3571054,3851209⟩,
  ⟨3571003,3851162⟩,
  ⟨3570953,3851116⟩,
  ⟨3570902,3851069⟩,
  ⟨3570851,3851023⟩,
  ⟨3570801,3850976⟩,
  ⟨3570750,3850930⟩,
  ⟨3570700,3850883⟩,
  ⟨3570649,3850837⟩,
  ⟨3570598,3850790⟩,
  ⟨3570548,3850744⟩,
  ⟨3570497,3850698⟩,
  ⟨3570447,3850651⟩,
  ⟨3570396,3850605⟩,
  ⟨3570345,3850558⟩,
  ⟨3570295,3850512⟩,
  ⟨3570244,3850465⟩,
  ⟨3570194,3850419⟩,
  ⟨3570143,3850373⟩,
  ⟨3570092,3850326⟩,
  ⟨3570042,3850280⟩,
  ⟨3569991,3850233⟩,
  ⟨3569941,3850187⟩
]

theorem screenA322300Block10528_10560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10528 screenA322300Boundary10560 screenA322300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10528 screenA322300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10560_10592 : List CellEndpoint := [
  ⟨3569890,3850141⟩,
  ⟨3569840,3850094⟩,
  ⟨3569789,3850048⟩,
  ⟨3569738,3850002⟩,
  ⟨3569688,3849955⟩,
  ⟨3569637,3849909⟩,
  ⟨3569587,3849862⟩,
  ⟨3569536,3849816⟩,
  ⟨3569486,3849770⟩,
  ⟨3569435,3849723⟩,
  ⟨3569385,3849677⟩,
  ⟨3569334,3849631⟩,
  ⟨3569284,3849584⟩,
  ⟨3569233,3849538⟩,
  ⟨3569183,3849492⟩,
  ⟨3569132,3849445⟩,
  ⟨3569082,3849399⟩,
  ⟨3569031,3849353⟩,
  ⟨3568981,3849306⟩,
  ⟨3568930,3849260⟩,
  ⟨3568880,3849214⟩,
  ⟨3568829,3849167⟩,
  ⟨3568779,3849121⟩,
  ⟨3568728,3849075⟩,
  ⟨3568678,3849028⟩,
  ⟨3568627,3848982⟩,
  ⟨3568577,3848936⟩,
  ⟨3568526,3848890⟩,
  ⟨3568476,3848843⟩,
  ⟨3568426,3848797⟩,
  ⟨3568375,3848751⟩,
  ⟨3568325,3848705⟩
]

theorem screenA322300Block10560_10592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10560 screenA322300Boundary10592 screenA322300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10560 screenA322300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10592_10624 : List CellEndpoint := [
  ⟨3568274,3848658⟩,
  ⟨3568224,3848612⟩,
  ⟨3568173,3848566⟩,
  ⟨3568123,3848520⟩,
  ⟨3568073,3848473⟩,
  ⟨3568022,3848427⟩,
  ⟨3567972,3848381⟩,
  ⟨3567921,3848335⟩,
  ⟨3567871,3848288⟩,
  ⟨3567820,3848242⟩,
  ⟨3567770,3848196⟩,
  ⟨3567720,3848150⟩,
  ⟨3567669,3848103⟩,
  ⟨3567619,3848057⟩,
  ⟨3567569,3848011⟩,
  ⟨3567518,3847965⟩,
  ⟨3567468,3847919⟩,
  ⟨3567417,3847872⟩,
  ⟨3567367,3847826⟩,
  ⟨3567317,3847780⟩,
  ⟨3567266,3847734⟩,
  ⟨3567216,3847688⟩,
  ⟨3567166,3847641⟩,
  ⟨3567115,3847595⟩,
  ⟨3567065,3847549⟩,
  ⟨3567015,3847503⟩,
  ⟨3566964,3847457⟩,
  ⟨3566914,3847411⟩,
  ⟨3566864,3847364⟩,
  ⟨3566813,3847318⟩,
  ⟨3566763,3847272⟩,
  ⟨3566713,3847226⟩
]

theorem screenA322300Block10592_10624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10592 screenA322300Boundary10624 screenA322300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10592 screenA322300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10624_10656 : List CellEndpoint := [
  ⟨3566662,3847180⟩,
  ⟨3566612,3847134⟩,
  ⟨3566562,3847088⟩,
  ⟨3566511,3847041⟩,
  ⟨3566461,3846995⟩,
  ⟨3566411,3846949⟩,
  ⟨3566360,3846903⟩,
  ⟨3566310,3846857⟩,
  ⟨3566260,3846811⟩,
  ⟨3566209,3846765⟩,
  ⟨3566159,3846719⟩,
  ⟨3566109,3846673⟩,
  ⟨3566059,3846626⟩,
  ⟨3566008,3846580⟩,
  ⟨3565958,3846534⟩,
  ⟨3565908,3846488⟩,
  ⟨3565858,3846442⟩,
  ⟨3565807,3846396⟩,
  ⟨3565757,3846350⟩,
  ⟨3565707,3846304⟩,
  ⟨3565657,3846258⟩,
  ⟨3565606,3846212⟩,
  ⟨3565556,3846166⟩,
  ⟨3565506,3846120⟩,
  ⟨3565456,3846074⟩,
  ⟨3565405,3846028⟩,
  ⟨3565355,3845982⟩,
  ⟨3565305,3845936⟩,
  ⟨3565255,3845889⟩,
  ⟨3565205,3845843⟩,
  ⟨3565154,3845797⟩,
  ⟨3565104,3845751⟩
]

theorem screenA322300Block10624_10656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10624 screenA322300Boundary10656 screenA322300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10624 screenA322300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10656_10688 : List CellEndpoint := [
  ⟨3565054,3845705⟩,
  ⟨3565004,3845659⟩,
  ⟨3564954,3845613⟩,
  ⟨3564903,3845567⟩,
  ⟨3564853,3845521⟩,
  ⟨3564803,3845475⟩,
  ⟨3564753,3845429⟩,
  ⟨3564703,3845383⟩,
  ⟨3564653,3845337⟩,
  ⟨3564602,3845291⟩,
  ⟨3564552,3845245⟩,
  ⟨3564502,3845199⟩,
  ⟨3564452,3845153⟩,
  ⟨3564402,3845107⟩,
  ⟨3564352,3845062⟩,
  ⟨3564302,3845016⟩,
  ⟨3564251,3844970⟩,
  ⟨3564201,3844924⟩,
  ⟨3564151,3844878⟩,
  ⟨3564101,3844832⟩,
  ⟨3564051,3844786⟩,
  ⟨3564001,3844740⟩,
  ⟨3563951,3844694⟩,
  ⟨3563900,3844648⟩,
  ⟨3563850,3844602⟩,
  ⟨3563800,3844556⟩,
  ⟨3563750,3844510⟩,
  ⟨3563700,3844464⟩,
  ⟨3563650,3844418⟩,
  ⟨3563600,3844373⟩,
  ⟨3563550,3844327⟩,
  ⟨3563500,3844281⟩
]

theorem screenA322300Block10656_10688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10656 screenA322300Boundary10688 screenA322300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10656 screenA322300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10688_10720 : List CellEndpoint := [
  ⟨3563450,3844235⟩,
  ⟨3563400,3844189⟩,
  ⟨3563349,3844143⟩,
  ⟨3563299,3844097⟩,
  ⟨3563249,3844051⟩,
  ⟨3563199,3844005⟩,
  ⟨3563149,3843960⟩,
  ⟨3563099,3843914⟩,
  ⟨3563049,3843868⟩,
  ⟨3562999,3843822⟩,
  ⟨3562949,3843776⟩,
  ⟨3562899,3843730⟩,
  ⟨3562849,3843684⟩,
  ⟨3562799,3843639⟩,
  ⟨3562749,3843593⟩,
  ⟨3562699,3843547⟩,
  ⟨3562649,3843501⟩,
  ⟨3562599,3843455⟩,
  ⟨3562549,3843409⟩,
  ⟨3562499,3843364⟩,
  ⟨3562449,3843318⟩,
  ⟨3562399,3843272⟩,
  ⟨3562349,3843226⟩,
  ⟨3562299,3843180⟩,
  ⟨3562249,3843134⟩,
  ⟨3562199,3843089⟩,
  ⟨3562149,3843043⟩,
  ⟨3562099,3842997⟩,
  ⟨3562049,3842951⟩,
  ⟨3561999,3842905⟩,
  ⟨3561949,3842860⟩,
  ⟨3561899,3842814⟩
]

theorem screenA322300Block10688_10720 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10688 screenA322300Boundary10720 screenA322300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10688 screenA322300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10720_10752 : List CellEndpoint := [
  ⟨3561849,3842768⟩,
  ⟨3561799,3842722⟩,
  ⟨3561749,3842677⟩,
  ⟨3561699,3842631⟩,
  ⟨3561649,3842585⟩,
  ⟨3561600,3842539⟩,
  ⟨3561550,3842494⟩,
  ⟨3561500,3842448⟩,
  ⟨3561450,3842402⟩,
  ⟨3561400,3842356⟩,
  ⟨3561350,3842311⟩,
  ⟨3561300,3842265⟩,
  ⟨3561250,3842219⟩,
  ⟨3561200,3842173⟩,
  ⟨3561150,3842128⟩,
  ⟨3561100,3842082⟩,
  ⟨3561051,3842036⟩,
  ⟨3561001,3841991⟩,
  ⟨3560951,3841945⟩,
  ⟨3560901,3841899⟩,
  ⟨3560851,3841853⟩,
  ⟨3560801,3841808⟩,
  ⟨3560751,3841762⟩,
  ⟨3560701,3841716⟩,
  ⟨3560651,3841671⟩,
  ⟨3560602,3841625⟩,
  ⟨3560552,3841579⟩,
  ⟨3560502,3841534⟩,
  ⟨3560452,3841488⟩,
  ⟨3560402,3841442⟩,
  ⟨3560352,3841397⟩,
  ⟨3560302,3841351⟩
]

theorem screenA322300Block10720_10752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10720 screenA322300Boundary10752 screenA322300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10720 screenA322300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10240_10304 : List CellEndpoint := screenA322300Rows10240_10272++screenA322300Rows10272_10304
theorem screenA322300Block10240_10304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary10304 screenA322300Rows10240_10304 :=
  screenA322300Block10240_10272.append screenA322300Block10272_10304

def screenA322300Rows10304_10368 : List CellEndpoint := screenA322300Rows10304_10336++screenA322300Rows10336_10368
theorem screenA322300Block10304_10368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10304 screenA322300Boundary10368 screenA322300Rows10304_10368 :=
  screenA322300Block10304_10336.append screenA322300Block10336_10368

def screenA322300Rows10240_10368 : List CellEndpoint := screenA322300Rows10240_10304++screenA322300Rows10304_10368
theorem screenA322300Block10240_10368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary10368 screenA322300Rows10240_10368 :=
  screenA322300Block10240_10304.append screenA322300Block10304_10368

def screenA322300Rows10368_10432 : List CellEndpoint := screenA322300Rows10368_10400++screenA322300Rows10400_10432
theorem screenA322300Block10368_10432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10368 screenA322300Boundary10432 screenA322300Rows10368_10432 :=
  screenA322300Block10368_10400.append screenA322300Block10400_10432

def screenA322300Rows10432_10496 : List CellEndpoint := screenA322300Rows10432_10464++screenA322300Rows10464_10496
theorem screenA322300Block10432_10496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10432 screenA322300Boundary10496 screenA322300Rows10432_10496 :=
  screenA322300Block10432_10464.append screenA322300Block10464_10496

def screenA322300Rows10368_10496 : List CellEndpoint := screenA322300Rows10368_10432++screenA322300Rows10432_10496
theorem screenA322300Block10368_10496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10368 screenA322300Boundary10496 screenA322300Rows10368_10496 :=
  screenA322300Block10368_10432.append screenA322300Block10432_10496

def screenA322300Rows10240_10496 : List CellEndpoint := screenA322300Rows10240_10368++screenA322300Rows10368_10496
theorem screenA322300Block10240_10496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary10496 screenA322300Rows10240_10496 :=
  screenA322300Block10240_10368.append screenA322300Block10368_10496

def screenA322300Rows10496_10560 : List CellEndpoint := screenA322300Rows10496_10528++screenA322300Rows10528_10560
theorem screenA322300Block10496_10560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10496 screenA322300Boundary10560 screenA322300Rows10496_10560 :=
  screenA322300Block10496_10528.append screenA322300Block10528_10560

def screenA322300Rows10560_10624 : List CellEndpoint := screenA322300Rows10560_10592++screenA322300Rows10592_10624
theorem screenA322300Block10560_10624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10560 screenA322300Boundary10624 screenA322300Rows10560_10624 :=
  screenA322300Block10560_10592.append screenA322300Block10592_10624

def screenA322300Rows10496_10624 : List CellEndpoint := screenA322300Rows10496_10560++screenA322300Rows10560_10624
theorem screenA322300Block10496_10624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10496 screenA322300Boundary10624 screenA322300Rows10496_10624 :=
  screenA322300Block10496_10560.append screenA322300Block10560_10624

def screenA322300Rows10624_10688 : List CellEndpoint := screenA322300Rows10624_10656++screenA322300Rows10656_10688
theorem screenA322300Block10624_10688 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10624 screenA322300Boundary10688 screenA322300Rows10624_10688 :=
  screenA322300Block10624_10656.append screenA322300Block10656_10688

def screenA322300Rows10688_10752 : List CellEndpoint := screenA322300Rows10688_10720++screenA322300Rows10720_10752
theorem screenA322300Block10688_10752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10688 screenA322300Boundary10752 screenA322300Rows10688_10752 :=
  screenA322300Block10688_10720.append screenA322300Block10720_10752

def screenA322300Rows10624_10752 : List CellEndpoint := screenA322300Rows10624_10688++screenA322300Rows10688_10752
theorem screenA322300Block10624_10752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10624 screenA322300Boundary10752 screenA322300Rows10624_10752 :=
  screenA322300Block10624_10688.append screenA322300Block10688_10752

def screenA322300Rows10496_10752 : List CellEndpoint := screenA322300Rows10496_10624++screenA322300Rows10624_10752
theorem screenA322300Block10496_10752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10496 screenA322300Boundary10752 screenA322300Rows10496_10752 :=
  screenA322300Block10496_10624.append screenA322300Block10624_10752

def screenA322300Rows10240_10752 : List CellEndpoint := screenA322300Rows10240_10496++screenA322300Rows10496_10752
theorem screenA322300Block10240_10752 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10240 screenA322300Boundary10752 screenA322300Rows10240_10752 :=
  screenA322300Block10240_10496.append screenA322300Block10496_10752

end V8.RealModel.ScreenGrid
