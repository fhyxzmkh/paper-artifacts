import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows10240_10272 : List CellEndpoint := [
  ⟨3733072,4002699⟩,
  ⟨3733022,4002653⟩,
  ⟨3732972,4002607⟩,
  ⟨3732922,4002561⟩,
  ⟨3732872,4002515⟩,
  ⟨3732822,4002468⟩,
  ⟨3732772,4002422⟩,
  ⟨3732723,4002376⟩,
  ⟨3732673,4002330⟩,
  ⟨3732623,4002284⟩,
  ⟨3732573,4002238⟩,
  ⟨3732523,4002192⟩,
  ⟨3732473,4002145⟩,
  ⟨3732423,4002099⟩,
  ⟨3732373,4002053⟩,
  ⟨3732323,4002007⟩,
  ⟨3732273,4001961⟩,
  ⟨3732223,4001915⟩,
  ⟨3732173,4001869⟩,
  ⟨3732123,4001822⟩,
  ⟨3732073,4001776⟩,
  ⟨3732023,4001730⟩,
  ⟨3731973,4001684⟩,
  ⟨3731923,4001638⟩,
  ⟨3731874,4001592⟩,
  ⟨3731824,4001546⟩,
  ⟨3731774,4001500⟩,
  ⟨3731724,4001454⟩,
  ⟨3731674,4001408⟩,
  ⟨3731624,4001361⟩,
  ⟨3731574,4001315⟩,
  ⟨3731524,4001269⟩
]

theorem screenB552400Block10240_10272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary10272 screenB552400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10240 screenB552400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10272_10304 : List CellEndpoint := [
  ⟨3731474,4001223⟩,
  ⟨3731424,4001177⟩,
  ⟨3731375,4001131⟩,
  ⟨3731325,4001085⟩,
  ⟨3731275,4001039⟩,
  ⟨3731225,4000993⟩,
  ⟨3731175,4000947⟩,
  ⟨3731125,4000901⟩,
  ⟨3731075,4000855⟩,
  ⟨3731026,4000809⟩,
  ⟨3730976,4000763⟩,
  ⟨3730926,4000717⟩,
  ⟨3730876,4000671⟩,
  ⟨3730826,4000625⟩,
  ⟨3730776,4000579⟩,
  ⟨3730727,4000533⟩,
  ⟨3730677,4000487⟩,
  ⟨3730627,4000441⟩,
  ⟨3730577,4000395⟩,
  ⟨3730527,4000349⟩,
  ⟨3730477,4000303⟩,
  ⟨3730428,4000257⟩,
  ⟨3730378,4000211⟩,
  ⟨3730328,4000165⟩,
  ⟨3730278,4000119⟩,
  ⟨3730228,4000073⟩,
  ⟨3730179,4000027⟩,
  ⟨3730129,3999981⟩,
  ⟨3730079,3999935⟩,
  ⟨3730029,3999889⟩,
  ⟨3729980,3999843⟩,
  ⟨3729930,3999797⟩
]

theorem screenB552400Block10272_10304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10272 screenB552400Boundary10304 screenB552400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10272 screenB552400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10304_10336 : List CellEndpoint := [
  ⟨3729880,3999751⟩,
  ⟨3729830,3999705⟩,
  ⟨3729781,3999659⟩,
  ⟨3729731,3999613⟩,
  ⟨3729681,3999568⟩,
  ⟨3729631,3999522⟩,
  ⟨3729582,3999476⟩,
  ⟨3729532,3999430⟩,
  ⟨3729482,3999384⟩,
  ⟨3729432,3999338⟩,
  ⟨3729383,3999292⟩,
  ⟨3729333,3999246⟩,
  ⟨3729283,3999200⟩,
  ⟨3729234,3999154⟩,
  ⟨3729184,3999109⟩,
  ⟨3729134,3999063⟩,
  ⟨3729084,3999017⟩,
  ⟨3729035,3998971⟩,
  ⟨3728985,3998925⟩,
  ⟨3728935,3998879⟩,
  ⟨3728886,3998833⟩,
  ⟨3728836,3998787⟩,
  ⟨3728786,3998742⟩,
  ⟨3728737,3998696⟩,
  ⟨3728687,3998650⟩,
  ⟨3728637,3998604⟩,
  ⟨3728588,3998558⟩,
  ⟨3728538,3998512⟩,
  ⟨3728488,3998467⟩,
  ⟨3728439,3998421⟩,
  ⟨3728389,3998375⟩,
  ⟨3728339,3998329⟩
]

theorem screenB552400Block10304_10336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10304 screenB552400Boundary10336 screenB552400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10304 screenB552400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10336_10368 : List CellEndpoint := [
  ⟨3728290,3998283⟩,
  ⟨3728240,3998238⟩,
  ⟨3728191,3998192⟩,
  ⟨3728141,3998146⟩,
  ⟨3728091,3998100⟩,
  ⟨3728042,3998054⟩,
  ⟨3727992,3998009⟩,
  ⟨3727943,3997963⟩,
  ⟨3727893,3997917⟩,
  ⟨3727843,3997871⟩,
  ⟨3727794,3997825⟩,
  ⟨3727744,3997780⟩,
  ⟨3727695,3997734⟩,
  ⟨3727645,3997688⟩,
  ⟨3727595,3997642⟩,
  ⟨3727546,3997597⟩,
  ⟨3727496,3997551⟩,
  ⟨3727447,3997505⟩,
  ⟨3727397,3997459⟩,
  ⟨3727348,3997414⟩,
  ⟨3727298,3997368⟩,
  ⟨3727249,3997322⟩,
  ⟨3727199,3997276⟩,
  ⟨3727149,3997231⟩,
  ⟨3727100,3997185⟩,
  ⟨3727050,3997139⟩,
  ⟨3727001,3997094⟩,
  ⟨3726951,3997048⟩,
  ⟨3726902,3997002⟩,
  ⟨3726852,3996957⟩,
  ⟨3726803,3996911⟩,
  ⟨3726753,3996865⟩
]

theorem screenB552400Block10336_10368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10336 screenB552400Boundary10368 screenB552400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10336 screenB552400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10368_10400 : List CellEndpoint := [
  ⟨3726704,3996819⟩,
  ⟨3726654,3996774⟩,
  ⟨3726605,3996728⟩,
  ⟨3726555,3996682⟩,
  ⟨3726506,3996637⟩,
  ⟨3726456,3996591⟩,
  ⟨3726407,3996545⟩,
  ⟨3726357,3996500⟩,
  ⟨3726308,3996454⟩,
  ⟨3726258,3996408⟩,
  ⟨3726209,3996363⟩,
  ⟨3726159,3996317⟩,
  ⟨3726110,3996272⟩,
  ⟨3726061,3996226⟩,
  ⟨3726011,3996180⟩,
  ⟨3725962,3996135⟩,
  ⟨3725912,3996089⟩,
  ⟨3725863,3996043⟩,
  ⟨3725813,3995998⟩,
  ⟨3725764,3995952⟩,
  ⟨3725714,3995907⟩,
  ⟨3725665,3995861⟩,
  ⟨3725616,3995815⟩,
  ⟨3725566,3995770⟩,
  ⟨3725517,3995724⟩,
  ⟨3725467,3995679⟩,
  ⟨3725418,3995633⟩,
  ⟨3725369,3995587⟩,
  ⟨3725319,3995542⟩,
  ⟨3725270,3995496⟩,
  ⟨3725220,3995451⟩,
  ⟨3725171,3995405⟩
]

theorem screenB552400Block10368_10400 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10368 screenB552400Boundary10400 screenB552400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10368 screenB552400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10400_10432 : List CellEndpoint := [
  ⟨3725122,3995360⟩,
  ⟨3725072,3995314⟩,
  ⟨3725023,3995268⟩,
  ⟨3724974,3995223⟩,
  ⟨3724924,3995177⟩,
  ⟨3724875,3995132⟩,
  ⟨3724825,3995086⟩,
  ⟨3724776,3995041⟩,
  ⟨3724727,3994995⟩,
  ⟨3724677,3994950⟩,
  ⟨3724628,3994904⟩,
  ⟨3724579,3994859⟩,
  ⟨3724529,3994813⟩,
  ⟨3724480,3994768⟩,
  ⟨3724431,3994722⟩,
  ⟨3724381,3994677⟩,
  ⟨3724332,3994631⟩,
  ⟨3724283,3994586⟩,
  ⟨3724233,3994540⟩,
  ⟨3724184,3994495⟩,
  ⟨3724135,3994449⟩,
  ⟨3724085,3994404⟩,
  ⟨3724036,3994358⟩,
  ⟨3723987,3994313⟩,
  ⟨3723938,3994267⟩,
  ⟨3723888,3994222⟩,
  ⟨3723839,3994176⟩,
  ⟨3723790,3994131⟩,
  ⟨3723740,3994085⟩,
  ⟨3723691,3994040⟩,
  ⟨3723642,3993995⟩,
  ⟨3723593,3993949⟩
]

theorem screenB552400Block10400_10432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10400 screenB552400Boundary10432 screenB552400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10400 screenB552400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10432_10464 : List CellEndpoint := [
  ⟨3723543,3993904⟩,
  ⟨3723494,3993858⟩,
  ⟨3723445,3993813⟩,
  ⟨3723396,3993767⟩,
  ⟨3723346,3993722⟩,
  ⟨3723297,3993677⟩,
  ⟨3723248,3993631⟩,
  ⟨3723199,3993586⟩,
  ⟨3723150,3993540⟩,
  ⟨3723100,3993495⟩,
  ⟨3723051,3993450⟩,
  ⟨3723002,3993404⟩,
  ⟨3722953,3993359⟩,
  ⟨3722903,3993313⟩,
  ⟨3722854,3993268⟩,
  ⟨3722805,3993223⟩,
  ⟨3722756,3993177⟩,
  ⟨3722707,3993132⟩,
  ⟨3722657,3993087⟩,
  ⟨3722608,3993041⟩,
  ⟨3722559,3992996⟩,
  ⟨3722510,3992950⟩,
  ⟨3722461,3992905⟩,
  ⟨3722412,3992860⟩,
  ⟨3722362,3992814⟩,
  ⟨3722313,3992769⟩,
  ⟨3722264,3992724⟩,
  ⟨3722215,3992678⟩,
  ⟨3722166,3992633⟩,
  ⟨3722117,3992588⟩,
  ⟨3722067,3992542⟩,
  ⟨3722018,3992497⟩
]

theorem screenB552400Block10432_10464 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10432 screenB552400Boundary10464 screenB552400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10432 screenB552400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10464_10496 : List CellEndpoint := [
  ⟨3721969,3992452⟩,
  ⟨3721920,3992407⟩,
  ⟨3721871,3992361⟩,
  ⟨3721822,3992316⟩,
  ⟨3721773,3992271⟩,
  ⟨3721723,3992225⟩,
  ⟨3721674,3992180⟩,
  ⟨3721625,3992135⟩,
  ⟨3721576,3992090⟩,
  ⟨3721527,3992044⟩,
  ⟨3721478,3991999⟩,
  ⟨3721429,3991954⟩,
  ⟨3721380,3991908⟩,
  ⟨3721331,3991863⟩,
  ⟨3721282,3991818⟩,
  ⟨3721232,3991773⟩,
  ⟨3721183,3991727⟩,
  ⟨3721134,3991682⟩,
  ⟨3721085,3991637⟩,
  ⟨3721036,3991592⟩,
  ⟨3720987,3991546⟩,
  ⟨3720938,3991501⟩,
  ⟨3720889,3991456⟩,
  ⟨3720840,3991411⟩,
  ⟨3720791,3991366⟩,
  ⟨3720742,3991320⟩,
  ⟨3720693,3991275⟩,
  ⟨3720644,3991230⟩,
  ⟨3720595,3991185⟩,
  ⟨3720546,3991140⟩,
  ⟨3720497,3991094⟩,
  ⟨3720448,3991049⟩
]

theorem screenB552400Block10464_10496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10464 screenB552400Boundary10496 screenB552400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10464 screenB552400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10496_10528 : List CellEndpoint := [
  ⟨3720399,3991004⟩,
  ⟨3720350,3990959⟩,
  ⟨3720301,3990914⟩,
  ⟨3720252,3990868⟩,
  ⟨3720203,3990823⟩,
  ⟨3720154,3990778⟩,
  ⟨3720105,3990733⟩,
  ⟨3720056,3990688⟩,
  ⟨3720007,3990643⟩,
  ⟨3719958,3990597⟩,
  ⟨3719909,3990552⟩,
  ⟨3719860,3990507⟩,
  ⟨3719811,3990462⟩,
  ⟨3719762,3990417⟩,
  ⟨3719713,3990372⟩,
  ⟨3719664,3990327⟩,
  ⟨3719615,3990281⟩,
  ⟨3719566,3990236⟩,
  ⟨3719517,3990191⟩,
  ⟨3719468,3990146⟩,
  ⟨3719419,3990101⟩,
  ⟨3719370,3990056⟩,
  ⟨3719321,3990011⟩,
  ⟨3719272,3989966⟩,
  ⟨3719223,3989921⟩,
  ⟨3719174,3989876⟩,
  ⟨3719126,3989830⟩,
  ⟨3719077,3989785⟩,
  ⟨3719028,3989740⟩,
  ⟨3718979,3989695⟩,
  ⟨3718930,3989650⟩,
  ⟨3718881,3989605⟩
]

theorem screenB552400Block10496_10528 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10496 screenB552400Boundary10528 screenB552400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10496 screenB552400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10528_10560 : List CellEndpoint := [
  ⟨3718832,3989560⟩,
  ⟨3718783,3989515⟩,
  ⟨3718734,3989470⟩,
  ⟨3718685,3989425⟩,
  ⟨3718637,3989380⟩,
  ⟨3718588,3989335⟩,
  ⟨3718539,3989290⟩,
  ⟨3718490,3989245⟩,
  ⟨3718441,3989200⟩,
  ⟨3718392,3989155⟩,
  ⟨3718343,3989110⟩,
  ⟨3718295,3989065⟩,
  ⟨3718246,3989020⟩,
  ⟨3718197,3988974⟩,
  ⟨3718148,3988929⟩,
  ⟨3718099,3988884⟩,
  ⟨3718050,3988839⟩,
  ⟨3718002,3988794⟩,
  ⟨3717953,3988749⟩,
  ⟨3717904,3988704⟩,
  ⟨3717855,3988659⟩,
  ⟨3717806,3988615⟩,
  ⟨3717757,3988570⟩,
  ⟨3717709,3988525⟩,
  ⟨3717660,3988480⟩,
  ⟨3717611,3988435⟩,
  ⟨3717562,3988390⟩,
  ⟨3717513,3988345⟩,
  ⟨3717465,3988300⟩,
  ⟨3717416,3988255⟩,
  ⟨3717367,3988210⟩,
  ⟨3717318,3988165⟩
]

theorem screenB552400Block10528_10560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10528 screenB552400Boundary10560 screenB552400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10528 screenB552400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10560_10592 : List CellEndpoint := [
  ⟨3717270,3988120⟩,
  ⟨3717221,3988075⟩,
  ⟨3717172,3988030⟩,
  ⟨3717123,3987985⟩,
  ⟨3717074,3987940⟩,
  ⟨3717026,3987895⟩,
  ⟨3716977,3987850⟩,
  ⟨3716928,3987805⟩,
  ⟨3716879,3987761⟩,
  ⟨3716831,3987716⟩,
  ⟨3716782,3987671⟩,
  ⟨3716733,3987626⟩,
  ⟨3716685,3987581⟩,
  ⟨3716636,3987536⟩,
  ⟨3716587,3987491⟩,
  ⟨3716538,3987446⟩,
  ⟨3716490,3987401⟩,
  ⟨3716441,3987356⟩,
  ⟨3716392,3987312⟩,
  ⟨3716343,3987267⟩,
  ⟨3716295,3987222⟩,
  ⟨3716246,3987177⟩,
  ⟨3716197,3987132⟩,
  ⟨3716149,3987087⟩,
  ⟨3716100,3987042⟩,
  ⟨3716051,3986998⟩,
  ⟨3716003,3986953⟩,
  ⟨3715954,3986908⟩,
  ⟨3715905,3986863⟩,
  ⟨3715857,3986818⟩,
  ⟨3715808,3986773⟩,
  ⟨3715759,3986729⟩
]

theorem screenB552400Block10560_10592 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10560 screenB552400Boundary10592 screenB552400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10560 screenB552400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10592_10624 : List CellEndpoint := [
  ⟨3715711,3986684⟩,
  ⟨3715662,3986639⟩,
  ⟨3715613,3986594⟩,
  ⟨3715565,3986549⟩,
  ⟨3715516,3986505⟩,
  ⟨3715467,3986460⟩,
  ⟨3715419,3986415⟩,
  ⟨3715370,3986370⟩,
  ⟨3715321,3986325⟩,
  ⟨3715273,3986281⟩,
  ⟨3715224,3986236⟩,
  ⟨3715176,3986191⟩,
  ⟨3715127,3986146⟩,
  ⟨3715078,3986101⟩,
  ⟨3715030,3986057⟩,
  ⟨3714981,3986012⟩,
  ⟨3714933,3985967⟩,
  ⟨3714884,3985922⟩,
  ⟨3714835,3985878⟩,
  ⟨3714787,3985833⟩,
  ⟨3714738,3985788⟩,
  ⟨3714690,3985743⟩,
  ⟨3714641,3985699⟩,
  ⟨3714593,3985654⟩,
  ⟨3714544,3985609⟩,
  ⟨3714495,3985564⟩,
  ⟨3714447,3985520⟩,
  ⟨3714398,3985475⟩,
  ⟨3714350,3985430⟩,
  ⟨3714301,3985386⟩,
  ⟨3714253,3985341⟩,
  ⟨3714204,3985296⟩
]

theorem screenB552400Block10592_10624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10592 screenB552400Boundary10624 screenB552400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10592 screenB552400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10624_10656 : List CellEndpoint := [
  ⟨3714156,3985251⟩,
  ⟨3714107,3985207⟩,
  ⟨3714058,3985162⟩,
  ⟨3714010,3985117⟩,
  ⟨3713961,3985073⟩,
  ⟨3713913,3985028⟩,
  ⟨3713864,3984983⟩,
  ⟨3713816,3984939⟩,
  ⟨3713767,3984894⟩,
  ⟨3713719,3984849⟩,
  ⟨3713670,3984805⟩,
  ⟨3713622,3984760⟩,
  ⟨3713573,3984715⟩,
  ⟨3713525,3984671⟩,
  ⟨3713476,3984626⟩,
  ⟨3713428,3984581⟩,
  ⟨3713379,3984537⟩,
  ⟨3713331,3984492⟩,
  ⟨3713282,3984447⟩,
  ⟨3713234,3984403⟩,
  ⟨3713186,3984358⟩,
  ⟨3713137,3984314⟩,
  ⟨3713089,3984269⟩,
  ⟨3713040,3984224⟩,
  ⟨3712992,3984180⟩,
  ⟨3712943,3984135⟩,
  ⟨3712895,3984091⟩,
  ⟨3712846,3984046⟩,
  ⟨3712798,3984001⟩,
  ⟨3712750,3983957⟩,
  ⟨3712701,3983912⟩,
  ⟨3712653,3983868⟩
]

theorem screenB552400Block10624_10656 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10624 screenB552400Boundary10656 screenB552400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10624 screenB552400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10656_10688 : List CellEndpoint := [
  ⟨3712604,3983823⟩,
  ⟨3712556,3983778⟩,
  ⟨3712507,3983734⟩,
  ⟨3712459,3983689⟩,
  ⟨3712411,3983645⟩,
  ⟨3712362,3983600⟩,
  ⟨3712314,3983556⟩,
  ⟨3712265,3983511⟩,
  ⟨3712217,3983466⟩,
  ⟨3712169,3983422⟩,
  ⟨3712120,3983377⟩,
  ⟨3712072,3983333⟩,
  ⟨3712024,3983288⟩,
  ⟨3711975,3983244⟩,
  ⟨3711927,3983199⟩,
  ⟨3711879,3983155⟩,
  ⟨3711830,3983110⟩,
  ⟨3711782,3983066⟩,
  ⟨3711733,3983021⟩,
  ⟨3711685,3982977⟩,
  ⟨3711637,3982932⟩,
  ⟨3711588,3982888⟩,
  ⟨3711540,3982843⟩,
  ⟨3711492,3982799⟩,
  ⟨3711443,3982754⟩,
  ⟨3711395,3982710⟩,
  ⟨3711347,3982665⟩,
  ⟨3711298,3982621⟩,
  ⟨3711250,3982576⟩,
  ⟨3711202,3982532⟩,
  ⟨3711154,3982487⟩,
  ⟨3711105,3982443⟩
]

theorem screenB552400Block10656_10688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10656 screenB552400Boundary10688 screenB552400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10656 screenB552400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10688_10720 : List CellEndpoint := [
  ⟨3711057,3982398⟩,
  ⟨3711009,3982354⟩,
  ⟨3710960,3982309⟩,
  ⟨3710912,3982265⟩,
  ⟨3710864,3982221⟩,
  ⟨3710815,3982176⟩,
  ⟨3710767,3982132⟩,
  ⟨3710719,3982087⟩,
  ⟨3710671,3982043⟩,
  ⟨3710622,3981998⟩,
  ⟨3710574,3981954⟩,
  ⟨3710526,3981910⟩,
  ⟨3710477,3981865⟩,
  ⟨3710429,3981821⟩,
  ⟨3710381,3981776⟩,
  ⟨3710333,3981732⟩,
  ⟨3710284,3981687⟩,
  ⟨3710236,3981643⟩,
  ⟨3710188,3981599⟩,
  ⟨3710140,3981554⟩,
  ⟨3710092,3981510⟩,
  ⟨3710043,3981466⟩,
  ⟨3709995,3981421⟩,
  ⟨3709947,3981377⟩,
  ⟨3709899,3981332⟩,
  ⟨3709850,3981288⟩,
  ⟨3709802,3981244⟩,
  ⟨3709754,3981199⟩,
  ⟨3709706,3981155⟩,
  ⟨3709658,3981111⟩,
  ⟨3709609,3981066⟩,
  ⟨3709561,3981022⟩
]

theorem screenB552400Block10688_10720 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10688 screenB552400Boundary10720 screenB552400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10688 screenB552400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10720_10752 : List CellEndpoint := [
  ⟨3709513,3980978⟩,
  ⟨3709465,3980933⟩,
  ⟨3709417,3980889⟩,
  ⟨3709368,3980845⟩,
  ⟨3709320,3980800⟩,
  ⟨3709272,3980756⟩,
  ⟨3709224,3980712⟩,
  ⟨3709176,3980667⟩,
  ⟨3709128,3980623⟩,
  ⟨3709079,3980579⟩,
  ⟨3709031,3980534⟩,
  ⟨3708983,3980490⟩,
  ⟨3708935,3980446⟩,
  ⟨3708887,3980401⟩,
  ⟨3708839,3980357⟩,
  ⟨3708791,3980313⟩,
  ⟨3708742,3980269⟩,
  ⟨3708694,3980224⟩,
  ⟨3708646,3980180⟩,
  ⟨3708598,3980136⟩,
  ⟨3708550,3980091⟩,
  ⟨3708502,3980047⟩,
  ⟨3708454,3980003⟩,
  ⟨3708406,3979959⟩,
  ⟨3708358,3979914⟩,
  ⟨3708309,3979870⟩,
  ⟨3708261,3979826⟩,
  ⟨3708213,3979782⟩,
  ⟨3708165,3979737⟩,
  ⟨3708117,3979693⟩,
  ⟨3708069,3979649⟩,
  ⟨3708021,3979605⟩
]

theorem screenB552400Block10720_10752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10720 screenB552400Boundary10752 screenB552400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10720 screenB552400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10752_10784 : List CellEndpoint := [
  ⟨3707973,3979560⟩,
  ⟨3707925,3979516⟩,
  ⟨3707877,3979472⟩,
  ⟨3707829,3979428⟩,
  ⟨3707781,3979384⟩,
  ⟨3707733,3979339⟩,
  ⟨3707685,3979295⟩,
  ⟨3707637,3979251⟩,
  ⟨3707588,3979207⟩,
  ⟨3707540,3979163⟩,
  ⟨3707492,3979118⟩,
  ⟨3707444,3979074⟩,
  ⟨3707396,3979030⟩,
  ⟨3707348,3978986⟩,
  ⟨3707300,3978942⟩,
  ⟨3707252,3978898⟩,
  ⟨3707204,3978853⟩,
  ⟨3707156,3978809⟩,
  ⟨3707108,3978765⟩,
  ⟨3707060,3978721⟩,
  ⟨3707012,3978677⟩,
  ⟨3706964,3978633⟩,
  ⟨3706916,3978588⟩,
  ⟨3706868,3978544⟩,
  ⟨3706820,3978500⟩,
  ⟨3706772,3978456⟩,
  ⟨3706724,3978412⟩,
  ⟨3706676,3978368⟩,
  ⟨3706628,3978324⟩,
  ⟨3706581,3978280⟩,
  ⟨3706533,3978235⟩,
  ⟨3706485,3978191⟩
]

theorem screenB552400Block10752_10784 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10752 screenB552400Boundary10784 screenB552400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10752 screenB552400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10784_10816 : List CellEndpoint := [
  ⟨3706437,3978147⟩,
  ⟨3706389,3978103⟩,
  ⟨3706341,3978059⟩,
  ⟨3706293,3978015⟩,
  ⟨3706245,3977971⟩,
  ⟨3706197,3977927⟩,
  ⟨3706149,3977883⟩,
  ⟨3706101,3977839⟩,
  ⟨3706053,3977794⟩,
  ⟨3706005,3977750⟩,
  ⟨3705957,3977706⟩,
  ⟨3705909,3977662⟩,
  ⟨3705862,3977618⟩,
  ⟨3705814,3977574⟩,
  ⟨3705766,3977530⟩,
  ⟨3705718,3977486⟩,
  ⟨3705670,3977442⟩,
  ⟨3705622,3977398⟩,
  ⟨3705574,3977354⟩,
  ⟨3705526,3977310⟩,
  ⟨3705478,3977266⟩,
  ⟨3705430,3977222⟩,
  ⟨3705383,3977178⟩,
  ⟨3705335,3977134⟩,
  ⟨3705287,3977090⟩,
  ⟨3705239,3977046⟩,
  ⟨3705191,3977002⟩,
  ⟨3705143,3976958⟩,
  ⟨3705095,3976914⟩,
  ⟨3705048,3976870⟩,
  ⟨3705000,3976826⟩,
  ⟨3704952,3976782⟩
]

theorem screenB552400Block10784_10816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10784 screenB552400Boundary10816 screenB552400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10784 screenB552400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10816_10848 : List CellEndpoint := [
  ⟨3704904,3976738⟩,
  ⟨3704856,3976694⟩,
  ⟨3704808,3976650⟩,
  ⟨3704761,3976606⟩,
  ⟨3704713,3976562⟩,
  ⟨3704665,3976518⟩,
  ⟨3704617,3976474⟩,
  ⟨3704569,3976430⟩,
  ⟨3704521,3976386⟩,
  ⟨3704474,3976342⟩,
  ⟨3704426,3976298⟩,
  ⟨3704378,3976254⟩,
  ⟨3704330,3976210⟩,
  ⟨3704282,3976166⟩,
  ⟨3704235,3976122⟩,
  ⟨3704187,3976078⟩,
  ⟨3704139,3976034⟩,
  ⟨3704091,3975990⟩,
  ⟨3704043,3975946⟩,
  ⟨3703996,3975902⟩,
  ⟨3703948,3975859⟩,
  ⟨3703900,3975815⟩,
  ⟨3703852,3975771⟩,
  ⟨3703805,3975727⟩,
  ⟨3703757,3975683⟩,
  ⟨3703709,3975639⟩,
  ⟨3703661,3975595⟩,
  ⟨3703614,3975551⟩,
  ⟨3703566,3975507⟩,
  ⟨3703518,3975463⟩,
  ⟨3703470,3975420⟩,
  ⟨3703423,3975376⟩
]

theorem screenB552400Block10816_10848 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10816 screenB552400Boundary10848 screenB552400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10816 screenB552400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10848_10880 : List CellEndpoint := [
  ⟨3703375,3975332⟩,
  ⟨3703327,3975288⟩,
  ⟨3703279,3975244⟩,
  ⟨3703232,3975200⟩,
  ⟨3703184,3975156⟩,
  ⟨3703136,3975112⟩,
  ⟨3703089,3975069⟩,
  ⟨3703041,3975025⟩,
  ⟨3702993,3974981⟩,
  ⟨3702945,3974937⟩,
  ⟨3702898,3974893⟩,
  ⟨3702850,3974849⟩,
  ⟨3702802,3974806⟩,
  ⟨3702755,3974762⟩,
  ⟨3702707,3974718⟩,
  ⟨3702659,3974674⟩,
  ⟨3702612,3974630⟩,
  ⟨3702564,3974586⟩,
  ⟨3702516,3974543⟩,
  ⟨3702469,3974499⟩,
  ⟨3702421,3974455⟩,
  ⟨3702373,3974411⟩,
  ⟨3702326,3974367⟩,
  ⟨3702278,3974324⟩,
  ⟨3702230,3974280⟩,
  ⟨3702183,3974236⟩,
  ⟨3702135,3974192⟩,
  ⟨3702087,3974148⟩,
  ⟨3702040,3974105⟩,
  ⟨3701992,3974061⟩,
  ⟨3701945,3974017⟩,
  ⟨3701897,3973973⟩
]

theorem screenB552400Block10848_10880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10848 screenB552400Boundary10880 screenB552400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10848 screenB552400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10880_10912 : List CellEndpoint := [
  ⟨3701849,3973930⟩,
  ⟨3701802,3973886⟩,
  ⟨3701754,3973842⟩,
  ⟨3701707,3973798⟩,
  ⟨3701659,3973755⟩,
  ⟨3701611,3973711⟩,
  ⟨3701564,3973667⟩,
  ⟨3701516,3973623⟩,
  ⟨3701469,3973580⟩,
  ⟨3701421,3973536⟩,
  ⟨3701373,3973492⟩,
  ⟨3701326,3973448⟩,
  ⟨3701278,3973405⟩,
  ⟨3701231,3973361⟩,
  ⟨3701183,3973317⟩,
  ⟨3701136,3973274⟩,
  ⟨3701088,3973230⟩,
  ⟨3701041,3973186⟩,
  ⟨3700993,3973143⟩,
  ⟨3700945,3973099⟩,
  ⟨3700898,3973055⟩,
  ⟨3700850,3973011⟩,
  ⟨3700803,3972968⟩,
  ⟨3700755,3972924⟩,
  ⟨3700708,3972880⟩,
  ⟨3700660,3972837⟩,
  ⟨3700613,3972793⟩,
  ⟨3700565,3972749⟩,
  ⟨3700518,3972706⟩,
  ⟨3700470,3972662⟩,
  ⟨3700423,3972618⟩,
  ⟨3700375,3972575⟩
]

theorem screenB552400Block10880_10912 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10880 screenB552400Boundary10912 screenB552400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10880 screenB552400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10912_10944 : List CellEndpoint := [
  ⟨3700328,3972531⟩,
  ⟨3700280,3972488⟩,
  ⟨3700233,3972444⟩,
  ⟨3700185,3972400⟩,
  ⟨3700138,3972357⟩,
  ⟨3700090,3972313⟩,
  ⟨3700043,3972269⟩,
  ⟨3699995,3972226⟩,
  ⟨3699948,3972182⟩,
  ⟨3699900,3972138⟩,
  ⟨3699853,3972095⟩,
  ⟨3699805,3972051⟩,
  ⟨3699758,3972008⟩,
  ⟨3699711,3971964⟩,
  ⟨3699663,3971920⟩,
  ⟨3699616,3971877⟩,
  ⟨3699568,3971833⟩,
  ⟨3699521,3971790⟩,
  ⟨3699473,3971746⟩,
  ⟨3699426,3971703⟩,
  ⟨3699378,3971659⟩,
  ⟨3699331,3971615⟩,
  ⟨3699284,3971572⟩,
  ⟨3699236,3971528⟩,
  ⟨3699189,3971485⟩,
  ⟨3699141,3971441⟩,
  ⟨3699094,3971398⟩,
  ⟨3699047,3971354⟩,
  ⟨3698999,3971310⟩,
  ⟨3698952,3971267⟩,
  ⟨3698904,3971223⟩,
  ⟨3698857,3971180⟩
]

theorem screenB552400Block10912_10944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10912 screenB552400Boundary10944 screenB552400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10912 screenB552400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10944_10976 : List CellEndpoint := [
  ⟨3698810,3971136⟩,
  ⟨3698762,3971093⟩,
  ⟨3698715,3971049⟩,
  ⟨3698667,3971006⟩,
  ⟨3698620,3970962⟩,
  ⟨3698573,3970919⟩,
  ⟨3698525,3970875⟩,
  ⟨3698478,3970832⟩,
  ⟨3698431,3970788⟩,
  ⟨3698383,3970745⟩,
  ⟨3698336,3970701⟩,
  ⟨3698289,3970658⟩,
  ⟨3698241,3970614⟩,
  ⟨3698194,3970571⟩,
  ⟨3698147,3970527⟩,
  ⟨3698099,3970484⟩,
  ⟨3698052,3970440⟩,
  ⟨3698005,3970397⟩,
  ⟨3697957,3970353⟩,
  ⟨3697910,3970310⟩,
  ⟨3697863,3970266⟩,
  ⟨3697815,3970223⟩,
  ⟨3697768,3970180⟩,
  ⟨3697721,3970136⟩,
  ⟨3697673,3970093⟩,
  ⟨3697626,3970049⟩,
  ⟨3697579,3970006⟩,
  ⟨3697531,3969962⟩,
  ⟨3697484,3969919⟩,
  ⟨3697437,3969875⟩,
  ⟨3697389,3969832⟩,
  ⟨3697342,3969789⟩
]

theorem screenB552400Block10944_10976 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10944 screenB552400Boundary10976 screenB552400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10944 screenB552400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10976_11008 : List CellEndpoint := [
  ⟨3697295,3969745⟩,
  ⟨3697248,3969702⟩,
  ⟨3697200,3969658⟩,
  ⟨3697153,3969615⟩,
  ⟨3697106,3969572⟩,
  ⟨3697058,3969528⟩,
  ⟨3697011,3969485⟩,
  ⟨3696964,3969441⟩,
  ⟨3696917,3969398⟩,
  ⟨3696869,3969355⟩,
  ⟨3696822,3969311⟩,
  ⟨3696775,3969268⟩,
  ⟨3696728,3969224⟩,
  ⟨3696680,3969181⟩,
  ⟨3696633,3969138⟩,
  ⟨3696586,3969094⟩,
  ⟨3696539,3969051⟩,
  ⟨3696492,3969008⟩,
  ⟨3696444,3968964⟩,
  ⟨3696397,3968921⟩,
  ⟨3696350,3968877⟩,
  ⟨3696303,3968834⟩,
  ⟨3696256,3968791⟩,
  ⟨3696208,3968747⟩,
  ⟨3696161,3968704⟩,
  ⟨3696114,3968661⟩,
  ⟨3696067,3968617⟩,
  ⟨3696020,3968574⟩,
  ⟨3695972,3968531⟩,
  ⟨3695925,3968488⟩,
  ⟨3695878,3968444⟩,
  ⟨3695831,3968401⟩
]

theorem screenB552400Block10976_11008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10976 screenB552400Boundary11008 screenB552400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 10976 screenB552400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11008_11040 : List CellEndpoint := [
  ⟨3695784,3968358⟩,
  ⟨3695736,3968314⟩,
  ⟨3695689,3968271⟩,
  ⟨3695642,3968228⟩,
  ⟨3695595,3968184⟩,
  ⟨3695548,3968141⟩,
  ⟨3695501,3968098⟩,
  ⟨3695454,3968055⟩,
  ⟨3695406,3968011⟩,
  ⟨3695359,3967968⟩,
  ⟨3695312,3967925⟩,
  ⟨3695265,3967881⟩,
  ⟨3695218,3967838⟩,
  ⟨3695171,3967795⟩,
  ⟨3695124,3967752⟩,
  ⟨3695077,3967708⟩,
  ⟨3695029,3967665⟩,
  ⟨3694982,3967622⟩,
  ⟨3694935,3967579⟩,
  ⟨3694888,3967535⟩,
  ⟨3694841,3967492⟩,
  ⟨3694794,3967449⟩,
  ⟨3694747,3967406⟩,
  ⟨3694700,3967362⟩,
  ⟨3694653,3967319⟩,
  ⟨3694606,3967276⟩,
  ⟨3694558,3967233⟩,
  ⟨3694511,3967190⟩,
  ⟨3694464,3967146⟩,
  ⟨3694417,3967103⟩,
  ⟨3694370,3967060⟩,
  ⟨3694323,3967017⟩
]

theorem screenB552400Block11008_11040 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11008 screenB552400Boundary11040 screenB552400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11008 screenB552400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11040_11072 : List CellEndpoint := [
  ⟨3694276,3966974⟩,
  ⟨3694229,3966930⟩,
  ⟨3694182,3966887⟩,
  ⟨3694135,3966844⟩,
  ⟨3694088,3966801⟩,
  ⟨3694041,3966758⟩,
  ⟨3693994,3966714⟩,
  ⟨3693947,3966671⟩,
  ⟨3693900,3966628⟩,
  ⟨3693853,3966585⟩,
  ⟨3693806,3966542⟩,
  ⟨3693759,3966499⟩,
  ⟨3693712,3966456⟩,
  ⟨3693665,3966412⟩,
  ⟨3693618,3966369⟩,
  ⟨3693571,3966326⟩,
  ⟨3693524,3966283⟩,
  ⟨3693477,3966240⟩,
  ⟨3693430,3966197⟩,
  ⟨3693383,3966154⟩,
  ⟨3693336,3966110⟩,
  ⟨3693289,3966067⟩,
  ⟨3693242,3966024⟩,
  ⟨3693195,3965981⟩,
  ⟨3693148,3965938⟩,
  ⟨3693101,3965895⟩,
  ⟨3693054,3965852⟩,
  ⟨3693007,3965809⟩,
  ⟨3692960,3965766⟩,
  ⟨3692913,3965722⟩,
  ⟨3692866,3965679⟩,
  ⟨3692819,3965636⟩
]

theorem screenB552400Block11040_11072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11040 screenB552400Boundary11072 screenB552400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11040 screenB552400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11072_11104 : List CellEndpoint := [
  ⟨3692772,3965593⟩,
  ⟨3692725,3965550⟩,
  ⟨3692678,3965507⟩,
  ⟨3692631,3965464⟩,
  ⟨3692584,3965421⟩,
  ⟨3692537,3965378⟩,
  ⟨3692491,3965335⟩,
  ⟨3692444,3965292⟩,
  ⟨3692397,3965249⟩,
  ⟨3692350,3965206⟩,
  ⟨3692303,3965163⟩,
  ⟨3692256,3965119⟩,
  ⟨3692209,3965076⟩,
  ⟨3692162,3965033⟩,
  ⟨3692115,3964990⟩,
  ⟨3692068,3964947⟩,
  ⟨3692021,3964904⟩,
  ⟨3691975,3964861⟩,
  ⟨3691928,3964818⟩,
  ⟨3691881,3964775⟩,
  ⟨3691834,3964732⟩,
  ⟨3691787,3964689⟩,
  ⟨3691740,3964646⟩,
  ⟨3691693,3964603⟩,
  ⟨3691646,3964560⟩,
  ⟨3691600,3964517⟩,
  ⟨3691553,3964474⟩,
  ⟨3691506,3964431⟩,
  ⟨3691459,3964388⟩,
  ⟨3691412,3964345⟩,
  ⟨3691365,3964302⟩,
  ⟨3691318,3964259⟩
]

theorem screenB552400Block11072_11104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11072 screenB552400Boundary11104 screenB552400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11072 screenB552400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11104_11136 : List CellEndpoint := [
  ⟨3691272,3964216⟩,
  ⟨3691225,3964173⟩,
  ⟨3691178,3964130⟩,
  ⟨3691131,3964087⟩,
  ⟨3691084,3964044⟩,
  ⟨3691037,3964002⟩,
  ⟨3690991,3963959⟩,
  ⟨3690944,3963916⟩,
  ⟨3690897,3963873⟩,
  ⟨3690850,3963830⟩,
  ⟨3690803,3963787⟩,
  ⟨3690757,3963744⟩,
  ⟨3690710,3963701⟩,
  ⟨3690663,3963658⟩,
  ⟨3690616,3963615⟩,
  ⟨3690569,3963572⟩,
  ⟨3690523,3963529⟩,
  ⟨3690476,3963486⟩,
  ⟨3690429,3963443⟩,
  ⟨3690382,3963400⟩,
  ⟨3690335,3963358⟩,
  ⟨3690289,3963315⟩,
  ⟨3690242,3963272⟩,
  ⟨3690195,3963229⟩,
  ⟨3690148,3963186⟩,
  ⟨3690102,3963143⟩,
  ⟨3690055,3963100⟩,
  ⟨3690008,3963057⟩,
  ⟨3689961,3963014⟩,
  ⟨3689915,3962972⟩,
  ⟨3689868,3962929⟩,
  ⟨3689821,3962886⟩
]

theorem screenB552400Block11104_11136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11104 screenB552400Boundary11136 screenB552400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11104 screenB552400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11136_11168 : List CellEndpoint := [
  ⟨3689774,3962843⟩,
  ⟨3689728,3962800⟩,
  ⟨3689681,3962757⟩,
  ⟨3689634,3962714⟩,
  ⟨3689587,3962672⟩,
  ⟨3689541,3962629⟩,
  ⟨3689494,3962586⟩,
  ⟨3689447,3962543⟩,
  ⟨3689401,3962500⟩,
  ⟨3689354,3962457⟩,
  ⟨3689307,3962415⟩,
  ⟨3689260,3962372⟩,
  ⟨3689214,3962329⟩,
  ⟨3689167,3962286⟩,
  ⟨3689120,3962243⟩,
  ⟨3689074,3962200⟩,
  ⟨3689027,3962158⟩,
  ⟨3688980,3962115⟩,
  ⟨3688934,3962072⟩,
  ⟨3688887,3962029⟩,
  ⟨3688840,3961986⟩,
  ⟨3688794,3961944⟩,
  ⟨3688747,3961901⟩,
  ⟨3688700,3961858⟩,
  ⟨3688654,3961815⟩,
  ⟨3688607,3961773⟩,
  ⟨3688560,3961730⟩,
  ⟨3688514,3961687⟩,
  ⟨3688467,3961644⟩,
  ⟨3688421,3961601⟩,
  ⟨3688374,3961559⟩,
  ⟨3688327,3961516⟩
]

theorem screenB552400Block11136_11168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11136 screenB552400Boundary11168 screenB552400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11136 screenB552400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11168_11200 : List CellEndpoint := [
  ⟨3688281,3961473⟩,
  ⟨3688234,3961430⟩,
  ⟨3688187,3961388⟩,
  ⟨3688141,3961345⟩,
  ⟨3688094,3961302⟩,
  ⟨3688048,3961259⟩,
  ⟨3688001,3961217⟩,
  ⟨3687954,3961174⟩,
  ⟨3687908,3961131⟩,
  ⟨3687861,3961089⟩,
  ⟨3687815,3961046⟩,
  ⟨3687768,3961003⟩,
  ⟨3687721,3960960⟩,
  ⟨3687675,3960918⟩,
  ⟨3687628,3960875⟩,
  ⟨3687582,3960832⟩,
  ⟨3687535,3960790⟩,
  ⟨3687489,3960747⟩,
  ⟨3687442,3960704⟩,
  ⟨3687396,3960662⟩,
  ⟨3687349,3960619⟩,
  ⟨3687302,3960576⟩,
  ⟨3687256,3960533⟩,
  ⟨3687209,3960491⟩,
  ⟨3687163,3960448⟩,
  ⟨3687116,3960405⟩,
  ⟨3687070,3960363⟩,
  ⟨3687023,3960320⟩,
  ⟨3686977,3960277⟩,
  ⟨3686930,3960235⟩,
  ⟨3686884,3960192⟩,
  ⟨3686837,3960150⟩
]

theorem screenB552400Block11168_11200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11168 screenB552400Boundary11200 screenB552400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11168 screenB552400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11200_11232 : List CellEndpoint := [
  ⟨3686790,3960107⟩,
  ⟨3686744,3960064⟩,
  ⟨3686697,3960022⟩,
  ⟨3686651,3959979⟩,
  ⟨3686604,3959936⟩,
  ⟨3686558,3959894⟩,
  ⟨3686511,3959851⟩,
  ⟨3686465,3959808⟩,
  ⟨3686418,3959766⟩,
  ⟨3686372,3959723⟩,
  ⟨3686325,3959681⟩,
  ⟨3686279,3959638⟩,
  ⟨3686233,3959595⟩,
  ⟨3686186,3959553⟩,
  ⟨3686140,3959510⟩,
  ⟨3686093,3959468⟩,
  ⟨3686047,3959425⟩,
  ⟨3686000,3959382⟩,
  ⟨3685954,3959340⟩,
  ⟨3685907,3959297⟩,
  ⟨3685861,3959255⟩,
  ⟨3685814,3959212⟩,
  ⟨3685768,3959170⟩,
  ⟨3685721,3959127⟩,
  ⟨3685675,3959084⟩,
  ⟨3685629,3959042⟩,
  ⟨3685582,3958999⟩,
  ⟨3685536,3958957⟩,
  ⟨3685489,3958914⟩,
  ⟨3685443,3958872⟩,
  ⟨3685396,3958829⟩,
  ⟨3685350,3958787⟩
]

theorem screenB552400Block11200_11232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11200 screenB552400Boundary11232 screenB552400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11200 screenB552400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows11232_11264 : List CellEndpoint := [
  ⟨3685304,3958744⟩,
  ⟨3685257,3958701⟩,
  ⟨3685211,3958659⟩,
  ⟨3685164,3958616⟩,
  ⟨3685118,3958574⟩,
  ⟨3685072,3958531⟩,
  ⟨3685025,3958489⟩,
  ⟨3684979,3958446⟩,
  ⟨3684933,3958404⟩,
  ⟨3684886,3958361⟩,
  ⟨3684840,3958319⟩,
  ⟨3684793,3958276⟩,
  ⟨3684747,3958234⟩,
  ⟨3684701,3958191⟩,
  ⟨3684654,3958149⟩,
  ⟨3684608,3958106⟩,
  ⟨3684562,3958064⟩,
  ⟨3684515,3958021⟩,
  ⟨3684469,3957979⟩,
  ⟨3684422,3957936⟩,
  ⟨3684376,3957894⟩,
  ⟨3684330,3957852⟩,
  ⟨3684283,3957809⟩,
  ⟨3684237,3957767⟩,
  ⟨3684191,3957724⟩,
  ⟨3684144,3957682⟩,
  ⟨3684098,3957639⟩,
  ⟨3684052,3957597⟩,
  ⟨3684005,3957554⟩,
  ⟨3683959,3957512⟩,
  ⟨3683913,3957469⟩,
  ⟨3683867,3957427⟩
]

theorem screenB552400Block11232_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11232 screenB552400Boundary11264 screenB552400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 11232 screenB552400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows10240_10304 : List CellEndpoint := screenB552400Rows10240_10272++screenB552400Rows10272_10304
theorem screenB552400Block10240_10304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary10304 screenB552400Rows10240_10304 :=
  screenB552400Block10240_10272.append screenB552400Block10272_10304

def screenB552400Rows10304_10368 : List CellEndpoint := screenB552400Rows10304_10336++screenB552400Rows10336_10368
theorem screenB552400Block10304_10368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10304 screenB552400Boundary10368 screenB552400Rows10304_10368 :=
  screenB552400Block10304_10336.append screenB552400Block10336_10368

def screenB552400Rows10240_10368 : List CellEndpoint := screenB552400Rows10240_10304++screenB552400Rows10304_10368
theorem screenB552400Block10240_10368 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary10368 screenB552400Rows10240_10368 :=
  screenB552400Block10240_10304.append screenB552400Block10304_10368

def screenB552400Rows10368_10432 : List CellEndpoint := screenB552400Rows10368_10400++screenB552400Rows10400_10432
theorem screenB552400Block10368_10432 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10368 screenB552400Boundary10432 screenB552400Rows10368_10432 :=
  screenB552400Block10368_10400.append screenB552400Block10400_10432

def screenB552400Rows10432_10496 : List CellEndpoint := screenB552400Rows10432_10464++screenB552400Rows10464_10496
theorem screenB552400Block10432_10496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10432 screenB552400Boundary10496 screenB552400Rows10432_10496 :=
  screenB552400Block10432_10464.append screenB552400Block10464_10496

def screenB552400Rows10368_10496 : List CellEndpoint := screenB552400Rows10368_10432++screenB552400Rows10432_10496
theorem screenB552400Block10368_10496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10368 screenB552400Boundary10496 screenB552400Rows10368_10496 :=
  screenB552400Block10368_10432.append screenB552400Block10432_10496

def screenB552400Rows10240_10496 : List CellEndpoint := screenB552400Rows10240_10368++screenB552400Rows10368_10496
theorem screenB552400Block10240_10496 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary10496 screenB552400Rows10240_10496 :=
  screenB552400Block10240_10368.append screenB552400Block10368_10496

def screenB552400Rows10496_10560 : List CellEndpoint := screenB552400Rows10496_10528++screenB552400Rows10528_10560
theorem screenB552400Block10496_10560 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10496 screenB552400Boundary10560 screenB552400Rows10496_10560 :=
  screenB552400Block10496_10528.append screenB552400Block10528_10560

def screenB552400Rows10560_10624 : List CellEndpoint := screenB552400Rows10560_10592++screenB552400Rows10592_10624
theorem screenB552400Block10560_10624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10560 screenB552400Boundary10624 screenB552400Rows10560_10624 :=
  screenB552400Block10560_10592.append screenB552400Block10592_10624

def screenB552400Rows10496_10624 : List CellEndpoint := screenB552400Rows10496_10560++screenB552400Rows10560_10624
theorem screenB552400Block10496_10624 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10496 screenB552400Boundary10624 screenB552400Rows10496_10624 :=
  screenB552400Block10496_10560.append screenB552400Block10560_10624

def screenB552400Rows10624_10688 : List CellEndpoint := screenB552400Rows10624_10656++screenB552400Rows10656_10688
theorem screenB552400Block10624_10688 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10624 screenB552400Boundary10688 screenB552400Rows10624_10688 :=
  screenB552400Block10624_10656.append screenB552400Block10656_10688

def screenB552400Rows10688_10752 : List CellEndpoint := screenB552400Rows10688_10720++screenB552400Rows10720_10752
theorem screenB552400Block10688_10752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10688 screenB552400Boundary10752 screenB552400Rows10688_10752 :=
  screenB552400Block10688_10720.append screenB552400Block10720_10752

def screenB552400Rows10624_10752 : List CellEndpoint := screenB552400Rows10624_10688++screenB552400Rows10688_10752
theorem screenB552400Block10624_10752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10624 screenB552400Boundary10752 screenB552400Rows10624_10752 :=
  screenB552400Block10624_10688.append screenB552400Block10688_10752

def screenB552400Rows10496_10752 : List CellEndpoint := screenB552400Rows10496_10624++screenB552400Rows10624_10752
theorem screenB552400Block10496_10752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10496 screenB552400Boundary10752 screenB552400Rows10496_10752 :=
  screenB552400Block10496_10624.append screenB552400Block10624_10752

def screenB552400Rows10240_10752 : List CellEndpoint := screenB552400Rows10240_10496++screenB552400Rows10496_10752
theorem screenB552400Block10240_10752 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary10752 screenB552400Rows10240_10752 :=
  screenB552400Block10240_10496.append screenB552400Block10496_10752

def screenB552400Rows10752_10816 : List CellEndpoint := screenB552400Rows10752_10784++screenB552400Rows10784_10816
theorem screenB552400Block10752_10816 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10752 screenB552400Boundary10816 screenB552400Rows10752_10816 :=
  screenB552400Block10752_10784.append screenB552400Block10784_10816

def screenB552400Rows10816_10880 : List CellEndpoint := screenB552400Rows10816_10848++screenB552400Rows10848_10880
theorem screenB552400Block10816_10880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10816 screenB552400Boundary10880 screenB552400Rows10816_10880 :=
  screenB552400Block10816_10848.append screenB552400Block10848_10880

def screenB552400Rows10752_10880 : List CellEndpoint := screenB552400Rows10752_10816++screenB552400Rows10816_10880
theorem screenB552400Block10752_10880 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10752 screenB552400Boundary10880 screenB552400Rows10752_10880 :=
  screenB552400Block10752_10816.append screenB552400Block10816_10880

def screenB552400Rows10880_10944 : List CellEndpoint := screenB552400Rows10880_10912++screenB552400Rows10912_10944
theorem screenB552400Block10880_10944 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10880 screenB552400Boundary10944 screenB552400Rows10880_10944 :=
  screenB552400Block10880_10912.append screenB552400Block10912_10944

def screenB552400Rows10944_11008 : List CellEndpoint := screenB552400Rows10944_10976++screenB552400Rows10976_11008
theorem screenB552400Block10944_11008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10944 screenB552400Boundary11008 screenB552400Rows10944_11008 :=
  screenB552400Block10944_10976.append screenB552400Block10976_11008

def screenB552400Rows10880_11008 : List CellEndpoint := screenB552400Rows10880_10944++screenB552400Rows10944_11008
theorem screenB552400Block10880_11008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10880 screenB552400Boundary11008 screenB552400Rows10880_11008 :=
  screenB552400Block10880_10944.append screenB552400Block10944_11008

def screenB552400Rows10752_11008 : List CellEndpoint := screenB552400Rows10752_10880++screenB552400Rows10880_11008
theorem screenB552400Block10752_11008 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10752 screenB552400Boundary11008 screenB552400Rows10752_11008 :=
  screenB552400Block10752_10880.append screenB552400Block10880_11008

def screenB552400Rows11008_11072 : List CellEndpoint := screenB552400Rows11008_11040++screenB552400Rows11040_11072
theorem screenB552400Block11008_11072 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11008 screenB552400Boundary11072 screenB552400Rows11008_11072 :=
  screenB552400Block11008_11040.append screenB552400Block11040_11072

def screenB552400Rows11072_11136 : List CellEndpoint := screenB552400Rows11072_11104++screenB552400Rows11104_11136
theorem screenB552400Block11072_11136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11072 screenB552400Boundary11136 screenB552400Rows11072_11136 :=
  screenB552400Block11072_11104.append screenB552400Block11104_11136

def screenB552400Rows11008_11136 : List CellEndpoint := screenB552400Rows11008_11072++screenB552400Rows11072_11136
theorem screenB552400Block11008_11136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11008 screenB552400Boundary11136 screenB552400Rows11008_11136 :=
  screenB552400Block11008_11072.append screenB552400Block11072_11136

def screenB552400Rows11136_11200 : List CellEndpoint := screenB552400Rows11136_11168++screenB552400Rows11168_11200
theorem screenB552400Block11136_11200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11136 screenB552400Boundary11200 screenB552400Rows11136_11200 :=
  screenB552400Block11136_11168.append screenB552400Block11168_11200

def screenB552400Rows11200_11264 : List CellEndpoint := screenB552400Rows11200_11232++screenB552400Rows11232_11264
theorem screenB552400Block11200_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11200 screenB552400Boundary11264 screenB552400Rows11200_11264 :=
  screenB552400Block11200_11232.append screenB552400Block11232_11264

def screenB552400Rows11136_11264 : List CellEndpoint := screenB552400Rows11136_11200++screenB552400Rows11200_11264
theorem screenB552400Block11136_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11136 screenB552400Boundary11264 screenB552400Rows11136_11264 :=
  screenB552400Block11136_11200.append screenB552400Block11200_11264

def screenB552400Rows11008_11264 : List CellEndpoint := screenB552400Rows11008_11136++screenB552400Rows11136_11264
theorem screenB552400Block11008_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary11008 screenB552400Boundary11264 screenB552400Rows11008_11264 :=
  screenB552400Block11008_11136.append screenB552400Block11136_11264

def screenB552400Rows10752_11264 : List CellEndpoint := screenB552400Rows10752_11008++screenB552400Rows11008_11264
theorem screenB552400Block10752_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10752 screenB552400Boundary11264 screenB552400Rows10752_11264 :=
  screenB552400Block10752_11008.append screenB552400Block11008_11264

def screenB552400Rows10240_11264 : List CellEndpoint := screenB552400Rows10240_10752++screenB552400Rows10752_11264
theorem screenB552400Block10240_11264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary10240 screenB552400Boundary11264 screenB552400Rows10240_11264 :=
  screenB552400Block10240_10752.append screenB552400Block10752_11264

end V8.RealModel.ScreenGrid
