import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows13312_13344 : List CellEndpoint := [
  ⟨3595179,3876811⟩,
  ⟨3595139,3876775⟩,
  ⟨3595098,3876738⟩,
  ⟨3595057,3876702⟩,
  ⟨3595017,3876665⟩,
  ⟨3594976,3876629⟩,
  ⟨3594936,3876592⟩,
  ⟨3594895,3876555⟩,
  ⟨3594855,3876519⟩,
  ⟨3594814,3876482⟩,
  ⟨3594774,3876446⟩,
  ⟨3594733,3876409⟩,
  ⟨3594693,3876373⟩,
  ⟨3594652,3876336⟩,
  ⟨3594611,3876300⟩,
  ⟨3594571,3876263⟩,
  ⟨3594530,3876227⟩,
  ⟨3594490,3876190⟩,
  ⟨3594449,3876154⟩,
  ⟨3594409,3876117⟩,
  ⟨3594368,3876081⟩,
  ⟨3594328,3876044⟩,
  ⟨3594287,3876007⟩,
  ⟨3594247,3875971⟩,
  ⟨3594206,3875934⟩,
  ⟨3594166,3875898⟩,
  ⟨3594125,3875861⟩,
  ⟨3594085,3875825⟩,
  ⟨3594044,3875788⟩,
  ⟨3594004,3875752⟩,
  ⟨3593963,3875715⟩,
  ⟨3593923,3875679⟩
]

theorem screenB552400Block13312_13344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary13344 screenB552400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13312 screenB552400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13344_13376 : List CellEndpoint := [
  ⟨3593882,3875642⟩,
  ⟨3593842,3875606⟩,
  ⟨3593801,3875569⟩,
  ⟨3593761,3875533⟩,
  ⟨3593720,3875496⟩,
  ⟨3593680,3875460⟩,
  ⟨3593639,3875424⟩,
  ⟨3593599,3875387⟩,
  ⟨3593558,3875351⟩,
  ⟨3593518,3875314⟩,
  ⟨3593477,3875278⟩,
  ⟨3593437,3875241⟩,
  ⟨3593397,3875205⟩,
  ⟨3593356,3875168⟩,
  ⟨3593316,3875132⟩,
  ⟨3593275,3875095⟩,
  ⟨3593235,3875059⟩,
  ⟨3593194,3875022⟩,
  ⟨3593154,3874986⟩,
  ⟨3593113,3874950⟩,
  ⟨3593073,3874913⟩,
  ⟨3593033,3874877⟩,
  ⟨3592992,3874840⟩,
  ⟨3592952,3874804⟩,
  ⟨3592911,3874767⟩,
  ⟨3592871,3874731⟩,
  ⟨3592830,3874694⟩,
  ⟨3592790,3874658⟩,
  ⟨3592750,3874622⟩,
  ⟨3592709,3874585⟩,
  ⟨3592669,3874549⟩,
  ⟨3592628,3874512⟩
]

theorem screenB552400Block13344_13376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13344 screenB552400Boundary13376 screenB552400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13344 screenB552400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13376_13408 : List CellEndpoint := [
  ⟨3592588,3874476⟩,
  ⟨3592547,3874440⟩,
  ⟨3592507,3874403⟩,
  ⟨3592467,3874367⟩,
  ⟨3592426,3874330⟩,
  ⟨3592386,3874294⟩,
  ⟨3592345,3874257⟩,
  ⟨3592305,3874221⟩,
  ⟨3592265,3874185⟩,
  ⟨3592224,3874148⟩,
  ⟨3592184,3874112⟩,
  ⟨3592144,3874076⟩,
  ⟨3592103,3874039⟩,
  ⟨3592063,3874003⟩,
  ⟨3592022,3873966⟩,
  ⟨3591982,3873930⟩,
  ⟨3591942,3873894⟩,
  ⟨3591901,3873857⟩,
  ⟨3591861,3873821⟩,
  ⟨3591821,3873784⟩,
  ⟨3591780,3873748⟩,
  ⟨3591740,3873712⟩,
  ⟨3591699,3873675⟩,
  ⟨3591659,3873639⟩,
  ⟨3591619,3873603⟩,
  ⟨3591578,3873566⟩,
  ⟨3591538,3873530⟩,
  ⟨3591498,3873494⟩,
  ⟨3591457,3873457⟩,
  ⟨3591417,3873421⟩,
  ⟨3591377,3873385⟩,
  ⟨3591336,3873348⟩
]

theorem screenB552400Block13376_13408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13376 screenB552400Boundary13408 screenB552400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13376 screenB552400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13408_13440 : List CellEndpoint := [
  ⟨3591296,3873312⟩,
  ⟨3591256,3873276⟩,
  ⟨3591215,3873239⟩,
  ⟨3591175,3873203⟩,
  ⟨3591135,3873167⟩,
  ⟨3591094,3873130⟩,
  ⟨3591054,3873094⟩,
  ⟨3591014,3873058⟩,
  ⟨3590973,3873021⟩,
  ⟨3590933,3872985⟩,
  ⟨3590893,3872949⟩,
  ⟨3590852,3872912⟩,
  ⟨3590812,3872876⟩,
  ⟨3590772,3872840⟩,
  ⟨3590732,3872803⟩,
  ⟨3590691,3872767⟩,
  ⟨3590651,3872731⟩,
  ⟨3590611,3872694⟩,
  ⟨3590570,3872658⟩,
  ⟨3590530,3872622⟩,
  ⟨3590490,3872586⟩,
  ⟨3590449,3872549⟩,
  ⟨3590409,3872513⟩,
  ⟨3590369,3872477⟩,
  ⟨3590329,3872440⟩,
  ⟨3590288,3872404⟩,
  ⟨3590248,3872368⟩,
  ⟨3590208,3872332⟩,
  ⟨3590167,3872295⟩,
  ⟨3590127,3872259⟩,
  ⟨3590087,3872223⟩,
  ⟨3590047,3872187⟩
]

theorem screenB552400Block13408_13440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13408 screenB552400Boundary13440 screenB552400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13408 screenB552400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13440_13472 : List CellEndpoint := [
  ⟨3590006,3872150⟩,
  ⟨3589966,3872114⟩,
  ⟨3589926,3872078⟩,
  ⟨3589886,3872042⟩,
  ⟨3589845,3872005⟩,
  ⟨3589805,3871969⟩,
  ⟨3589765,3871933⟩,
  ⟨3589725,3871897⟩,
  ⟨3589684,3871860⟩,
  ⟨3589644,3871824⟩,
  ⟨3589604,3871788⟩,
  ⟨3589564,3871752⟩,
  ⟨3589523,3871715⟩,
  ⟨3589483,3871679⟩,
  ⟨3589443,3871643⟩,
  ⟨3589403,3871607⟩,
  ⟨3589363,3871570⟩,
  ⟨3589322,3871534⟩,
  ⟨3589282,3871498⟩,
  ⟨3589242,3871462⟩,
  ⟨3589202,3871426⟩,
  ⟨3589161,3871389⟩,
  ⟨3589121,3871353⟩,
  ⟨3589081,3871317⟩,
  ⟨3589041,3871281⟩,
  ⟨3589001,3871245⟩,
  ⟨3588960,3871208⟩,
  ⟨3588920,3871172⟩,
  ⟨3588880,3871136⟩,
  ⟨3588840,3871100⟩,
  ⟨3588800,3871064⟩,
  ⟨3588759,3871027⟩
]

theorem screenB552400Block13440_13472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13440 screenB552400Boundary13472 screenB552400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13440 screenB552400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13472_13504 : List CellEndpoint := [
  ⟨3588719,3870991⟩,
  ⟨3588679,3870955⟩,
  ⟨3588639,3870919⟩,
  ⟨3588599,3870883⟩,
  ⟨3588558,3870846⟩,
  ⟨3588518,3870810⟩,
  ⟨3588478,3870774⟩,
  ⟨3588438,3870738⟩,
  ⟨3588398,3870702⟩,
  ⟨3588358,3870666⟩,
  ⟨3588317,3870629⟩,
  ⟨3588277,3870593⟩,
  ⟨3588237,3870557⟩,
  ⟨3588197,3870521⟩,
  ⟨3588157,3870485⟩,
  ⟨3588117,3870449⟩,
  ⟨3588076,3870413⟩,
  ⟨3588036,3870376⟩,
  ⟨3587996,3870340⟩,
  ⟨3587956,3870304⟩,
  ⟨3587916,3870268⟩,
  ⟨3587876,3870232⟩,
  ⟨3587836,3870196⟩,
  ⟨3587796,3870160⟩,
  ⟨3587755,3870123⟩,
  ⟨3587715,3870087⟩,
  ⟨3587675,3870051⟩,
  ⟨3587635,3870015⟩,
  ⟨3587595,3869979⟩,
  ⟨3587555,3869943⟩,
  ⟨3587515,3869907⟩,
  ⟨3587475,3869871⟩
]

theorem screenB552400Block13472_13504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13472 screenB552400Boundary13504 screenB552400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13472 screenB552400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13504_13536 : List CellEndpoint := [
  ⟨3587434,3869835⟩,
  ⟨3587394,3869798⟩,
  ⟨3587354,3869762⟩,
  ⟨3587314,3869726⟩,
  ⟨3587274,3869690⟩,
  ⟨3587234,3869654⟩,
  ⟨3587194,3869618⟩,
  ⟨3587154,3869582⟩,
  ⟨3587114,3869546⟩,
  ⟨3587074,3869510⟩,
  ⟨3587033,3869474⟩,
  ⟨3586993,3869437⟩,
  ⟨3586953,3869401⟩,
  ⟨3586913,3869365⟩,
  ⟨3586873,3869329⟩,
  ⟨3586833,3869293⟩,
  ⟨3586793,3869257⟩,
  ⟨3586753,3869221⟩,
  ⟨3586713,3869185⟩,
  ⟨3586673,3869149⟩,
  ⟨3586633,3869113⟩,
  ⟨3586593,3869077⟩,
  ⟨3586553,3869041⟩,
  ⟨3586513,3869005⟩,
  ⟨3586472,3868969⟩,
  ⟨3586432,3868933⟩,
  ⟨3586392,3868896⟩,
  ⟨3586352,3868860⟩,
  ⟨3586312,3868824⟩,
  ⟨3586272,3868788⟩,
  ⟨3586232,3868752⟩,
  ⟨3586192,3868716⟩
]

theorem screenB552400Block13504_13536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13504 screenB552400Boundary13536 screenB552400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13504 screenB552400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13536_13568 : List CellEndpoint := [
  ⟨3586152,3868680⟩,
  ⟨3586112,3868644⟩,
  ⟨3586072,3868608⟩,
  ⟨3586032,3868572⟩,
  ⟨3585992,3868536⟩,
  ⟨3585952,3868500⟩,
  ⟨3585912,3868464⟩,
  ⟨3585872,3868428⟩,
  ⟨3585832,3868392⟩,
  ⟨3585792,3868356⟩,
  ⟨3585752,3868320⟩,
  ⟨3585712,3868284⟩,
  ⟨3585672,3868248⟩,
  ⟨3585632,3868212⟩,
  ⟨3585592,3868176⟩,
  ⟨3585552,3868140⟩,
  ⟨3585512,3868104⟩,
  ⟨3585472,3868068⟩,
  ⟨3585432,3868032⟩,
  ⟨3585392,3867996⟩,
  ⟨3585352,3867960⟩,
  ⟨3585312,3867924⟩,
  ⟨3585272,3867888⟩,
  ⟨3585232,3867852⟩,
  ⟨3585192,3867816⟩,
  ⟨3585152,3867780⟩,
  ⟨3585112,3867744⟩,
  ⟨3585072,3867708⟩,
  ⟨3585032,3867672⟩,
  ⟨3584992,3867636⟩,
  ⟨3584952,3867600⟩,
  ⟨3584912,3867564⟩
]

theorem screenB552400Block13536_13568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13536 screenB552400Boundary13568 screenB552400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13536 screenB552400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13568_13600 : List CellEndpoint := [
  ⟨3584872,3867528⟩,
  ⟨3584832,3867492⟩,
  ⟨3584792,3867457⟩,
  ⟨3584752,3867421⟩,
  ⟨3584712,3867385⟩,
  ⟨3584672,3867349⟩,
  ⟨3584632,3867313⟩,
  ⟨3584593,3867277⟩,
  ⟨3584553,3867241⟩,
  ⟨3584513,3867205⟩,
  ⟨3584473,3867169⟩,
  ⟨3584433,3867133⟩,
  ⟨3584393,3867097⟩,
  ⟨3584353,3867061⟩,
  ⟨3584313,3867025⟩,
  ⟨3584273,3866989⟩,
  ⟨3584233,3866953⟩,
  ⟨3584193,3866917⟩,
  ⟨3584153,3866882⟩,
  ⟨3584113,3866846⟩,
  ⟨3584073,3866810⟩,
  ⟨3584033,3866774⟩,
  ⟨3583994,3866738⟩,
  ⟨3583954,3866702⟩,
  ⟨3583914,3866666⟩,
  ⟨3583874,3866630⟩,
  ⟨3583834,3866594⟩,
  ⟨3583794,3866558⟩,
  ⟨3583754,3866523⟩,
  ⟨3583714,3866487⟩,
  ⟨3583674,3866451⟩,
  ⟨3583634,3866415⟩
]

theorem screenB552400Block13568_13600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13568 screenB552400Boundary13600 screenB552400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13568 screenB552400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13600_13632 : List CellEndpoint := [
  ⟨3583595,3866379⟩,
  ⟨3583555,3866343⟩,
  ⟨3583515,3866307⟩,
  ⟨3583475,3866271⟩,
  ⟨3583435,3866235⟩,
  ⟨3583395,3866200⟩,
  ⟨3583355,3866164⟩,
  ⟨3583315,3866128⟩,
  ⟨3583275,3866092⟩,
  ⟨3583236,3866056⟩,
  ⟨3583196,3866020⟩,
  ⟨3583156,3865984⟩,
  ⟨3583116,3865949⟩,
  ⟨3583076,3865913⟩,
  ⟨3583036,3865877⟩,
  ⟨3582996,3865841⟩,
  ⟨3582957,3865805⟩,
  ⟨3582917,3865769⟩,
  ⟨3582877,3865733⟩,
  ⟨3582837,3865698⟩,
  ⟨3582797,3865662⟩,
  ⟨3582757,3865626⟩,
  ⟨3582717,3865590⟩,
  ⟨3582678,3865554⟩,
  ⟨3582638,3865518⟩,
  ⟨3582598,3865483⟩,
  ⟨3582558,3865447⟩,
  ⟨3582518,3865411⟩,
  ⟨3582478,3865375⟩,
  ⟨3582439,3865339⟩,
  ⟨3582399,3865304⟩,
  ⟨3582359,3865268⟩
]

theorem screenB552400Block13600_13632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13600 screenB552400Boundary13632 screenB552400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13600 screenB552400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13632_13664 : List CellEndpoint := [
  ⟨3582319,3865232⟩,
  ⟨3582279,3865196⟩,
  ⟨3582240,3865160⟩,
  ⟨3582200,3865125⟩,
  ⟨3582160,3865089⟩,
  ⟨3582120,3865053⟩,
  ⟨3582080,3865017⟩,
  ⟨3582040,3864981⟩,
  ⟨3582001,3864946⟩,
  ⟨3581961,3864910⟩,
  ⟨3581921,3864874⟩,
  ⟨3581881,3864838⟩,
  ⟨3581842,3864802⟩,
  ⟨3581802,3864767⟩,
  ⟨3581762,3864731⟩,
  ⟨3581722,3864695⟩,
  ⟨3581682,3864659⟩,
  ⟨3581643,3864624⟩,
  ⟨3581603,3864588⟩,
  ⟨3581563,3864552⟩,
  ⟨3581523,3864516⟩,
  ⟨3581484,3864481⟩,
  ⟨3581444,3864445⟩,
  ⟨3581404,3864409⟩,
  ⟨3581364,3864373⟩,
  ⟨3581324,3864338⟩,
  ⟨3581285,3864302⟩,
  ⟨3581245,3864266⟩,
  ⟨3581205,3864230⟩,
  ⟨3581165,3864195⟩,
  ⟨3581126,3864159⟩,
  ⟨3581086,3864123⟩
]

theorem screenB552400Block13632_13664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13632 screenB552400Boundary13664 screenB552400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13632 screenB552400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13664_13696 : List CellEndpoint := [
  ⟨3581046,3864087⟩,
  ⟨3581006,3864052⟩,
  ⟨3580967,3864016⟩,
  ⟨3580927,3863980⟩,
  ⟨3580887,3863944⟩,
  ⟨3580848,3863909⟩,
  ⟨3580808,3863873⟩,
  ⟨3580768,3863837⟩,
  ⟨3580728,3863802⟩,
  ⟨3580689,3863766⟩,
  ⟨3580649,3863730⟩,
  ⟨3580609,3863694⟩,
  ⟨3580569,3863659⟩,
  ⟨3580530,3863623⟩,
  ⟨3580490,3863587⟩,
  ⟨3580450,3863552⟩,
  ⟨3580411,3863516⟩,
  ⟨3580371,3863480⟩,
  ⟨3580331,3863444⟩,
  ⟨3580292,3863409⟩,
  ⟨3580252,3863373⟩,
  ⟨3580212,3863337⟩,
  ⟨3580172,3863302⟩,
  ⟨3580133,3863266⟩,
  ⟨3580093,3863230⟩,
  ⟨3580053,3863195⟩,
  ⟨3580014,3863159⟩,
  ⟨3579974,3863123⟩,
  ⟨3579934,3863088⟩,
  ⟨3579895,3863052⟩,
  ⟨3579855,3863016⟩,
  ⟨3579815,3862981⟩
]

theorem screenB552400Block13664_13696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13664 screenB552400Boundary13696 screenB552400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13664 screenB552400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13696_13728 : List CellEndpoint := [
  ⟨3579776,3862945⟩,
  ⟨3579736,3862909⟩,
  ⟨3579696,3862874⟩,
  ⟨3579657,3862838⟩,
  ⟨3579617,3862802⟩,
  ⟨3579577,3862767⟩,
  ⟨3579538,3862731⟩,
  ⟨3579498,3862695⟩,
  ⟨3579458,3862660⟩,
  ⟨3579419,3862624⟩,
  ⟨3579379,3862589⟩,
  ⟨3579339,3862553⟩,
  ⟨3579300,3862517⟩,
  ⟨3579260,3862482⟩,
  ⟨3579221,3862446⟩,
  ⟨3579181,3862410⟩,
  ⟨3579141,3862375⟩,
  ⟨3579102,3862339⟩,
  ⟨3579062,3862304⟩,
  ⟨3579022,3862268⟩,
  ⟨3578983,3862232⟩,
  ⟨3578943,3862197⟩,
  ⟨3578904,3862161⟩,
  ⟨3578864,3862125⟩,
  ⟨3578824,3862090⟩,
  ⟨3578785,3862054⟩,
  ⟨3578745,3862019⟩,
  ⟨3578706,3861983⟩,
  ⟨3578666,3861947⟩,
  ⟨3578626,3861912⟩,
  ⟨3578587,3861876⟩,
  ⟨3578547,3861841⟩
]

theorem screenB552400Block13696_13728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13696 screenB552400Boundary13728 screenB552400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13696 screenB552400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13728_13760 : List CellEndpoint := [
  ⟨3578508,3861805⟩,
  ⟨3578468,3861770⟩,
  ⟨3578428,3861734⟩,
  ⟨3578389,3861698⟩,
  ⟨3578349,3861663⟩,
  ⟨3578310,3861627⟩,
  ⟨3578270,3861592⟩,
  ⟨3578230,3861556⟩,
  ⟨3578191,3861521⟩,
  ⟨3578151,3861485⟩,
  ⟨3578112,3861449⟩,
  ⟨3578072,3861414⟩,
  ⟨3578033,3861378⟩,
  ⟨3577993,3861343⟩,
  ⟨3577953,3861307⟩,
  ⟨3577914,3861272⟩,
  ⟨3577874,3861236⟩,
  ⟨3577835,3861201⟩,
  ⟨3577795,3861165⟩,
  ⟨3577756,3861129⟩,
  ⟨3577716,3861094⟩,
  ⟨3577676,3861058⟩,
  ⟨3577637,3861023⟩,
  ⟨3577597,3860987⟩,
  ⟨3577558,3860952⟩,
  ⟨3577518,3860916⟩,
  ⟨3577479,3860881⟩,
  ⟨3577439,3860845⟩,
  ⟨3577400,3860810⟩,
  ⟨3577360,3860774⟩,
  ⟨3577321,3860739⟩,
  ⟨3577281,3860703⟩
]

theorem screenB552400Block13728_13760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13728 screenB552400Boundary13760 screenB552400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13728 screenB552400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13760_13792 : List CellEndpoint := [
  ⟨3577241,3860668⟩,
  ⟨3577202,3860632⟩,
  ⟨3577162,3860597⟩,
  ⟨3577123,3860561⟩,
  ⟨3577083,3860526⟩,
  ⟨3577044,3860490⟩,
  ⟨3577004,3860455⟩,
  ⟨3576965,3860419⟩,
  ⟨3576925,3860384⟩,
  ⟨3576886,3860348⟩,
  ⟨3576846,3860313⟩,
  ⟨3576807,3860277⟩,
  ⟨3576767,3860242⟩,
  ⟨3576728,3860206⟩,
  ⟨3576688,3860171⟩,
  ⟨3576649,3860135⟩,
  ⟨3576609,3860100⟩,
  ⟨3576570,3860064⟩,
  ⟨3576530,3860029⟩,
  ⟨3576491,3859993⟩,
  ⟨3576451,3859958⟩,
  ⟨3576412,3859922⟩,
  ⟨3576372,3859887⟩,
  ⟨3576333,3859851⟩,
  ⟨3576293,3859816⟩,
  ⟨3576254,3859780⟩,
  ⟨3576215,3859745⟩,
  ⟨3576175,3859710⟩,
  ⟨3576136,3859674⟩,
  ⟨3576096,3859639⟩,
  ⟨3576057,3859603⟩,
  ⟨3576017,3859568⟩
]

theorem screenB552400Block13760_13792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13760 screenB552400Boundary13792 screenB552400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13760 screenB552400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13792_13824 : List CellEndpoint := [
  ⟨3575978,3859532⟩,
  ⟨3575938,3859497⟩,
  ⟨3575899,3859461⟩,
  ⟨3575859,3859426⟩,
  ⟨3575820,3859391⟩,
  ⟨3575781,3859355⟩,
  ⟨3575741,3859320⟩,
  ⟨3575702,3859284⟩,
  ⟨3575662,3859249⟩,
  ⟨3575623,3859214⟩,
  ⟨3575583,3859178⟩,
  ⟨3575544,3859143⟩,
  ⟨3575504,3859107⟩,
  ⟨3575465,3859072⟩,
  ⟨3575426,3859036⟩,
  ⟨3575386,3859001⟩,
  ⟨3575347,3858966⟩,
  ⟨3575307,3858930⟩,
  ⟨3575268,3858895⟩,
  ⟨3575228,3858859⟩,
  ⟨3575189,3858824⟩,
  ⟨3575150,3858789⟩,
  ⟨3575110,3858753⟩,
  ⟨3575071,3858718⟩,
  ⟨3575031,3858682⟩,
  ⟨3574992,3858647⟩,
  ⟨3574953,3858612⟩,
  ⟨3574913,3858576⟩,
  ⟨3574874,3858541⟩,
  ⟨3574834,3858506⟩,
  ⟨3574795,3858470⟩,
  ⟨3574756,3858435⟩
]

theorem screenB552400Block13792_13824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13792 screenB552400Boundary13824 screenB552400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13792 screenB552400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13824_13856 : List CellEndpoint := [
  ⟨3574716,3858399⟩,
  ⟨3574677,3858364⟩,
  ⟨3574638,3858329⟩,
  ⟨3574598,3858293⟩,
  ⟨3574559,3858258⟩,
  ⟨3574519,3858223⟩,
  ⟨3574480,3858187⟩,
  ⟨3574441,3858152⟩,
  ⟨3574401,3858117⟩,
  ⟨3574362,3858081⟩,
  ⟨3574323,3858046⟩,
  ⟨3574283,3858011⟩,
  ⟨3574244,3857975⟩,
  ⟨3574205,3857940⟩,
  ⟨3574165,3857905⟩,
  ⟨3574126,3857869⟩,
  ⟨3574087,3857834⟩,
  ⟨3574047,3857799⟩,
  ⟨3574008,3857763⟩,
  ⟨3573969,3857728⟩,
  ⟨3573929,3857693⟩,
  ⟨3573890,3857657⟩,
  ⟨3573850,3857622⟩,
  ⟨3573811,3857587⟩,
  ⟨3573772,3857551⟩,
  ⟨3573733,3857516⟩,
  ⟨3573693,3857481⟩,
  ⟨3573654,3857445⟩,
  ⟨3573615,3857410⟩,
  ⟨3573575,3857375⟩,
  ⟨3573536,3857340⟩,
  ⟨3573497,3857304⟩
]

theorem screenB552400Block13824_13856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13824 screenB552400Boundary13856 screenB552400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13824 screenB552400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13856_13888 : List CellEndpoint := [
  ⟨3573457,3857269⟩,
  ⟨3573418,3857234⟩,
  ⟨3573379,3857198⟩,
  ⟨3573339,3857163⟩,
  ⟨3573300,3857128⟩,
  ⟨3573261,3857092⟩,
  ⟨3573221,3857057⟩,
  ⟨3573182,3857022⟩,
  ⟨3573143,3856987⟩,
  ⟨3573104,3856951⟩,
  ⟨3573064,3856916⟩,
  ⟨3573025,3856881⟩,
  ⟨3572986,3856846⟩,
  ⟨3572946,3856810⟩,
  ⟨3572907,3856775⟩,
  ⟨3572868,3856740⟩,
  ⟨3572829,3856705⟩,
  ⟨3572789,3856669⟩,
  ⟨3572750,3856634⟩,
  ⟨3572711,3856599⟩,
  ⟨3572672,3856564⟩,
  ⟨3572632,3856528⟩,
  ⟨3572593,3856493⟩,
  ⟨3572554,3856458⟩,
  ⟨3572515,3856423⟩,
  ⟨3572475,3856387⟩,
  ⟨3572436,3856352⟩,
  ⟨3572397,3856317⟩,
  ⟨3572358,3856282⟩,
  ⟨3572318,3856246⟩,
  ⟨3572279,3856211⟩,
  ⟨3572240,3856176⟩
]

theorem screenB552400Block13856_13888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13856 screenB552400Boundary13888 screenB552400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13856 screenB552400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13888_13920 : List CellEndpoint := [
  ⟨3572201,3856141⟩,
  ⟨3572161,3856105⟩,
  ⟨3572122,3856070⟩,
  ⟨3572083,3856035⟩,
  ⟨3572044,3856000⟩,
  ⟨3572004,3855965⟩,
  ⟨3571965,3855929⟩,
  ⟨3571926,3855894⟩,
  ⟨3571887,3855859⟩,
  ⟨3571847,3855824⟩,
  ⟨3571808,3855789⟩,
  ⟨3571769,3855753⟩,
  ⟨3571730,3855718⟩,
  ⟨3571691,3855683⟩,
  ⟨3571651,3855648⟩,
  ⟨3571612,3855613⟩,
  ⟨3571573,3855577⟩,
  ⟨3571534,3855542⟩,
  ⟨3571495,3855507⟩,
  ⟨3571455,3855472⟩,
  ⟨3571416,3855437⟩,
  ⟨3571377,3855402⟩,
  ⟨3571338,3855366⟩,
  ⟨3571299,3855331⟩,
  ⟨3571259,3855296⟩,
  ⟨3571220,3855261⟩,
  ⟨3571181,3855226⟩,
  ⟨3571142,3855191⟩,
  ⟨3571103,3855155⟩,
  ⟨3571063,3855120⟩,
  ⟨3571024,3855085⟩,
  ⟨3570985,3855050⟩
]

theorem screenB552400Block13888_13920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13888 screenB552400Boundary13920 screenB552400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13888 screenB552400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13920_13952 : List CellEndpoint := [
  ⟨3570946,3855015⟩,
  ⟨3570907,3854980⟩,
  ⟨3570868,3854944⟩,
  ⟨3570828,3854909⟩,
  ⟨3570789,3854874⟩,
  ⟨3570750,3854839⟩,
  ⟨3570711,3854804⟩,
  ⟨3570672,3854769⟩,
  ⟨3570633,3854734⟩,
  ⟨3570593,3854698⟩,
  ⟨3570554,3854663⟩,
  ⟨3570515,3854628⟩,
  ⟨3570476,3854593⟩,
  ⟨3570437,3854558⟩,
  ⟨3570398,3854523⟩,
  ⟨3570359,3854488⟩,
  ⟨3570319,3854453⟩,
  ⟨3570280,3854418⟩,
  ⟨3570241,3854382⟩,
  ⟨3570202,3854347⟩,
  ⟨3570163,3854312⟩,
  ⟨3570124,3854277⟩,
  ⟨3570085,3854242⟩,
  ⟨3570046,3854207⟩,
  ⟨3570006,3854172⟩,
  ⟨3569967,3854137⟩,
  ⟨3569928,3854102⟩,
  ⟨3569889,3854066⟩,
  ⟨3569850,3854031⟩,
  ⟨3569811,3853996⟩,
  ⟨3569772,3853961⟩,
  ⟨3569733,3853926⟩
]

theorem screenB552400Block13920_13952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13920 screenB552400Boundary13952 screenB552400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13920 screenB552400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13952_13984 : List CellEndpoint := [
  ⟨3569694,3853891⟩,
  ⟨3569654,3853856⟩,
  ⟨3569615,3853821⟩,
  ⟨3569576,3853786⟩,
  ⟨3569537,3853751⟩,
  ⟨3569498,3853716⟩,
  ⟨3569459,3853681⟩,
  ⟨3569420,3853646⟩,
  ⟨3569381,3853611⟩,
  ⟨3569342,3853575⟩,
  ⟨3569303,3853540⟩,
  ⟨3569264,3853505⟩,
  ⟨3569225,3853470⟩,
  ⟨3569185,3853435⟩,
  ⟨3569146,3853400⟩,
  ⟨3569107,3853365⟩,
  ⟨3569068,3853330⟩,
  ⟨3569029,3853295⟩,
  ⟨3568990,3853260⟩,
  ⟨3568951,3853225⟩,
  ⟨3568912,3853190⟩,
  ⟨3568873,3853155⟩,
  ⟨3568834,3853120⟩,
  ⟨3568795,3853085⟩,
  ⟨3568756,3853050⟩,
  ⟨3568717,3853015⟩,
  ⟨3568678,3852980⟩,
  ⟨3568639,3852945⟩,
  ⟨3568600,3852910⟩,
  ⟨3568561,3852875⟩,
  ⟨3568522,3852840⟩,
  ⟨3568483,3852805⟩
]

theorem screenB552400Block13952_13984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13952 screenB552400Boundary13984 screenB552400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13952 screenB552400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13984_14016 : List CellEndpoint := [
  ⟨3568443,3852770⟩,
  ⟨3568404,3852735⟩,
  ⟨3568365,3852700⟩,
  ⟨3568326,3852665⟩,
  ⟨3568287,3852630⟩,
  ⟨3568248,3852595⟩,
  ⟨3568209,3852560⟩,
  ⟨3568170,3852525⟩,
  ⟨3568131,3852490⟩,
  ⟨3568092,3852455⟩,
  ⟨3568053,3852420⟩,
  ⟨3568014,3852385⟩,
  ⟨3567975,3852350⟩,
  ⟨3567936,3852315⟩,
  ⟨3567897,3852280⟩,
  ⟨3567858,3852245⟩,
  ⟨3567819,3852210⟩,
  ⟨3567780,3852175⟩,
  ⟨3567741,3852140⟩,
  ⟨3567702,3852105⟩,
  ⟨3567663,3852070⟩,
  ⟨3567624,3852035⟩,
  ⟨3567585,3852000⟩,
  ⟨3567546,3851965⟩,
  ⟨3567508,3851930⟩,
  ⟨3567469,3851895⟩,
  ⟨3567430,3851860⟩,
  ⟨3567391,3851825⟩,
  ⟨3567352,3851790⟩,
  ⟨3567313,3851755⟩,
  ⟨3567274,3851720⟩,
  ⟨3567235,3851686⟩
]

theorem screenB552400Block13984_14016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13984 screenB552400Boundary14016 screenB552400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 13984 screenB552400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14016_14048 : List CellEndpoint := [
  ⟨3567196,3851651⟩,
  ⟨3567157,3851616⟩,
  ⟨3567118,3851581⟩,
  ⟨3567079,3851546⟩,
  ⟨3567040,3851511⟩,
  ⟨3567001,3851476⟩,
  ⟨3566962,3851441⟩,
  ⟨3566923,3851406⟩,
  ⟨3566884,3851371⟩,
  ⟨3566845,3851336⟩,
  ⟨3566806,3851301⟩,
  ⟨3566767,3851266⟩,
  ⟨3566728,3851232⟩,
  ⟨3566689,3851197⟩,
  ⟨3566651,3851162⟩,
  ⟨3566612,3851127⟩,
  ⟨3566573,3851092⟩,
  ⟨3566534,3851057⟩,
  ⟨3566495,3851022⟩,
  ⟨3566456,3850987⟩,
  ⟨3566417,3850952⟩,
  ⟨3566378,3850917⟩,
  ⟨3566339,3850883⟩,
  ⟨3566300,3850848⟩,
  ⟨3566261,3850813⟩,
  ⟨3566222,3850778⟩,
  ⟨3566184,3850743⟩,
  ⟨3566145,3850708⟩,
  ⟨3566106,3850673⟩,
  ⟨3566067,3850638⟩,
  ⟨3566028,3850604⟩,
  ⟨3565989,3850569⟩
]

theorem screenB552400Block14016_14048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14016 screenB552400Boundary14048 screenB552400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14016 screenB552400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14048_14080 : List CellEndpoint := [
  ⟨3565950,3850534⟩,
  ⟨3565911,3850499⟩,
  ⟨3565872,3850464⟩,
  ⟨3565834,3850429⟩,
  ⟨3565795,3850394⟩,
  ⟨3565756,3850359⟩,
  ⟨3565717,3850325⟩,
  ⟨3565678,3850290⟩,
  ⟨3565639,3850255⟩,
  ⟨3565600,3850220⟩,
  ⟨3565561,3850185⟩,
  ⟨3565522,3850150⟩,
  ⟨3565484,3850116⟩,
  ⟨3565445,3850081⟩,
  ⟨3565406,3850046⟩,
  ⟨3565367,3850011⟩,
  ⟨3565328,3849976⟩,
  ⟨3565289,3849941⟩,
  ⟨3565250,3849907⟩,
  ⟨3565212,3849872⟩,
  ⟨3565173,3849837⟩,
  ⟨3565134,3849802⟩,
  ⟨3565095,3849767⟩,
  ⟨3565056,3849732⟩,
  ⟨3565017,3849698⟩,
  ⟨3564978,3849663⟩,
  ⟨3564940,3849628⟩,
  ⟨3564901,3849593⟩,
  ⟨3564862,3849558⟩,
  ⟨3564823,3849524⟩,
  ⟨3564784,3849489⟩,
  ⟨3564745,3849454⟩
]

theorem screenB552400Block14048_14080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14048 screenB552400Boundary14080 screenB552400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14048 screenB552400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14080_14112 : List CellEndpoint := [
  ⟨3564707,3849419⟩,
  ⟨3564668,3849384⟩,
  ⟨3564629,3849350⟩,
  ⟨3564590,3849315⟩,
  ⟨3564551,3849280⟩,
  ⟨3564513,3849245⟩,
  ⟨3564474,3849210⟩,
  ⟨3564435,3849176⟩,
  ⟨3564396,3849141⟩,
  ⟨3564357,3849106⟩,
  ⟨3564319,3849071⟩,
  ⟨3564280,3849037⟩,
  ⟨3564241,3849002⟩,
  ⟨3564202,3848967⟩,
  ⟨3564163,3848932⟩,
  ⟨3564125,3848897⟩,
  ⟨3564086,3848863⟩,
  ⟨3564047,3848828⟩,
  ⟨3564008,3848793⟩,
  ⟨3563969,3848758⟩,
  ⟨3563931,3848724⟩,
  ⟨3563892,3848689⟩,
  ⟨3563853,3848654⟩,
  ⟨3563814,3848619⟩,
  ⟨3563776,3848585⟩,
  ⟨3563737,3848550⟩,
  ⟨3563698,3848515⟩,
  ⟨3563659,3848480⟩,
  ⟨3563620,3848446⟩,
  ⟨3563582,3848411⟩,
  ⟨3563543,3848376⟩,
  ⟨3563504,3848342⟩
]

theorem screenB552400Block14080_14112 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14080 screenB552400Boundary14112 screenB552400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14080 screenB552400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14112_14144 : List CellEndpoint := [
  ⟨3563465,3848307⟩,
  ⟨3563427,3848272⟩,
  ⟨3563388,3848237⟩,
  ⟨3563349,3848203⟩,
  ⟨3563310,3848168⟩,
  ⟨3563272,3848133⟩,
  ⟨3563233,3848099⟩,
  ⟨3563194,3848064⟩,
  ⟨3563155,3848029⟩,
  ⟨3563117,3847994⟩,
  ⟨3563078,3847960⟩,
  ⟨3563039,3847925⟩,
  ⟨3563001,3847890⟩,
  ⟨3562962,3847856⟩,
  ⟨3562923,3847821⟩,
  ⟨3562884,3847786⟩,
  ⟨3562846,3847751⟩,
  ⟨3562807,3847717⟩,
  ⟨3562768,3847682⟩,
  ⟨3562730,3847647⟩,
  ⟨3562691,3847613⟩,
  ⟨3562652,3847578⟩,
  ⟨3562613,3847543⟩,
  ⟨3562575,3847509⟩,
  ⟨3562536,3847474⟩,
  ⟨3562497,3847439⟩,
  ⟨3562459,3847405⟩,
  ⟨3562420,3847370⟩,
  ⟨3562381,3847335⟩,
  ⟨3562343,3847301⟩,
  ⟨3562304,3847266⟩,
  ⟨3562265,3847231⟩
]

theorem screenB552400Block14112_14144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14112 screenB552400Boundary14144 screenB552400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14112 screenB552400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14144_14176 : List CellEndpoint := [
  ⟨3562226,3847197⟩,
  ⟨3562188,3847162⟩,
  ⟨3562149,3847127⟩,
  ⟨3562110,3847093⟩,
  ⟨3562072,3847058⟩,
  ⟨3562033,3847023⟩,
  ⟨3561994,3846989⟩,
  ⟨3561956,3846954⟩,
  ⟨3561917,3846920⟩,
  ⟨3561878,3846885⟩,
  ⟨3561840,3846850⟩,
  ⟨3561801,3846816⟩,
  ⟨3561762,3846781⟩,
  ⟨3561724,3846746⟩,
  ⟨3561685,3846712⟩,
  ⟨3561646,3846677⟩,
  ⟨3561608,3846642⟩,
  ⟨3561569,3846608⟩,
  ⟨3561531,3846573⟩,
  ⟨3561492,3846539⟩,
  ⟨3561453,3846504⟩,
  ⟨3561415,3846469⟩,
  ⟨3561376,3846435⟩,
  ⟨3561337,3846400⟩,
  ⟨3561299,3846366⟩,
  ⟨3561260,3846331⟩,
  ⟨3561221,3846296⟩,
  ⟨3561183,3846262⟩,
  ⟨3561144,3846227⟩,
  ⟨3561106,3846193⟩,
  ⟨3561067,3846158⟩,
  ⟨3561028,3846123⟩
]

theorem screenB552400Block14144_14176 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14144 screenB552400Boundary14176 screenB552400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14144 screenB552400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14176_14208 : List CellEndpoint := [
  ⟨3560990,3846089⟩,
  ⟨3560951,3846054⟩,
  ⟨3560912,3846020⟩,
  ⟨3560874,3845985⟩,
  ⟨3560835,3845950⟩,
  ⟨3560797,3845916⟩,
  ⟨3560758,3845881⟩,
  ⟨3560719,3845847⟩,
  ⟨3560681,3845812⟩,
  ⟨3560642,3845778⟩,
  ⟨3560604,3845743⟩,
  ⟨3560565,3845709⟩,
  ⟨3560526,3845674⟩,
  ⟨3560488,3845639⟩,
  ⟨3560449,3845605⟩,
  ⟨3560411,3845570⟩,
  ⟨3560372,3845536⟩,
  ⟨3560334,3845501⟩,
  ⟨3560295,3845467⟩,
  ⟨3560256,3845432⟩,
  ⟨3560218,3845398⟩,
  ⟨3560179,3845363⟩,
  ⟨3560141,3845328⟩,
  ⟨3560102,3845294⟩,
  ⟨3560064,3845259⟩,
  ⟨3560025,3845225⟩,
  ⟨3559986,3845190⟩,
  ⟨3559948,3845156⟩,
  ⟨3559909,3845121⟩,
  ⟨3559871,3845087⟩,
  ⟨3559832,3845052⟩,
  ⟨3559794,3845018⟩
]

theorem screenB552400Block14176_14208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14176 screenB552400Boundary14208 screenB552400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14176 screenB552400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14208_14240 : List CellEndpoint := [
  ⟨3559755,3844983⟩,
  ⟨3559717,3844949⟩,
  ⟨3559678,3844914⟩,
  ⟨3559639,3844880⟩,
  ⟨3559601,3844845⟩,
  ⟨3559562,3844811⟩,
  ⟨3559524,3844776⟩,
  ⟨3559485,3844742⟩,
  ⟨3559447,3844707⟩,
  ⟨3559408,3844673⟩,
  ⟨3559370,3844638⟩,
  ⟨3559331,3844604⟩,
  ⟨3559293,3844569⟩,
  ⟨3559254,3844535⟩,
  ⟨3559216,3844500⟩,
  ⟨3559177,3844466⟩,
  ⟨3559139,3844431⟩,
  ⟨3559100,3844397⟩,
  ⟨3559062,3844362⟩,
  ⟨3559023,3844328⟩,
  ⟨3558985,3844293⟩,
  ⟨3558946,3844259⟩,
  ⟨3558908,3844224⟩,
  ⟨3558869,3844190⟩,
  ⟨3558831,3844155⟩,
  ⟨3558792,3844121⟩,
  ⟨3558754,3844086⟩,
  ⟨3558715,3844052⟩,
  ⟨3558677,3844017⟩,
  ⟨3558638,3843983⟩,
  ⟨3558600,3843949⟩,
  ⟨3558561,3843914⟩
]

theorem screenB552400Block14208_14240 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14208 screenB552400Boundary14240 screenB552400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14208 screenB552400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14240_14272 : List CellEndpoint := [
  ⟨3558523,3843880⟩,
  ⟨3558484,3843845⟩,
  ⟨3558446,3843811⟩,
  ⟨3558407,3843776⟩,
  ⟨3558369,3843742⟩,
  ⟨3558330,3843707⟩,
  ⟨3558292,3843673⟩,
  ⟨3558253,3843639⟩,
  ⟨3558215,3843604⟩,
  ⟨3558176,3843570⟩,
  ⟨3558138,3843535⟩,
  ⟨3558099,3843501⟩,
  ⟨3558061,3843466⟩,
  ⟨3558022,3843432⟩,
  ⟨3557984,3843398⟩,
  ⟨3557946,3843363⟩,
  ⟨3557907,3843329⟩,
  ⟨3557869,3843294⟩,
  ⟨3557830,3843260⟩,
  ⟨3557792,3843226⟩,
  ⟨3557753,3843191⟩,
  ⟨3557715,3843157⟩,
  ⟨3557676,3843122⟩,
  ⟨3557638,3843088⟩,
  ⟨3557600,3843054⟩,
  ⟨3557561,3843019⟩,
  ⟨3557523,3842985⟩,
  ⟨3557484,3842950⟩,
  ⟨3557446,3842916⟩,
  ⟨3557407,3842882⟩,
  ⟨3557369,3842847⟩,
  ⟨3557331,3842813⟩
]

theorem screenB552400Block14240_14272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14240 screenB552400Boundary14272 screenB552400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14240 screenB552400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14272_14304 : List CellEndpoint := [
  ⟨3557292,3842778⟩,
  ⟨3557254,3842744⟩,
  ⟨3557215,3842710⟩,
  ⟨3557177,3842675⟩,
  ⟨3557139,3842641⟩,
  ⟨3557100,3842607⟩,
  ⟨3557062,3842572⟩,
  ⟨3557023,3842538⟩,
  ⟨3556985,3842503⟩,
  ⟨3556947,3842469⟩,
  ⟨3556908,3842435⟩,
  ⟨3556870,3842400⟩,
  ⟨3556831,3842366⟩,
  ⟨3556793,3842332⟩,
  ⟨3556755,3842297⟩,
  ⟨3556716,3842263⟩,
  ⟨3556678,3842229⟩,
  ⟨3556640,3842194⟩,
  ⟨3556601,3842160⟩,
  ⟨3556563,3842126⟩,
  ⟨3556524,3842091⟩,
  ⟨3556486,3842057⟩,
  ⟨3556448,3842023⟩,
  ⟨3556409,3841988⟩,
  ⟨3556371,3841954⟩,
  ⟨3556333,3841920⟩,
  ⟨3556294,3841885⟩,
  ⟨3556256,3841851⟩,
  ⟨3556217,3841817⟩,
  ⟨3556179,3841782⟩,
  ⟨3556141,3841748⟩,
  ⟨3556102,3841714⟩
]

theorem screenB552400Block14272_14304 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14272 screenB552400Boundary14304 screenB552400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14272 screenB552400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows14304_14336 : List CellEndpoint := [
  ⟨3556064,3841679⟩,
  ⟨3556026,3841645⟩,
  ⟨3555987,3841611⟩,
  ⟨3555949,3841576⟩,
  ⟨3555911,3841542⟩,
  ⟨3555872,3841508⟩,
  ⟨3555834,3841473⟩,
  ⟨3555796,3841439⟩,
  ⟨3555757,3841405⟩,
  ⟨3555719,3841371⟩,
  ⟨3555681,3841336⟩,
  ⟨3555642,3841302⟩,
  ⟨3555604,3841268⟩,
  ⟨3555566,3841233⟩,
  ⟨3555527,3841199⟩,
  ⟨3555489,3841165⟩,
  ⟨3555451,3841131⟩,
  ⟨3555412,3841096⟩,
  ⟨3555374,3841062⟩,
  ⟨3555336,3841028⟩,
  ⟨3555297,3840993⟩,
  ⟨3555259,3840959⟩,
  ⟨3555221,3840925⟩,
  ⟨3555183,3840891⟩,
  ⟨3555144,3840856⟩,
  ⟨3555106,3840822⟩,
  ⟨3555068,3840788⟩,
  ⟨3555029,3840754⟩,
  ⟨3554991,3840719⟩,
  ⟨3554953,3840685⟩,
  ⟨3554915,3840651⟩,
  ⟨3554876,3840617⟩
]

theorem screenB552400Block14304_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14304 screenB552400Boundary14336 screenB552400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 14304 screenB552400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows13312_13376 : List CellEndpoint := screenB552400Rows13312_13344++screenB552400Rows13344_13376
theorem screenB552400Block13312_13376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary13376 screenB552400Rows13312_13376 :=
  screenB552400Block13312_13344.append screenB552400Block13344_13376

def screenB552400Rows13376_13440 : List CellEndpoint := screenB552400Rows13376_13408++screenB552400Rows13408_13440
theorem screenB552400Block13376_13440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13376 screenB552400Boundary13440 screenB552400Rows13376_13440 :=
  screenB552400Block13376_13408.append screenB552400Block13408_13440

def screenB552400Rows13312_13440 : List CellEndpoint := screenB552400Rows13312_13376++screenB552400Rows13376_13440
theorem screenB552400Block13312_13440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary13440 screenB552400Rows13312_13440 :=
  screenB552400Block13312_13376.append screenB552400Block13376_13440

def screenB552400Rows13440_13504 : List CellEndpoint := screenB552400Rows13440_13472++screenB552400Rows13472_13504
theorem screenB552400Block13440_13504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13440 screenB552400Boundary13504 screenB552400Rows13440_13504 :=
  screenB552400Block13440_13472.append screenB552400Block13472_13504

def screenB552400Rows13504_13568 : List CellEndpoint := screenB552400Rows13504_13536++screenB552400Rows13536_13568
theorem screenB552400Block13504_13568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13504 screenB552400Boundary13568 screenB552400Rows13504_13568 :=
  screenB552400Block13504_13536.append screenB552400Block13536_13568

def screenB552400Rows13440_13568 : List CellEndpoint := screenB552400Rows13440_13504++screenB552400Rows13504_13568
theorem screenB552400Block13440_13568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13440 screenB552400Boundary13568 screenB552400Rows13440_13568 :=
  screenB552400Block13440_13504.append screenB552400Block13504_13568

def screenB552400Rows13312_13568 : List CellEndpoint := screenB552400Rows13312_13440++screenB552400Rows13440_13568
theorem screenB552400Block13312_13568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary13568 screenB552400Rows13312_13568 :=
  screenB552400Block13312_13440.append screenB552400Block13440_13568

def screenB552400Rows13568_13632 : List CellEndpoint := screenB552400Rows13568_13600++screenB552400Rows13600_13632
theorem screenB552400Block13568_13632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13568 screenB552400Boundary13632 screenB552400Rows13568_13632 :=
  screenB552400Block13568_13600.append screenB552400Block13600_13632

def screenB552400Rows13632_13696 : List CellEndpoint := screenB552400Rows13632_13664++screenB552400Rows13664_13696
theorem screenB552400Block13632_13696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13632 screenB552400Boundary13696 screenB552400Rows13632_13696 :=
  screenB552400Block13632_13664.append screenB552400Block13664_13696

def screenB552400Rows13568_13696 : List CellEndpoint := screenB552400Rows13568_13632++screenB552400Rows13632_13696
theorem screenB552400Block13568_13696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13568 screenB552400Boundary13696 screenB552400Rows13568_13696 :=
  screenB552400Block13568_13632.append screenB552400Block13632_13696

def screenB552400Rows13696_13760 : List CellEndpoint := screenB552400Rows13696_13728++screenB552400Rows13728_13760
theorem screenB552400Block13696_13760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13696 screenB552400Boundary13760 screenB552400Rows13696_13760 :=
  screenB552400Block13696_13728.append screenB552400Block13728_13760

def screenB552400Rows13760_13824 : List CellEndpoint := screenB552400Rows13760_13792++screenB552400Rows13792_13824
theorem screenB552400Block13760_13824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13760 screenB552400Boundary13824 screenB552400Rows13760_13824 :=
  screenB552400Block13760_13792.append screenB552400Block13792_13824

def screenB552400Rows13696_13824 : List CellEndpoint := screenB552400Rows13696_13760++screenB552400Rows13760_13824
theorem screenB552400Block13696_13824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13696 screenB552400Boundary13824 screenB552400Rows13696_13824 :=
  screenB552400Block13696_13760.append screenB552400Block13760_13824

def screenB552400Rows13568_13824 : List CellEndpoint := screenB552400Rows13568_13696++screenB552400Rows13696_13824
theorem screenB552400Block13568_13824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13568 screenB552400Boundary13824 screenB552400Rows13568_13824 :=
  screenB552400Block13568_13696.append screenB552400Block13696_13824

def screenB552400Rows13312_13824 : List CellEndpoint := screenB552400Rows13312_13568++screenB552400Rows13568_13824
theorem screenB552400Block13312_13824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary13824 screenB552400Rows13312_13824 :=
  screenB552400Block13312_13568.append screenB552400Block13568_13824

def screenB552400Rows13824_13888 : List CellEndpoint := screenB552400Rows13824_13856++screenB552400Rows13856_13888
theorem screenB552400Block13824_13888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13824 screenB552400Boundary13888 screenB552400Rows13824_13888 :=
  screenB552400Block13824_13856.append screenB552400Block13856_13888

def screenB552400Rows13888_13952 : List CellEndpoint := screenB552400Rows13888_13920++screenB552400Rows13920_13952
theorem screenB552400Block13888_13952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13888 screenB552400Boundary13952 screenB552400Rows13888_13952 :=
  screenB552400Block13888_13920.append screenB552400Block13920_13952

def screenB552400Rows13824_13952 : List CellEndpoint := screenB552400Rows13824_13888++screenB552400Rows13888_13952
theorem screenB552400Block13824_13952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13824 screenB552400Boundary13952 screenB552400Rows13824_13952 :=
  screenB552400Block13824_13888.append screenB552400Block13888_13952

def screenB552400Rows13952_14016 : List CellEndpoint := screenB552400Rows13952_13984++screenB552400Rows13984_14016
theorem screenB552400Block13952_14016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13952 screenB552400Boundary14016 screenB552400Rows13952_14016 :=
  screenB552400Block13952_13984.append screenB552400Block13984_14016

def screenB552400Rows14016_14080 : List CellEndpoint := screenB552400Rows14016_14048++screenB552400Rows14048_14080
theorem screenB552400Block14016_14080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14016 screenB552400Boundary14080 screenB552400Rows14016_14080 :=
  screenB552400Block14016_14048.append screenB552400Block14048_14080

def screenB552400Rows13952_14080 : List CellEndpoint := screenB552400Rows13952_14016++screenB552400Rows14016_14080
theorem screenB552400Block13952_14080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13952 screenB552400Boundary14080 screenB552400Rows13952_14080 :=
  screenB552400Block13952_14016.append screenB552400Block14016_14080

def screenB552400Rows13824_14080 : List CellEndpoint := screenB552400Rows13824_13952++screenB552400Rows13952_14080
theorem screenB552400Block13824_14080 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13824 screenB552400Boundary14080 screenB552400Rows13824_14080 :=
  screenB552400Block13824_13952.append screenB552400Block13952_14080

def screenB552400Rows14080_14144 : List CellEndpoint := screenB552400Rows14080_14112++screenB552400Rows14112_14144
theorem screenB552400Block14080_14144 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14080 screenB552400Boundary14144 screenB552400Rows14080_14144 :=
  screenB552400Block14080_14112.append screenB552400Block14112_14144

def screenB552400Rows14144_14208 : List CellEndpoint := screenB552400Rows14144_14176++screenB552400Rows14176_14208
theorem screenB552400Block14144_14208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14144 screenB552400Boundary14208 screenB552400Rows14144_14208 :=
  screenB552400Block14144_14176.append screenB552400Block14176_14208

def screenB552400Rows14080_14208 : List CellEndpoint := screenB552400Rows14080_14144++screenB552400Rows14144_14208
theorem screenB552400Block14080_14208 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14080 screenB552400Boundary14208 screenB552400Rows14080_14208 :=
  screenB552400Block14080_14144.append screenB552400Block14144_14208

def screenB552400Rows14208_14272 : List CellEndpoint := screenB552400Rows14208_14240++screenB552400Rows14240_14272
theorem screenB552400Block14208_14272 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14208 screenB552400Boundary14272 screenB552400Rows14208_14272 :=
  screenB552400Block14208_14240.append screenB552400Block14240_14272

def screenB552400Rows14272_14336 : List CellEndpoint := screenB552400Rows14272_14304++screenB552400Rows14304_14336
theorem screenB552400Block14272_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14272 screenB552400Boundary14336 screenB552400Rows14272_14336 :=
  screenB552400Block14272_14304.append screenB552400Block14304_14336

def screenB552400Rows14208_14336 : List CellEndpoint := screenB552400Rows14208_14272++screenB552400Rows14272_14336
theorem screenB552400Block14208_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14208 screenB552400Boundary14336 screenB552400Rows14208_14336 :=
  screenB552400Block14208_14272.append screenB552400Block14272_14336

def screenB552400Rows14080_14336 : List CellEndpoint := screenB552400Rows14080_14208++screenB552400Rows14208_14336
theorem screenB552400Block14080_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary14080 screenB552400Boundary14336 screenB552400Rows14080_14336 :=
  screenB552400Block14080_14208.append screenB552400Block14208_14336

def screenB552400Rows13824_14336 : List CellEndpoint := screenB552400Rows13824_14080++screenB552400Rows14080_14336
theorem screenB552400Block13824_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13824 screenB552400Boundary14336 screenB552400Rows13824_14336 :=
  screenB552400Block13824_14080.append screenB552400Block14080_14336

def screenB552400Rows13312_14336 : List CellEndpoint := screenB552400Rows13312_13824++screenB552400Rows13824_14336
theorem screenB552400Block13312_14336 : GridCertificateBlock screenB552400Parameters screenB552400Boundary13312 screenB552400Boundary14336 screenB552400Rows13312_14336 :=
  screenB552400Block13312_13824.append screenB552400Block13824_14336

end V8.RealModel.ScreenGrid
