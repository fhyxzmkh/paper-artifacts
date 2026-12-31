import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows06144_06176 : List CellEndpoint := [
  ⟨3738094,4005989⟩,
  ⟨3738012,4005912⟩,
  ⟨3737930,4005835⟩,
  ⟨3737848,4005758⟩,
  ⟨3737766,4005681⟩,
  ⟨3737684,4005605⟩,
  ⟨3737602,4005528⟩,
  ⟨3737520,4005451⟩,
  ⟨3737438,4005374⟩,
  ⟨3737357,4005297⟩,
  ⟨3737275,4005220⟩,
  ⟨3737193,4005144⟩,
  ⟨3737111,4005067⟩,
  ⟨3737029,4004990⟩,
  ⟨3736947,4004913⟩,
  ⟨3736866,4004836⟩,
  ⟨3736784,4004760⟩,
  ⟨3736702,4004683⟩,
  ⟨3736620,4004606⟩,
  ⟨3736538,4004529⟩,
  ⟨3736457,4004453⟩,
  ⟨3736375,4004376⟩,
  ⟨3736293,4004299⟩,
  ⟨3736211,4004223⟩,
  ⟨3736130,4004146⟩,
  ⟨3736048,4004069⟩,
  ⟨3735966,4003993⟩,
  ⟨3735885,4003916⟩,
  ⟨3735803,4003839⟩,
  ⟨3735721,4003763⟩,
  ⟨3735640,4003686⟩,
  ⟨3735558,4003610⟩
]

theorem screenA213700Block06144_06176 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary06176 screenA213700Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6144 screenA213700Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06176_06208 : List CellEndpoint := [
  ⟨3735477,4003533⟩,
  ⟨3735395,4003456⟩,
  ⟨3735313,4003380⟩,
  ⟨3735232,4003303⟩,
  ⟨3735150,4003227⟩,
  ⟨3735069,4003150⟩,
  ⟨3734987,4003074⟩,
  ⟨3734906,4002997⟩,
  ⟨3734824,4002921⟩,
  ⟨3734743,4002844⟩,
  ⟨3734661,4002768⟩,
  ⟨3734580,4002691⟩,
  ⟨3734498,4002615⟩,
  ⟨3734417,4002538⟩,
  ⟨3734335,4002462⟩,
  ⟨3734254,4002386⟩,
  ⟨3734172,4002309⟩,
  ⟨3734091,4002233⟩,
  ⟨3734010,4002156⟩,
  ⟨3733928,4002080⟩,
  ⟨3733847,4002004⟩,
  ⟨3733765,4001927⟩,
  ⟨3733684,4001851⟩,
  ⟨3733603,4001775⟩,
  ⟨3733521,4001698⟩,
  ⟨3733440,4001622⟩,
  ⟨3733359,4001546⟩,
  ⟨3733277,4001469⟩,
  ⟨3733196,4001393⟩,
  ⟨3733115,4001317⟩,
  ⟨3733034,4001241⟩,
  ⟨3732952,4001164⟩
]

theorem screenA213700Block06176_06208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06176 screenA213700Boundary06208 screenA213700Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6176 screenA213700Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06208_06240 : List CellEndpoint := [
  ⟨3732871,4001088⟩,
  ⟨3732790,4001012⟩,
  ⟨3732709,4000936⟩,
  ⟨3732627,4000860⟩,
  ⟨3732546,4000783⟩,
  ⟨3732465,4000707⟩,
  ⟨3732384,4000631⟩,
  ⟨3732303,4000555⟩,
  ⟨3732222,4000479⟩,
  ⟨3732140,4000403⟩,
  ⟨3732059,4000327⟩,
  ⟨3731978,4000250⟩,
  ⟨3731897,4000174⟩,
  ⟨3731816,4000098⟩,
  ⟨3731735,4000022⟩,
  ⟨3731654,3999946⟩,
  ⟨3731573,3999870⟩,
  ⟨3731492,3999794⟩,
  ⟨3731411,3999718⟩,
  ⟨3731330,3999642⟩,
  ⟨3731249,3999566⟩,
  ⟨3731168,3999490⟩,
  ⟨3731087,3999414⟩,
  ⟨3731006,3999338⟩,
  ⟨3730925,3999262⟩,
  ⟨3730844,3999186⟩,
  ⟨3730763,3999110⟩,
  ⟨3730682,3999034⟩,
  ⟨3730601,3998958⟩,
  ⟨3730520,3998882⟩,
  ⟨3730439,3998806⟩,
  ⟨3730358,3998731⟩
]

theorem screenA213700Block06208_06240 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06208 screenA213700Boundary06240 screenA213700Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6208 screenA213700Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06240_06272 : List CellEndpoint := [
  ⟨3730277,3998655⟩,
  ⟨3730196,3998579⟩,
  ⟨3730115,3998503⟩,
  ⟨3730035,3998427⟩,
  ⟨3729954,3998351⟩,
  ⟨3729873,3998275⟩,
  ⟨3729792,3998200⟩,
  ⟨3729711,3998124⟩,
  ⟨3729630,3998048⟩,
  ⟨3729550,3997972⟩,
  ⟨3729469,3997897⟩,
  ⟨3729388,3997821⟩,
  ⟨3729307,3997745⟩,
  ⟨3729227,3997669⟩,
  ⟨3729146,3997594⟩,
  ⟨3729065,3997518⟩,
  ⟨3728985,3997442⟩,
  ⟨3728904,3997366⟩,
  ⟨3728823,3997291⟩,
  ⟨3728742,3997215⟩,
  ⟨3728662,3997139⟩,
  ⟨3728581,3997064⟩,
  ⟨3728501,3996988⟩,
  ⟨3728420,3996913⟩,
  ⟨3728339,3996837⟩,
  ⟨3728259,3996761⟩,
  ⟨3728178,3996686⟩,
  ⟨3728098,3996610⟩,
  ⟨3728017,3996535⟩,
  ⟨3727936,3996459⟩,
  ⟨3727856,3996383⟩,
  ⟨3727775,3996308⟩
]

theorem screenA213700Block06240_06272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06240 screenA213700Boundary06272 screenA213700Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6240 screenA213700Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06272_06304 : List CellEndpoint := [
  ⟨3727695,3996232⟩,
  ⟨3727614,3996157⟩,
  ⟨3727534,3996081⟩,
  ⟨3727453,3996006⟩,
  ⟨3727373,3995930⟩,
  ⟨3727292,3995855⟩,
  ⟨3727212,3995779⟩,
  ⟨3727131,3995704⟩,
  ⟨3727051,3995628⟩,
  ⟨3726971,3995553⟩,
  ⟨3726890,3995478⟩,
  ⟨3726810,3995402⟩,
  ⟨3726729,3995327⟩,
  ⟨3726649,3995251⟩,
  ⟨3726569,3995176⟩,
  ⟨3726488,3995101⟩,
  ⟨3726408,3995025⟩,
  ⟨3726328,3994950⟩,
  ⟨3726247,3994875⟩,
  ⟨3726167,3994799⟩,
  ⟨3726087,3994724⟩,
  ⟨3726006,3994649⟩,
  ⟨3725926,3994573⟩,
  ⟨3725846,3994498⟩,
  ⟨3725766,3994423⟩,
  ⟨3725685,3994347⟩,
  ⟨3725605,3994272⟩,
  ⟨3725525,3994197⟩,
  ⟨3725445,3994122⟩,
  ⟨3725364,3994047⟩,
  ⟨3725284,3993971⟩,
  ⟨3725204,3993896⟩
]

theorem screenA213700Block06272_06304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06272 screenA213700Boundary06304 screenA213700Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6272 screenA213700Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06304_06336 : List CellEndpoint := [
  ⟨3725124,3993821⟩,
  ⟨3725044,3993746⟩,
  ⟨3724964,3993671⟩,
  ⟨3724883,3993595⟩,
  ⟨3724803,3993520⟩,
  ⟨3724723,3993445⟩,
  ⟨3724643,3993370⟩,
  ⟨3724563,3993295⟩,
  ⟨3724483,3993220⟩,
  ⟨3724403,3993145⟩,
  ⟨3724323,3993070⟩,
  ⟨3724243,3992995⟩,
  ⟨3724163,3992919⟩,
  ⟨3724083,3992844⟩,
  ⟨3724003,3992769⟩,
  ⟨3723923,3992694⟩,
  ⟨3723843,3992619⟩,
  ⟨3723763,3992544⟩,
  ⟨3723683,3992469⟩,
  ⟨3723603,3992394⟩,
  ⟨3723523,3992319⟩,
  ⟨3723443,3992244⟩,
  ⟨3723363,3992169⟩,
  ⟨3723283,3992094⟩,
  ⟨3723203,3992020⟩,
  ⟨3723123,3991945⟩,
  ⟨3723043,3991870⟩,
  ⟨3722963,3991795⟩,
  ⟨3722884,3991720⟩,
  ⟨3722804,3991645⟩,
  ⟨3722724,3991570⟩,
  ⟨3722644,3991495⟩
]

theorem screenA213700Block06304_06336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06304 screenA213700Boundary06336 screenA213700Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6304 screenA213700Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06336_06368 : List CellEndpoint := [
  ⟨3722564,3991420⟩,
  ⟨3722484,3991346⟩,
  ⟨3722405,3991271⟩,
  ⟨3722325,3991196⟩,
  ⟨3722245,3991121⟩,
  ⟨3722165,3991046⟩,
  ⟨3722086,3990972⟩,
  ⟨3722006,3990897⟩,
  ⟨3721926,3990822⟩,
  ⟨3721846,3990747⟩,
  ⟨3721767,3990673⟩,
  ⟨3721687,3990598⟩,
  ⟨3721607,3990523⟩,
  ⟨3721528,3990448⟩,
  ⟨3721448,3990374⟩,
  ⟨3721368,3990299⟩,
  ⟨3721289,3990224⟩,
  ⟨3721209,3990150⟩,
  ⟨3721129,3990075⟩,
  ⟨3721050,3990000⟩,
  ⟨3720970,3989926⟩,
  ⟨3720890,3989851⟩,
  ⟨3720811,3989776⟩,
  ⟨3720731,3989702⟩,
  ⟨3720652,3989627⟩,
  ⟨3720572,3989553⟩,
  ⟨3720493,3989478⟩,
  ⟨3720413,3989403⟩,
  ⟨3720334,3989329⟩,
  ⟨3720254,3989254⟩,
  ⟨3720175,3989180⟩,
  ⟨3720095,3989105⟩
]

theorem screenA213700Block06336_06368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06336 screenA213700Boundary06368 screenA213700Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6336 screenA213700Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06368_06400 : List CellEndpoint := [
  ⟨3720016,3989031⟩,
  ⟨3719936,3988956⟩,
  ⟨3719857,3988882⟩,
  ⟨3719777,3988807⟩,
  ⟨3719698,3988733⟩,
  ⟨3719618,3988658⟩,
  ⟨3719539,3988584⟩,
  ⟨3719460,3988509⟩,
  ⟨3719380,3988435⟩,
  ⟨3719301,3988361⟩,
  ⟨3719222,3988286⟩,
  ⟨3719142,3988212⟩,
  ⟨3719063,3988137⟩,
  ⟨3718984,3988063⟩,
  ⟨3718904,3987989⟩,
  ⟨3718825,3987914⟩,
  ⟨3718746,3987840⟩,
  ⟨3718666,3987766⟩,
  ⟨3718587,3987691⟩,
  ⟨3718508,3987617⟩,
  ⟨3718429,3987543⟩,
  ⟨3718349,3987468⟩,
  ⟨3718270,3987394⟩,
  ⟨3718191,3987320⟩,
  ⟨3718112,3987246⟩,
  ⟨3718032,3987171⟩,
  ⟨3717953,3987097⟩,
  ⟨3717874,3987023⟩,
  ⟨3717795,3986949⟩,
  ⟨3717716,3986874⟩,
  ⟨3717637,3986800⟩,
  ⟨3717557,3986726⟩
]

theorem screenA213700Block06368_06400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06368 screenA213700Boundary06400 screenA213700Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6368 screenA213700Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06400_06432 : List CellEndpoint := [
  ⟨3717478,3986652⟩,
  ⟨3717399,3986578⟩,
  ⟨3717320,3986503⟩,
  ⟨3717241,3986429⟩,
  ⟨3717162,3986355⟩,
  ⟨3717083,3986281⟩,
  ⟨3717004,3986207⟩,
  ⟨3716925,3986133⟩,
  ⟨3716846,3986059⟩,
  ⟨3716767,3985985⟩,
  ⟨3716688,3985911⟩,
  ⟨3716609,3985836⟩,
  ⟨3716530,3985762⟩,
  ⟨3716451,3985688⟩,
  ⟨3716372,3985614⟩,
  ⟨3716293,3985540⟩,
  ⟨3716214,3985466⟩,
  ⟨3716135,3985392⟩,
  ⟨3716056,3985318⟩,
  ⟨3715977,3985244⟩,
  ⟨3715898,3985170⟩,
  ⟨3715819,3985096⟩,
  ⟨3715740,3985022⟩,
  ⟨3715661,3984948⟩,
  ⟨3715582,3984875⟩,
  ⟨3715504,3984801⟩,
  ⟨3715425,3984727⟩,
  ⟨3715346,3984653⟩,
  ⟨3715267,3984579⟩,
  ⟨3715188,3984505⟩,
  ⟨3715109,3984431⟩,
  ⟨3715031,3984357⟩
]

theorem screenA213700Block06400_06432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06400 screenA213700Boundary06432 screenA213700Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6400 screenA213700Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06432_06464 : List CellEndpoint := [
  ⟨3714952,3984283⟩,
  ⟨3714873,3984210⟩,
  ⟨3714794,3984136⟩,
  ⟨3714716,3984062⟩,
  ⟨3714637,3983988⟩,
  ⟨3714558,3983914⟩,
  ⟨3714479,3983840⟩,
  ⟨3714401,3983767⟩,
  ⟨3714322,3983693⟩,
  ⟨3714243,3983619⟩,
  ⟨3714165,3983545⟩,
  ⟨3714086,3983472⟩,
  ⟨3714007,3983398⟩,
  ⟨3713929,3983324⟩,
  ⟨3713850,3983251⟩,
  ⟨3713771,3983177⟩,
  ⟨3713693,3983103⟩,
  ⟨3713614,3983029⟩,
  ⟨3713536,3982956⟩,
  ⟨3713457,3982882⟩,
  ⟨3713378,3982808⟩,
  ⟨3713300,3982735⟩,
  ⟨3713221,3982661⟩,
  ⟨3713143,3982588⟩,
  ⟨3713064,3982514⟩,
  ⟨3712986,3982440⟩,
  ⟨3712907,3982367⟩,
  ⟨3712829,3982293⟩,
  ⟨3712750,3982220⟩,
  ⟨3712672,3982146⟩,
  ⟨3712593,3982073⟩,
  ⟨3712515,3981999⟩
]

theorem screenA213700Block06432_06464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06432 screenA213700Boundary06464 screenA213700Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6432 screenA213700Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06464_06496 : List CellEndpoint := [
  ⟨3712436,3981925⟩,
  ⟨3712358,3981852⟩,
  ⟨3712279,3981778⟩,
  ⟨3712201,3981705⟩,
  ⟨3712123,3981631⟩,
  ⟨3712044,3981558⟩,
  ⟨3711966,3981485⟩,
  ⟨3711887,3981411⟩,
  ⟨3711809,3981338⟩,
  ⟨3711731,3981264⟩,
  ⟨3711652,3981191⟩,
  ⟨3711574,3981117⟩,
  ⟨3711496,3981044⟩,
  ⟨3711417,3980971⟩,
  ⟨3711339,3980897⟩,
  ⟨3711261,3980824⟩,
  ⟨3711183,3980750⟩,
  ⟨3711104,3980677⟩,
  ⟨3711026,3980604⟩,
  ⟨3710948,3980530⟩,
  ⟨3710870,3980457⟩,
  ⟨3710791,3980384⟩,
  ⟨3710713,3980310⟩,
  ⟨3710635,3980237⟩,
  ⟨3710557,3980164⟩,
  ⟨3710478,3980091⟩,
  ⟨3710400,3980017⟩,
  ⟨3710322,3979944⟩,
  ⟨3710244,3979871⟩,
  ⟨3710166,3979798⟩,
  ⟨3710088,3979724⟩,
  ⟨3710010,3979651⟩
]

theorem screenA213700Block06464_06496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06464 screenA213700Boundary06496 screenA213700Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6464 screenA213700Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06496_06528 : List CellEndpoint := [
  ⟨3709931,3979578⟩,
  ⟨3709853,3979505⟩,
  ⟨3709775,3979432⟩,
  ⟨3709697,3979358⟩,
  ⟨3709619,3979285⟩,
  ⟨3709541,3979212⟩,
  ⟨3709463,3979139⟩,
  ⟨3709385,3979066⟩,
  ⟨3709307,3978993⟩,
  ⟨3709229,3978920⟩,
  ⟨3709151,3978847⟩,
  ⟨3709073,3978773⟩,
  ⟨3708995,3978700⟩,
  ⟨3708917,3978627⟩,
  ⟨3708839,3978554⟩,
  ⟨3708761,3978481⟩,
  ⟨3708683,3978408⟩,
  ⟨3708605,3978335⟩,
  ⟨3708527,3978262⟩,
  ⟨3708449,3978189⟩,
  ⟨3708371,3978116⟩,
  ⟨3708293,3978043⟩,
  ⟨3708216,3977970⟩,
  ⟨3708138,3977897⟩,
  ⟨3708060,3977824⟩,
  ⟨3707982,3977751⟩,
  ⟨3707904,3977678⟩,
  ⟨3707826,3977605⟩,
  ⟨3707748,3977532⟩,
  ⟨3707671,3977459⟩,
  ⟨3707593,3977387⟩,
  ⟨3707515,3977314⟩
]

theorem screenA213700Block06496_06528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06496 screenA213700Boundary06528 screenA213700Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6496 screenA213700Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06528_06560 : List CellEndpoint := [
  ⟨3707437,3977241⟩,
  ⟨3707359,3977168⟩,
  ⟨3707282,3977095⟩,
  ⟨3707204,3977022⟩,
  ⟨3707126,3976949⟩,
  ⟨3707048,3976877⟩,
  ⟨3706971,3976804⟩,
  ⟨3706893,3976731⟩,
  ⟨3706815,3976658⟩,
  ⟨3706738,3976585⟩,
  ⟨3706660,3976512⟩,
  ⟨3706582,3976440⟩,
  ⟨3706505,3976367⟩,
  ⟨3706427,3976294⟩,
  ⟨3706349,3976221⟩,
  ⟨3706272,3976149⟩,
  ⟨3706194,3976076⟩,
  ⟨3706116,3976003⟩,
  ⟨3706039,3975931⟩,
  ⟨3705961,3975858⟩,
  ⟨3705884,3975785⟩,
  ⟨3705806,3975713⟩,
  ⟨3705729,3975640⟩,
  ⟨3705651,3975567⟩,
  ⟨3705573,3975495⟩,
  ⟨3705496,3975422⟩,
  ⟨3705418,3975349⟩,
  ⟨3705341,3975277⟩,
  ⟨3705263,3975204⟩,
  ⟨3705186,3975131⟩,
  ⟨3705108,3975059⟩,
  ⟨3705031,3974986⟩
]

theorem screenA213700Block06528_06560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06528 screenA213700Boundary06560 screenA213700Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6528 screenA213700Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06560_06592 : List CellEndpoint := [
  ⟨3704954,3974914⟩,
  ⟨3704876,3974841⟩,
  ⟨3704799,3974769⟩,
  ⟨3704721,3974696⟩,
  ⟨3704644,3974624⟩,
  ⟨3704566,3974551⟩,
  ⟨3704489,3974479⟩,
  ⟨3704412,3974406⟩,
  ⟨3704334,3974334⟩,
  ⟨3704257,3974261⟩,
  ⟨3704180,3974189⟩,
  ⟨3704102,3974116⟩,
  ⟨3704025,3974044⟩,
  ⟨3703948,3973971⟩,
  ⟨3703870,3973899⟩,
  ⟨3703793,3973826⟩,
  ⟨3703716,3973754⟩,
  ⟨3703638,3973682⟩,
  ⟨3703561,3973609⟩,
  ⟨3703484,3973537⟩,
  ⟨3703407,3973465⟩,
  ⟨3703329,3973392⟩,
  ⟨3703252,3973320⟩,
  ⟨3703175,3973247⟩,
  ⟨3703098,3973175⟩,
  ⟨3703021,3973103⟩,
  ⟨3702943,3973031⟩,
  ⟨3702866,3972958⟩,
  ⟨3702789,3972886⟩,
  ⟨3702712,3972814⟩,
  ⟨3702635,3972741⟩,
  ⟨3702558,3972669⟩
]

theorem screenA213700Block06560_06592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06560 screenA213700Boundary06592 screenA213700Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6560 screenA213700Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06592_06624 : List CellEndpoint := [
  ⟨3702480,3972597⟩,
  ⟨3702403,3972525⟩,
  ⟨3702326,3972452⟩,
  ⟨3702249,3972380⟩,
  ⟨3702172,3972308⟩,
  ⟨3702095,3972236⟩,
  ⟨3702018,3972164⟩,
  ⟨3701941,3972091⟩,
  ⟨3701864,3972019⟩,
  ⟨3701787,3971947⟩,
  ⟨3701710,3971875⟩,
  ⟨3701633,3971803⟩,
  ⟨3701556,3971731⟩,
  ⟨3701479,3971658⟩,
  ⟨3701402,3971586⟩,
  ⟨3701325,3971514⟩,
  ⟨3701248,3971442⟩,
  ⟨3701171,3971370⟩,
  ⟨3701094,3971298⟩,
  ⟨3701017,3971226⟩,
  ⟨3700940,3971154⟩,
  ⟨3700863,3971082⟩,
  ⟨3700786,3971010⟩,
  ⟨3700709,3970938⟩,
  ⟨3700632,3970866⟩,
  ⟨3700555,3970794⟩,
  ⟨3700479,3970722⟩,
  ⟨3700402,3970650⟩,
  ⟨3700325,3970578⟩,
  ⟨3700248,3970506⟩,
  ⟨3700171,3970434⟩,
  ⟨3700094,3970362⟩
]

theorem screenA213700Block06592_06624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06592 screenA213700Boundary06624 screenA213700Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6592 screenA213700Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06624_06656 : List CellEndpoint := [
  ⟨3700018,3970290⟩,
  ⟨3699941,3970218⟩,
  ⟨3699864,3970146⟩,
  ⟨3699787,3970074⟩,
  ⟨3699710,3970002⟩,
  ⟨3699634,3969930⟩,
  ⟨3699557,3969859⟩,
  ⟨3699480,3969787⟩,
  ⟨3699403,3969715⟩,
  ⟨3699327,3969643⟩,
  ⟨3699250,3969571⟩,
  ⟨3699173,3969499⟩,
  ⟨3699097,3969427⟩,
  ⟨3699020,3969356⟩,
  ⟨3698943,3969284⟩,
  ⟨3698867,3969212⟩,
  ⟨3698790,3969140⟩,
  ⟨3698713,3969068⟩,
  ⟨3698637,3968997⟩,
  ⟨3698560,3968925⟩,
  ⟨3698483,3968853⟩,
  ⟨3698407,3968781⟩,
  ⟨3698330,3968710⟩,
  ⟨3698254,3968638⟩,
  ⟨3698177,3968566⟩,
  ⟨3698100,3968495⟩,
  ⟨3698024,3968423⟩,
  ⟨3697947,3968351⟩,
  ⟨3697871,3968280⟩,
  ⟨3697794,3968208⟩,
  ⟨3697718,3968136⟩,
  ⟨3697641,3968065⟩
]

theorem screenA213700Block06624_06656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06624 screenA213700Boundary06656 screenA213700Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 6624 screenA213700Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows06144_06208 : List CellEndpoint := screenA213700Rows06144_06176++screenA213700Rows06176_06208
theorem screenA213700Block06144_06208 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary06208 screenA213700Rows06144_06208 :=
  screenA213700Block06144_06176.append screenA213700Block06176_06208

def screenA213700Rows06208_06272 : List CellEndpoint := screenA213700Rows06208_06240++screenA213700Rows06240_06272
theorem screenA213700Block06208_06272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06208 screenA213700Boundary06272 screenA213700Rows06208_06272 :=
  screenA213700Block06208_06240.append screenA213700Block06240_06272

def screenA213700Rows06144_06272 : List CellEndpoint := screenA213700Rows06144_06208++screenA213700Rows06208_06272
theorem screenA213700Block06144_06272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary06272 screenA213700Rows06144_06272 :=
  screenA213700Block06144_06208.append screenA213700Block06208_06272

def screenA213700Rows06272_06336 : List CellEndpoint := screenA213700Rows06272_06304++screenA213700Rows06304_06336
theorem screenA213700Block06272_06336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06272 screenA213700Boundary06336 screenA213700Rows06272_06336 :=
  screenA213700Block06272_06304.append screenA213700Block06304_06336

def screenA213700Rows06336_06400 : List CellEndpoint := screenA213700Rows06336_06368++screenA213700Rows06368_06400
theorem screenA213700Block06336_06400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06336 screenA213700Boundary06400 screenA213700Rows06336_06400 :=
  screenA213700Block06336_06368.append screenA213700Block06368_06400

def screenA213700Rows06272_06400 : List CellEndpoint := screenA213700Rows06272_06336++screenA213700Rows06336_06400
theorem screenA213700Block06272_06400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06272 screenA213700Boundary06400 screenA213700Rows06272_06400 :=
  screenA213700Block06272_06336.append screenA213700Block06336_06400

def screenA213700Rows06144_06400 : List CellEndpoint := screenA213700Rows06144_06272++screenA213700Rows06272_06400
theorem screenA213700Block06144_06400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary06400 screenA213700Rows06144_06400 :=
  screenA213700Block06144_06272.append screenA213700Block06272_06400

def screenA213700Rows06400_06464 : List CellEndpoint := screenA213700Rows06400_06432++screenA213700Rows06432_06464
theorem screenA213700Block06400_06464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06400 screenA213700Boundary06464 screenA213700Rows06400_06464 :=
  screenA213700Block06400_06432.append screenA213700Block06432_06464

def screenA213700Rows06464_06528 : List CellEndpoint := screenA213700Rows06464_06496++screenA213700Rows06496_06528
theorem screenA213700Block06464_06528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06464 screenA213700Boundary06528 screenA213700Rows06464_06528 :=
  screenA213700Block06464_06496.append screenA213700Block06496_06528

def screenA213700Rows06400_06528 : List CellEndpoint := screenA213700Rows06400_06464++screenA213700Rows06464_06528
theorem screenA213700Block06400_06528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06400 screenA213700Boundary06528 screenA213700Rows06400_06528 :=
  screenA213700Block06400_06464.append screenA213700Block06464_06528

def screenA213700Rows06528_06592 : List CellEndpoint := screenA213700Rows06528_06560++screenA213700Rows06560_06592
theorem screenA213700Block06528_06592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06528 screenA213700Boundary06592 screenA213700Rows06528_06592 :=
  screenA213700Block06528_06560.append screenA213700Block06560_06592

def screenA213700Rows06592_06656 : List CellEndpoint := screenA213700Rows06592_06624++screenA213700Rows06624_06656
theorem screenA213700Block06592_06656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06592 screenA213700Boundary06656 screenA213700Rows06592_06656 :=
  screenA213700Block06592_06624.append screenA213700Block06624_06656

def screenA213700Rows06528_06656 : List CellEndpoint := screenA213700Rows06528_06592++screenA213700Rows06592_06656
theorem screenA213700Block06528_06656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06528 screenA213700Boundary06656 screenA213700Rows06528_06656 :=
  screenA213700Block06528_06592.append screenA213700Block06592_06656

def screenA213700Rows06400_06656 : List CellEndpoint := screenA213700Rows06400_06528++screenA213700Rows06528_06656
theorem screenA213700Block06400_06656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06400 screenA213700Boundary06656 screenA213700Rows06400_06656 :=
  screenA213700Block06400_06528.append screenA213700Block06528_06656

def screenA213700Rows06144_06656 : List CellEndpoint := screenA213700Rows06144_06400++screenA213700Rows06400_06656
theorem screenA213700Block06144_06656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary06144 screenA213700Boundary06656 screenA213700Rows06144_06656 :=
  screenA213700Block06144_06400.append screenA213700Block06400_06656

end V8.RealModel.ScreenGrid
