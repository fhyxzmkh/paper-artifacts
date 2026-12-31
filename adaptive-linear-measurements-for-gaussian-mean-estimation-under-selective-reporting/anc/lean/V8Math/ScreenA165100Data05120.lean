import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows05120_05152 : List CellEndpoint := [
  ⟨3761941,4028379⟩,
  ⟨3761843,4028288⟩,
  ⟨3761745,4028196⟩,
  ⟨3761648,4028104⟩,
  ⟨3761550,4028012⟩,
  ⟨3761452,4027920⟩,
  ⟨3761355,4027829⟩,
  ⟨3761257,4027737⟩,
  ⟨3761159,4027645⟩,
  ⟨3761062,4027553⟩,
  ⟨3760964,4027462⟩,
  ⟨3760867,4027370⟩,
  ⟨3760769,4027278⟩,
  ⟨3760672,4027187⟩,
  ⟨3760574,4027095⟩,
  ⟨3760477,4027003⟩,
  ⟨3760379,4026912⟩,
  ⟨3760282,4026820⟩,
  ⟨3760184,4026729⟩,
  ⟨3760087,4026637⟩,
  ⟨3759989,4026546⟩,
  ⟨3759892,4026454⟩,
  ⟨3759795,4026362⟩,
  ⟨3759697,4026271⟩,
  ⟨3759600,4026180⟩,
  ⟨3759503,4026088⟩,
  ⟨3759405,4025997⟩,
  ⟨3759308,4025905⟩,
  ⟨3759211,4025814⟩,
  ⟨3759113,4025722⟩,
  ⟨3759016,4025631⟩,
  ⟨3758919,4025540⟩
]

theorem screenA165100Block05120_05152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary05152 screenA165100Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5120 screenA165100Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05152_05184 : List CellEndpoint := [
  ⟨3758822,4025448⟩,
  ⟨3758724,4025357⟩,
  ⟨3758627,4025266⟩,
  ⟨3758530,4025174⟩,
  ⟨3758433,4025083⟩,
  ⟨3758336,4024992⟩,
  ⟨3758239,4024900⟩,
  ⟨3758142,4024809⟩,
  ⟨3758044,4024718⟩,
  ⟨3757947,4024627⟩,
  ⟨3757850,4024536⟩,
  ⟨3757753,4024444⟩,
  ⟨3757656,4024353⟩,
  ⟨3757559,4024262⟩,
  ⟨3757462,4024171⟩,
  ⟨3757365,4024080⟩,
  ⟨3757268,4023989⟩,
  ⟨3757171,4023898⟩,
  ⟨3757074,4023807⟩,
  ⟨3756978,4023716⟩,
  ⟨3756881,4023625⟩,
  ⟨3756784,4023534⟩,
  ⟨3756687,4023443⟩,
  ⟨3756590,4023352⟩,
  ⟨3756493,4023261⟩,
  ⟨3756396,4023170⟩,
  ⟨3756300,4023079⟩,
  ⟨3756203,4022988⟩,
  ⟨3756106,4022897⟩,
  ⟨3756009,4022806⟩,
  ⟨3755913,4022715⟩,
  ⟨3755816,4022624⟩
]

theorem screenA165100Block05152_05184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05152 screenA165100Boundary05184 screenA165100Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5152 screenA165100Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05184_05216 : List CellEndpoint := [
  ⟨3755719,4022533⟩,
  ⟨3755623,4022443⟩,
  ⟨3755526,4022352⟩,
  ⟨3755429,4022261⟩,
  ⟨3755333,4022170⟩,
  ⟨3755236,4022079⟩,
  ⟨3755139,4021989⟩,
  ⟨3755043,4021898⟩,
  ⟨3754946,4021807⟩,
  ⟨3754850,4021716⟩,
  ⟨3754753,4021626⟩,
  ⟨3754657,4021535⟩,
  ⟨3754560,4021444⟩,
  ⟨3754464,4021354⟩,
  ⟨3754367,4021263⟩,
  ⟨3754271,4021173⟩,
  ⟨3754174,4021082⟩,
  ⟨3754078,4020991⟩,
  ⟨3753982,4020901⟩,
  ⟨3753885,4020810⟩,
  ⟨3753789,4020720⟩,
  ⟨3753693,4020629⟩,
  ⟨3753596,4020539⟩,
  ⟨3753500,4020448⟩,
  ⟨3753404,4020358⟩,
  ⟨3753307,4020267⟩,
  ⟨3753211,4020177⟩,
  ⟨3753115,4020086⟩,
  ⟨3753019,4019996⟩,
  ⟨3752922,4019906⟩,
  ⟨3752826,4019815⟩,
  ⟨3752730,4019725⟩
]

theorem screenA165100Block05184_05216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05184 screenA165100Boundary05216 screenA165100Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5184 screenA165100Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05216_05248 : List CellEndpoint := [
  ⟨3752634,4019634⟩,
  ⟨3752538,4019544⟩,
  ⟨3752441,4019454⟩,
  ⟨3752345,4019364⟩,
  ⟨3752249,4019273⟩,
  ⟨3752153,4019183⟩,
  ⟨3752057,4019093⟩,
  ⟨3751961,4019002⟩,
  ⟨3751865,4018912⟩,
  ⟨3751769,4018822⟩,
  ⟨3751673,4018732⟩,
  ⟨3751577,4018642⟩,
  ⟨3751481,4018552⟩,
  ⟨3751385,4018461⟩,
  ⟨3751289,4018371⟩,
  ⟨3751193,4018281⟩,
  ⟨3751097,4018191⟩,
  ⟨3751001,4018101⟩,
  ⟨3750905,4018011⟩,
  ⟨3750809,4017921⟩,
  ⟨3750714,4017831⟩,
  ⟨3750618,4017741⟩,
  ⟨3750522,4017651⟩,
  ⟨3750426,4017561⟩,
  ⟨3750330,4017471⟩,
  ⟨3750235,4017381⟩,
  ⟨3750139,4017291⟩,
  ⟨3750043,4017201⟩,
  ⟨3749947,4017111⟩,
  ⟨3749852,4017021⟩,
  ⟨3749756,4016931⟩,
  ⟨3749660,4016841⟩
]

theorem screenA165100Block05216_05248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05216 screenA165100Boundary05248 screenA165100Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5216 screenA165100Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05248_05280 : List CellEndpoint := [
  ⟨3749565,4016751⟩,
  ⟨3749469,4016662⟩,
  ⟨3749373,4016572⟩,
  ⟨3749278,4016482⟩,
  ⟨3749182,4016392⟩,
  ⟨3749086,4016302⟩,
  ⟨3748991,4016213⟩,
  ⟨3748895,4016123⟩,
  ⟨3748800,4016033⟩,
  ⟨3748704,4015943⟩,
  ⟨3748609,4015854⟩,
  ⟨3748513,4015764⟩,
  ⟨3748418,4015674⟩,
  ⟨3748322,4015585⟩,
  ⟨3748227,4015495⟩,
  ⟨3748132,4015405⟩,
  ⟨3748036,4015316⟩,
  ⟨3747941,4015226⟩,
  ⟨3747845,4015137⟩,
  ⟨3747750,4015047⟩,
  ⟨3747655,4014958⟩,
  ⟨3747559,4014868⟩,
  ⟨3747464,4014779⟩,
  ⟨3747369,4014689⟩,
  ⟨3747273,4014600⟩,
  ⟨3747178,4014510⟩,
  ⟨3747083,4014421⟩,
  ⟨3746988,4014331⟩,
  ⟨3746892,4014242⟩,
  ⟨3746797,4014152⟩,
  ⟨3746702,4014063⟩,
  ⟨3746607,4013974⟩
]

theorem screenA165100Block05248_05280 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05248 screenA165100Boundary05280 screenA165100Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5248 screenA165100Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05280_05312 : List CellEndpoint := [
  ⟨3746512,4013884⟩,
  ⟨3746417,4013795⟩,
  ⟨3746321,4013705⟩,
  ⟨3746226,4013616⟩,
  ⟨3746131,4013527⟩,
  ⟨3746036,4013438⟩,
  ⟨3745941,4013348⟩,
  ⟨3745846,4013259⟩,
  ⟨3745751,4013170⟩,
  ⟨3745656,4013081⟩,
  ⟨3745561,4012991⟩,
  ⟨3745466,4012902⟩,
  ⟨3745371,4012813⟩,
  ⟨3745276,4012724⟩,
  ⟨3745181,4012635⟩,
  ⟨3745086,4012545⟩,
  ⟨3744991,4012456⟩,
  ⟨3744897,4012367⟩,
  ⟨3744802,4012278⟩,
  ⟨3744707,4012189⟩,
  ⟨3744612,4012100⟩,
  ⟨3744517,4012011⟩,
  ⟨3744422,4011922⟩,
  ⟨3744328,4011833⟩,
  ⟨3744233,4011744⟩,
  ⟨3744138,4011655⟩,
  ⟨3744043,4011566⟩,
  ⟨3743949,4011477⟩,
  ⟨3743854,4011388⟩,
  ⟨3743759,4011299⟩,
  ⟨3743664,4011210⟩,
  ⟨3743570,4011121⟩
]

theorem screenA165100Block05280_05312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05280 screenA165100Boundary05312 screenA165100Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5280 screenA165100Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05312_05344 : List CellEndpoint := [
  ⟨3743475,4011032⟩,
  ⟨3743380,4010943⟩,
  ⟨3743286,4010855⟩,
  ⟨3743191,4010766⟩,
  ⟨3743097,4010677⟩,
  ⟨3743002,4010588⟩,
  ⟨3742908,4010499⟩,
  ⟨3742813,4010411⟩,
  ⟨3742718,4010322⟩,
  ⟨3742624,4010233⟩,
  ⟨3742529,4010144⟩,
  ⟨3742435,4010056⟩,
  ⟨3742341,4009967⟩,
  ⟨3742246,4009878⟩,
  ⟨3742152,4009789⟩,
  ⟨3742057,4009701⟩,
  ⟨3741963,4009612⟩,
  ⟨3741868,4009524⟩,
  ⟨3741774,4009435⟩,
  ⟨3741680,4009346⟩,
  ⟨3741585,4009258⟩,
  ⟨3741491,4009169⟩,
  ⟨3741397,4009081⟩,
  ⟨3741302,4008992⟩,
  ⟨3741208,4008903⟩,
  ⟨3741114,4008815⟩,
  ⟨3741020,4008726⟩,
  ⟨3740925,4008638⟩,
  ⟨3740831,4008550⟩,
  ⟨3740737,4008461⟩,
  ⟨3740643,4008373⟩,
  ⟨3740549,4008284⟩
]

theorem screenA165100Block05312_05344 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05312 screenA165100Boundary05344 screenA165100Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5312 screenA165100Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05344_05376 : List CellEndpoint := [
  ⟨3740454,4008196⟩,
  ⟨3740360,4008107⟩,
  ⟨3740266,4008019⟩,
  ⟨3740172,4007931⟩,
  ⟨3740078,4007842⟩,
  ⟨3739984,4007754⟩,
  ⟨3739890,4007666⟩,
  ⟨3739796,4007577⟩,
  ⟨3739702,4007489⟩,
  ⟨3739608,4007401⟩,
  ⟨3739514,4007312⟩,
  ⟨3739420,4007224⟩,
  ⟨3739326,4007136⟩,
  ⟨3739232,4007048⟩,
  ⟨3739138,4006960⟩,
  ⟨3739044,4006871⟩,
  ⟨3738950,4006783⟩,
  ⟨3738856,4006695⟩,
  ⟨3738762,4006607⟩,
  ⟨3738668,4006519⟩,
  ⟨3738574,4006431⟩,
  ⟨3738481,4006343⟩,
  ⟨3738387,4006254⟩,
  ⟨3738293,4006166⟩,
  ⟨3738199,4006078⟩,
  ⟨3738105,4005990⟩,
  ⟨3738012,4005902⟩,
  ⟨3737918,4005814⟩,
  ⟨3737824,4005726⟩,
  ⟨3737730,4005638⟩,
  ⟨3737637,4005550⟩,
  ⟨3737543,4005462⟩
]

theorem screenA165100Block05344_05376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05344 screenA165100Boundary05376 screenA165100Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5344 screenA165100Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05376_05408 : List CellEndpoint := [
  ⟨3737449,4005374⟩,
  ⟨3737356,4005286⟩,
  ⟨3737262,4005199⟩,
  ⟨3737168,4005111⟩,
  ⟨3737075,4005023⟩,
  ⟨3736981,4004935⟩,
  ⟨3736888,4004847⟩,
  ⟨3736794,4004759⟩,
  ⟨3736701,4004671⟩,
  ⟨3736607,4004584⟩,
  ⟨3736513,4004496⟩,
  ⟨3736420,4004408⟩,
  ⟨3736326,4004320⟩,
  ⟨3736233,4004232⟩,
  ⟨3736140,4004145⟩,
  ⟨3736046,4004057⟩,
  ⟨3735953,4003969⟩,
  ⟨3735859,4003882⟩,
  ⟨3735766,4003794⟩,
  ⟨3735673,4003706⟩,
  ⟨3735579,4003619⟩,
  ⟨3735486,4003531⟩,
  ⟨3735392,4003443⟩,
  ⟨3735299,4003356⟩,
  ⟨3735206,4003268⟩,
  ⟨3735113,4003181⟩,
  ⟨3735019,4003093⟩,
  ⟨3734926,4003005⟩,
  ⟨3734833,4002918⟩,
  ⟨3734740,4002830⟩,
  ⟨3734646,4002743⟩,
  ⟨3734553,4002655⟩
]

theorem screenA165100Block05376_05408 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05376 screenA165100Boundary05408 screenA165100Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5376 screenA165100Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05408_05440 : List CellEndpoint := [
  ⟨3734460,4002568⟩,
  ⟨3734367,4002481⟩,
  ⟨3734274,4002393⟩,
  ⟨3734180,4002306⟩,
  ⟨3734087,4002218⟩,
  ⟨3733994,4002131⟩,
  ⟨3733901,4002043⟩,
  ⟨3733808,4001956⟩,
  ⟨3733715,4001869⟩,
  ⟨3733622,4001781⟩,
  ⟨3733529,4001694⟩,
  ⟨3733436,4001607⟩,
  ⟨3733343,4001519⟩,
  ⟨3733250,4001432⟩,
  ⟨3733157,4001345⟩,
  ⟨3733064,4001258⟩,
  ⟨3732971,4001170⟩,
  ⟨3732878,4001083⟩,
  ⟨3732785,4000996⟩,
  ⟨3732692,4000909⟩,
  ⟨3732599,4000821⟩,
  ⟨3732507,4000734⟩,
  ⟨3732414,4000647⟩,
  ⟨3732321,4000560⟩,
  ⟨3732228,4000473⟩,
  ⟨3732135,4000386⟩,
  ⟨3732042,4000299⟩,
  ⟨3731950,4000212⟩,
  ⟨3731857,4000124⟩,
  ⟨3731764,4000037⟩,
  ⟨3731671,3999950⟩,
  ⟨3731579,3999863⟩
]

theorem screenA165100Block05408_05440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05408 screenA165100Boundary05440 screenA165100Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5408 screenA165100Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05440_05472 : List CellEndpoint := [
  ⟨3731486,3999776⟩,
  ⟨3731393,3999689⟩,
  ⟨3731301,3999602⟩,
  ⟨3731208,3999515⟩,
  ⟨3731115,3999428⟩,
  ⟨3731023,3999341⟩,
  ⟨3730930,3999255⟩,
  ⟨3730837,3999168⟩,
  ⟨3730745,3999081⟩,
  ⟨3730652,3998994⟩,
  ⟨3730560,3998907⟩,
  ⟨3730467,3998820⟩,
  ⟨3730375,3998733⟩,
  ⟨3730282,3998646⟩,
  ⟨3730190,3998560⟩,
  ⟨3730097,3998473⟩,
  ⟨3730005,3998386⟩,
  ⟨3729912,3998299⟩,
  ⟨3729820,3998212⟩,
  ⟨3729727,3998126⟩,
  ⟨3729635,3998039⟩,
  ⟨3729542,3997952⟩,
  ⟨3729450,3997866⟩,
  ⟨3729358,3997779⟩,
  ⟨3729265,3997692⟩,
  ⟨3729173,3997606⟩,
  ⟨3729081,3997519⟩,
  ⟨3728988,3997432⟩,
  ⟨3728896,3997346⟩,
  ⟨3728804,3997259⟩,
  ⟨3728712,3997172⟩,
  ⟨3728619,3997086⟩
]

theorem screenA165100Block05440_05472 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05440 screenA165100Boundary05472 screenA165100Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5440 screenA165100Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05472_05504 : List CellEndpoint := [
  ⟨3728527,3996999⟩,
  ⟨3728435,3996913⟩,
  ⟨3728343,3996826⟩,
  ⟨3728250,3996740⟩,
  ⟨3728158,3996653⟩,
  ⟨3728066,3996567⟩,
  ⟨3727974,3996480⟩,
  ⟨3727882,3996394⟩,
  ⟨3727790,3996307⟩,
  ⟨3727698,3996221⟩,
  ⟨3727606,3996134⟩,
  ⟨3727513,3996048⟩,
  ⟨3727421,3995962⟩,
  ⟨3727329,3995875⟩,
  ⟨3727237,3995789⟩,
  ⟨3727145,3995703⟩,
  ⟨3727053,3995616⟩,
  ⟨3726961,3995530⟩,
  ⟨3726869,3995444⟩,
  ⟨3726777,3995357⟩,
  ⟨3726685,3995271⟩,
  ⟨3726594,3995185⟩,
  ⟨3726502,3995099⟩,
  ⟨3726410,3995012⟩,
  ⟨3726318,3994926⟩,
  ⟨3726226,3994840⟩,
  ⟨3726134,3994754⟩,
  ⟨3726042,3994668⟩,
  ⟨3725950,3994581⟩,
  ⟨3725859,3994495⟩,
  ⟨3725767,3994409⟩,
  ⟨3725675,3994323⟩
]

theorem screenA165100Block05472_05504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05472 screenA165100Boundary05504 screenA165100Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5472 screenA165100Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05504_05536 : List CellEndpoint := [
  ⟨3725583,3994237⟩,
  ⟨3725492,3994151⟩,
  ⟨3725400,3994065⟩,
  ⟨3725308,3993979⟩,
  ⟨3725216,3993892⟩,
  ⟨3725125,3993806⟩,
  ⟨3725033,3993720⟩,
  ⟨3724941,3993634⟩,
  ⟨3724850,3993548⟩,
  ⟨3724758,3993462⟩,
  ⟨3724666,3993376⟩,
  ⟨3724575,3993290⟩,
  ⟨3724483,3993205⟩,
  ⟨3724392,3993119⟩,
  ⟨3724300,3993033⟩,
  ⟨3724209,3992947⟩,
  ⟨3724117,3992861⟩,
  ⟨3724025,3992775⟩,
  ⟨3723934,3992689⟩,
  ⟨3723842,3992603⟩,
  ⟨3723751,3992517⟩,
  ⟨3723660,3992432⟩,
  ⟨3723568,3992346⟩,
  ⟨3723477,3992260⟩,
  ⟨3723385,3992174⟩,
  ⟨3723294,3992089⟩,
  ⟨3723202,3992003⟩,
  ⟨3723111,3991917⟩,
  ⟨3723020,3991831⟩,
  ⟨3722928,3991746⟩,
  ⟨3722837,3991660⟩,
  ⟨3722746,3991574⟩
]

theorem screenA165100Block05504_05536 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05504 screenA165100Boundary05536 screenA165100Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5504 screenA165100Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05536_05568 : List CellEndpoint := [
  ⟨3722654,3991489⟩,
  ⟨3722563,3991403⟩,
  ⟨3722472,3991317⟩,
  ⟨3722381,3991232⟩,
  ⟨3722289,3991146⟩,
  ⟨3722198,3991060⟩,
  ⟨3722107,3990975⟩,
  ⟨3722016,3990889⟩,
  ⟨3721924,3990804⟩,
  ⟨3721833,3990718⟩,
  ⟨3721742,3990633⟩,
  ⟨3721651,3990547⟩,
  ⟨3721560,3990462⟩,
  ⟨3721469,3990376⟩,
  ⟨3721378,3990291⟩,
  ⟨3721287,3990205⟩,
  ⟨3721195,3990120⟩,
  ⟨3721104,3990034⟩,
  ⟨3721013,3989949⟩,
  ⟨3720922,3989864⟩,
  ⟨3720831,3989778⟩,
  ⟨3720740,3989693⟩,
  ⟨3720649,3989607⟩,
  ⟨3720558,3989522⟩,
  ⟨3720467,3989437⟩,
  ⟨3720376,3989351⟩,
  ⟨3720285,3989266⟩,
  ⟨3720195,3989181⟩,
  ⟨3720104,3989095⟩,
  ⟨3720013,3989010⟩,
  ⟨3719922,3988925⟩,
  ⟨3719831,3988840⟩
]

theorem screenA165100Block05536_05568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05536 screenA165100Boundary05568 screenA165100Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5536 screenA165100Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05568_05600 : List CellEndpoint := [
  ⟨3719740,3988754⟩,
  ⟨3719649,3988669⟩,
  ⟨3719559,3988584⟩,
  ⟨3719468,3988499⟩,
  ⟨3719377,3988414⟩,
  ⟨3719286,3988329⟩,
  ⟨3719195,3988243⟩,
  ⟨3719105,3988158⟩,
  ⟨3719014,3988073⟩,
  ⟨3718923,3987988⟩,
  ⟨3718832,3987903⟩,
  ⟨3718742,3987818⟩,
  ⟨3718651,3987733⟩,
  ⟨3718560,3987648⟩,
  ⟨3718470,3987563⟩,
  ⟨3718379,3987478⟩,
  ⟨3718289,3987393⟩,
  ⟨3718198,3987308⟩,
  ⟨3718107,3987223⟩,
  ⟨3718017,3987138⟩,
  ⟨3717926,3987053⟩,
  ⟨3717836,3986968⟩,
  ⟨3717745,3986883⟩,
  ⟨3717655,3986798⟩,
  ⟨3717564,3986713⟩,
  ⟨3717474,3986628⟩,
  ⟨3717383,3986543⟩,
  ⟨3717293,3986458⟩,
  ⟨3717202,3986374⟩,
  ⟨3717112,3986289⟩,
  ⟨3717021,3986204⟩,
  ⟨3716931,3986119⟩
]

theorem screenA165100Block05568_05600 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05568 screenA165100Boundary05600 screenA165100Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5568 screenA165100Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05600_05632 : List CellEndpoint := [
  ⟨3716840,3986034⟩,
  ⟨3716750,3985950⟩,
  ⟨3716660,3985865⟩,
  ⟨3716569,3985780⟩,
  ⟨3716479,3985695⟩,
  ⟨3716389,3985611⟩,
  ⟨3716298,3985526⟩,
  ⟨3716208,3985441⟩,
  ⟨3716118,3985357⟩,
  ⟨3716028,3985272⟩,
  ⟨3715937,3985187⟩,
  ⟨3715847,3985103⟩,
  ⟨3715757,3985018⟩,
  ⟨3715667,3984933⟩,
  ⟨3715576,3984849⟩,
  ⟨3715486,3984764⟩,
  ⟨3715396,3984680⟩,
  ⟨3715306,3984595⟩,
  ⟨3715216,3984510⟩,
  ⟨3715126,3984426⟩,
  ⟨3715035,3984341⟩,
  ⟨3714945,3984257⟩,
  ⟨3714855,3984172⟩,
  ⟨3714765,3984088⟩,
  ⟨3714675,3984003⟩,
  ⟨3714585,3983919⟩,
  ⟨3714495,3983835⟩,
  ⟨3714405,3983750⟩,
  ⟨3714315,3983666⟩,
  ⟨3714225,3983581⟩,
  ⟨3714135,3983497⟩,
  ⟨3714045,3983413⟩
]

theorem screenA165100Block05600_05632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05600 screenA165100Boundary05632 screenA165100Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 5600 screenA165100Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows05120_05184 : List CellEndpoint := screenA165100Rows05120_05152++screenA165100Rows05152_05184
theorem screenA165100Block05120_05184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary05184 screenA165100Rows05120_05184 :=
  screenA165100Block05120_05152.append screenA165100Block05152_05184

def screenA165100Rows05184_05248 : List CellEndpoint := screenA165100Rows05184_05216++screenA165100Rows05216_05248
theorem screenA165100Block05184_05248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05184 screenA165100Boundary05248 screenA165100Rows05184_05248 :=
  screenA165100Block05184_05216.append screenA165100Block05216_05248

def screenA165100Rows05120_05248 : List CellEndpoint := screenA165100Rows05120_05184++screenA165100Rows05184_05248
theorem screenA165100Block05120_05248 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary05248 screenA165100Rows05120_05248 :=
  screenA165100Block05120_05184.append screenA165100Block05184_05248

def screenA165100Rows05248_05312 : List CellEndpoint := screenA165100Rows05248_05280++screenA165100Rows05280_05312
theorem screenA165100Block05248_05312 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05248 screenA165100Boundary05312 screenA165100Rows05248_05312 :=
  screenA165100Block05248_05280.append screenA165100Block05280_05312

def screenA165100Rows05312_05376 : List CellEndpoint := screenA165100Rows05312_05344++screenA165100Rows05344_05376
theorem screenA165100Block05312_05376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05312 screenA165100Boundary05376 screenA165100Rows05312_05376 :=
  screenA165100Block05312_05344.append screenA165100Block05344_05376

def screenA165100Rows05248_05376 : List CellEndpoint := screenA165100Rows05248_05312++screenA165100Rows05312_05376
theorem screenA165100Block05248_05376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05248 screenA165100Boundary05376 screenA165100Rows05248_05376 :=
  screenA165100Block05248_05312.append screenA165100Block05312_05376

def screenA165100Rows05120_05376 : List CellEndpoint := screenA165100Rows05120_05248++screenA165100Rows05248_05376
theorem screenA165100Block05120_05376 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary05376 screenA165100Rows05120_05376 :=
  screenA165100Block05120_05248.append screenA165100Block05248_05376

def screenA165100Rows05376_05440 : List CellEndpoint := screenA165100Rows05376_05408++screenA165100Rows05408_05440
theorem screenA165100Block05376_05440 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05376 screenA165100Boundary05440 screenA165100Rows05376_05440 :=
  screenA165100Block05376_05408.append screenA165100Block05408_05440

def screenA165100Rows05440_05504 : List CellEndpoint := screenA165100Rows05440_05472++screenA165100Rows05472_05504
theorem screenA165100Block05440_05504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05440 screenA165100Boundary05504 screenA165100Rows05440_05504 :=
  screenA165100Block05440_05472.append screenA165100Block05472_05504

def screenA165100Rows05376_05504 : List CellEndpoint := screenA165100Rows05376_05440++screenA165100Rows05440_05504
theorem screenA165100Block05376_05504 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05376 screenA165100Boundary05504 screenA165100Rows05376_05504 :=
  screenA165100Block05376_05440.append screenA165100Block05440_05504

def screenA165100Rows05504_05568 : List CellEndpoint := screenA165100Rows05504_05536++screenA165100Rows05536_05568
theorem screenA165100Block05504_05568 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05504 screenA165100Boundary05568 screenA165100Rows05504_05568 :=
  screenA165100Block05504_05536.append screenA165100Block05536_05568

def screenA165100Rows05568_05632 : List CellEndpoint := screenA165100Rows05568_05600++screenA165100Rows05600_05632
theorem screenA165100Block05568_05632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05568 screenA165100Boundary05632 screenA165100Rows05568_05632 :=
  screenA165100Block05568_05600.append screenA165100Block05600_05632

def screenA165100Rows05504_05632 : List CellEndpoint := screenA165100Rows05504_05568++screenA165100Rows05568_05632
theorem screenA165100Block05504_05632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05504 screenA165100Boundary05632 screenA165100Rows05504_05632 :=
  screenA165100Block05504_05568.append screenA165100Block05568_05632

def screenA165100Rows05376_05632 : List CellEndpoint := screenA165100Rows05376_05504++screenA165100Rows05504_05632
theorem screenA165100Block05376_05632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05376 screenA165100Boundary05632 screenA165100Rows05376_05632 :=
  screenA165100Block05376_05504.append screenA165100Block05504_05632

def screenA165100Rows05120_05632 : List CellEndpoint := screenA165100Rows05120_05376++screenA165100Rows05376_05632
theorem screenA165100Block05120_05632 : GridCertificateBlock screenA165100Parameters screenA165100Boundary05120 screenA165100Boundary05632 screenA165100Rows05120_05632 :=
  screenA165100Block05120_05376.append screenA165100Block05376_05632

end V8.RealModel.ScreenGrid
