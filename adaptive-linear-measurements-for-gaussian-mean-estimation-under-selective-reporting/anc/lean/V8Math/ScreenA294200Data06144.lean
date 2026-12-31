import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows06144_06176 : List CellEndpoint := [
  ⟨3820865,4083801⟩,
  ⟨3820785,4083725⟩,
  ⟨3820705,4083650⟩,
  ⟨3820625,4083574⟩,
  ⟨3820544,4083499⟩,
  ⟨3820464,4083423⟩,
  ⟨3820384,4083347⟩,
  ⟨3820303,4083272⟩,
  ⟨3820223,4083196⟩,
  ⟨3820143,4083121⟩,
  ⟨3820063,4083045⟩,
  ⟨3819983,4082970⟩,
  ⟨3819902,4082894⟩,
  ⟨3819822,4082819⟩,
  ⟨3819742,4082743⟩,
  ⟨3819662,4082668⟩,
  ⟨3819582,4082593⟩,
  ⟨3819502,4082517⟩,
  ⟨3819422,4082442⟩,
  ⟨3819341,4082366⟩,
  ⟨3819261,4082291⟩,
  ⟨3819181,4082216⟩,
  ⟨3819101,4082140⟩,
  ⟨3819021,4082065⟩,
  ⟨3818941,4081989⟩,
  ⟨3818861,4081914⟩,
  ⟨3818781,4081839⟩,
  ⟨3818701,4081764⟩,
  ⟨3818621,4081688⟩,
  ⟨3818541,4081613⟩,
  ⟨3818461,4081538⟩,
  ⟨3818381,4081462⟩
]

theorem screenA294200Block06144_06176 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary06176 screenA294200Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6144 screenA294200Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06176_06208 : List CellEndpoint := [
  ⟨3818301,4081387⟩,
  ⟨3818221,4081312⟩,
  ⟨3818141,4081237⟩,
  ⟨3818061,4081161⟩,
  ⟨3817981,4081086⟩,
  ⟨3817901,4081011⟩,
  ⟨3817822,4080936⟩,
  ⟨3817742,4080861⟩,
  ⟨3817662,4080785⟩,
  ⟨3817582,4080710⟩,
  ⟨3817502,4080635⟩,
  ⟨3817422,4080560⟩,
  ⟨3817342,4080485⟩,
  ⟨3817263,4080410⟩,
  ⟨3817183,4080335⟩,
  ⟨3817103,4080260⟩,
  ⟨3817023,4080184⟩,
  ⟨3816943,4080109⟩,
  ⟨3816864,4080034⟩,
  ⟨3816784,4079959⟩,
  ⟨3816704,4079884⟩,
  ⟨3816625,4079809⟩,
  ⟨3816545,4079734⟩,
  ⟨3816465,4079659⟩,
  ⟨3816385,4079584⟩,
  ⟨3816306,4079509⟩,
  ⟨3816226,4079434⟩,
  ⟨3816146,4079359⟩,
  ⟨3816067,4079284⟩,
  ⟨3815987,4079209⟩,
  ⟨3815908,4079134⟩,
  ⟨3815828,4079059⟩
]

theorem screenA294200Block06176_06208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06176 screenA294200Boundary06208 screenA294200Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6176 screenA294200Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06208_06240 : List CellEndpoint := [
  ⟨3815748,4078985⟩,
  ⟨3815669,4078910⟩,
  ⟨3815589,4078835⟩,
  ⟨3815510,4078760⟩,
  ⟨3815430,4078685⟩,
  ⟨3815350,4078610⟩,
  ⟨3815271,4078535⟩,
  ⟨3815191,4078461⟩,
  ⟨3815112,4078386⟩,
  ⟨3815032,4078311⟩,
  ⟨3814953,4078236⟩,
  ⟨3814873,4078161⟩,
  ⟨3814794,4078086⟩,
  ⟨3814715,4078012⟩,
  ⟨3814635,4077937⟩,
  ⟨3814556,4077862⟩,
  ⟨3814476,4077787⟩,
  ⟨3814397,4077713⟩,
  ⟨3814317,4077638⟩,
  ⟨3814238,4077563⟩,
  ⟨3814159,4077489⟩,
  ⟨3814079,4077414⟩,
  ⟨3814000,4077339⟩,
  ⟨3813921,4077265⟩,
  ⟨3813841,4077190⟩,
  ⟨3813762,4077115⟩,
  ⟨3813683,4077041⟩,
  ⟨3813603,4076966⟩,
  ⟨3813524,4076891⟩,
  ⟨3813445,4076817⟩,
  ⟨3813366,4076742⟩,
  ⟨3813286,4076668⟩
]

theorem screenA294200Block06208_06240 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06208 screenA294200Boundary06240 screenA294200Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6208 screenA294200Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06240_06272 : List CellEndpoint := [
  ⟨3813207,4076593⟩,
  ⟨3813128,4076519⟩,
  ⟨3813049,4076444⟩,
  ⟨3812969,4076370⟩,
  ⟨3812890,4076295⟩,
  ⟨3812811,4076220⟩,
  ⟨3812732,4076146⟩,
  ⟨3812653,4076071⟩,
  ⟨3812574,4075997⟩,
  ⟨3812494,4075923⟩,
  ⟨3812415,4075848⟩,
  ⟨3812336,4075774⟩,
  ⟨3812257,4075699⟩,
  ⟨3812178,4075625⟩,
  ⟨3812099,4075550⟩,
  ⟨3812020,4075476⟩,
  ⟨3811941,4075402⟩,
  ⟨3811862,4075327⟩,
  ⟨3811783,4075253⟩,
  ⟨3811704,4075178⟩,
  ⟨3811625,4075104⟩,
  ⟨3811546,4075030⟩,
  ⟨3811467,4074955⟩,
  ⟨3811388,4074881⟩,
  ⟨3811309,4074807⟩,
  ⟨3811230,4074732⟩,
  ⟨3811151,4074658⟩,
  ⟨3811072,4074584⟩,
  ⟨3810993,4074510⟩,
  ⟨3810914,4074435⟩,
  ⟨3810835,4074361⟩,
  ⟨3810756,4074287⟩
]

theorem screenA294200Block06240_06272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06240 screenA294200Boundary06272 screenA294200Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6240 screenA294200Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06272_06304 : List CellEndpoint := [
  ⟨3810677,4074213⟩,
  ⟨3810598,4074138⟩,
  ⟨3810520,4074064⟩,
  ⟨3810441,4073990⟩,
  ⟨3810362,4073916⟩,
  ⟨3810283,4073842⟩,
  ⟨3810204,4073768⟩,
  ⟨3810125,4073693⟩,
  ⟨3810047,4073619⟩,
  ⟨3809968,4073545⟩,
  ⟨3809889,4073471⟩,
  ⟨3809810,4073397⟩,
  ⟨3809731,4073323⟩,
  ⟨3809653,4073249⟩,
  ⟨3809574,4073175⟩,
  ⟨3809495,4073101⟩,
  ⟨3809417,4073026⟩,
  ⟨3809338,4072952⟩,
  ⟨3809259,4072878⟩,
  ⟨3809181,4072804⟩,
  ⟨3809102,4072730⟩,
  ⟨3809023,4072656⟩,
  ⟨3808945,4072582⟩,
  ⟨3808866,4072508⟩,
  ⟨3808787,4072434⟩,
  ⟨3808709,4072360⟩,
  ⟨3808630,4072287⟩,
  ⟨3808552,4072213⟩,
  ⟨3808473,4072139⟩,
  ⟨3808394,4072065⟩,
  ⟨3808316,4071991⟩,
  ⟨3808237,4071917⟩
]

theorem screenA294200Block06272_06304 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06272 screenA294200Boundary06304 screenA294200Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6272 screenA294200Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06304_06336 : List CellEndpoint := [
  ⟨3808159,4071843⟩,
  ⟨3808080,4071769⟩,
  ⟨3808002,4071695⟩,
  ⟨3807923,4071621⟩,
  ⟨3807845,4071548⟩,
  ⟨3807766,4071474⟩,
  ⟨3807688,4071400⟩,
  ⟨3807609,4071326⟩,
  ⟨3807531,4071252⟩,
  ⟨3807452,4071179⟩,
  ⟨3807374,4071105⟩,
  ⟨3807296,4071031⟩,
  ⟨3807217,4070957⟩,
  ⟨3807139,4070883⟩,
  ⟨3807060,4070810⟩,
  ⟨3806982,4070736⟩,
  ⟨3806904,4070662⟩,
  ⟨3806825,4070589⟩,
  ⟨3806747,4070515⟩,
  ⟨3806669,4070441⟩,
  ⟨3806590,4070368⟩,
  ⟨3806512,4070294⟩,
  ⟨3806434,4070220⟩,
  ⟨3806355,4070147⟩,
  ⟨3806277,4070073⟩,
  ⟨3806199,4069999⟩,
  ⟨3806121,4069926⟩,
  ⟨3806042,4069852⟩,
  ⟨3805964,4069778⟩,
  ⟨3805886,4069705⟩,
  ⟨3805808,4069631⟩,
  ⟨3805730,4069558⟩
]

theorem screenA294200Block06304_06336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06304 screenA294200Boundary06336 screenA294200Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6304 screenA294200Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06336_06368 : List CellEndpoint := [
  ⟨3805651,4069484⟩,
  ⟨3805573,4069411⟩,
  ⟨3805495,4069337⟩,
  ⟨3805417,4069264⟩,
  ⟨3805339,4069190⟩,
  ⟨3805261,4069117⟩,
  ⟨3805183,4069043⟩,
  ⟨3805104,4068970⟩,
  ⟨3805026,4068896⟩,
  ⟨3804948,4068823⟩,
  ⟨3804870,4068749⟩,
  ⟨3804792,4068676⟩,
  ⟨3804714,4068602⟩,
  ⟨3804636,4068529⟩,
  ⟨3804558,4068456⟩,
  ⟨3804480,4068382⟩,
  ⟨3804402,4068309⟩,
  ⟨3804324,4068235⟩,
  ⟨3804246,4068162⟩,
  ⟨3804168,4068089⟩,
  ⟨3804090,4068015⟩,
  ⟨3804012,4067942⟩,
  ⟨3803934,4067869⟩,
  ⟨3803856,4067795⟩,
  ⟨3803778,4067722⟩,
  ⟨3803700,4067649⟩,
  ⟨3803622,4067575⟩,
  ⟨3803544,4067502⟩,
  ⟨3803467,4067429⟩,
  ⟨3803389,4067356⟩,
  ⟨3803311,4067282⟩,
  ⟨3803233,4067209⟩
]

theorem screenA294200Block06336_06368 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06336 screenA294200Boundary06368 screenA294200Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6336 screenA294200Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06368_06400 : List CellEndpoint := [
  ⟨3803155,4067136⟩,
  ⟨3803077,4067063⟩,
  ⟨3802999,4066990⟩,
  ⟨3802922,4066916⟩,
  ⟨3802844,4066843⟩,
  ⟨3802766,4066770⟩,
  ⟨3802688,4066697⟩,
  ⟨3802611,4066624⟩,
  ⟨3802533,4066551⟩,
  ⟨3802455,4066477⟩,
  ⟨3802377,4066404⟩,
  ⟨3802300,4066331⟩,
  ⟨3802222,4066258⟩,
  ⟨3802144,4066185⟩,
  ⟨3802066,4066112⟩,
  ⟨3801989,4066039⟩,
  ⟨3801911,4065966⟩,
  ⟨3801833,4065893⟩,
  ⟨3801756,4065820⟩,
  ⟨3801678,4065747⟩,
  ⟨3801601,4065674⟩,
  ⟨3801523,4065601⟩,
  ⟨3801445,4065528⟩,
  ⟨3801368,4065455⟩,
  ⟨3801290,4065382⟩,
  ⟨3801213,4065309⟩,
  ⟨3801135,4065236⟩,
  ⟨3801057,4065163⟩,
  ⟨3800980,4065090⟩,
  ⟨3800902,4065017⟩,
  ⟨3800825,4064944⟩,
  ⟨3800747,4064871⟩
]

theorem screenA294200Block06368_06400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06368 screenA294200Boundary06400 screenA294200Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6368 screenA294200Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06400_06432 : List CellEndpoint := [
  ⟨3800670,4064798⟩,
  ⟨3800592,4064725⟩,
  ⟨3800515,4064653⟩,
  ⟨3800437,4064580⟩,
  ⟨3800360,4064507⟩,
  ⟨3800283,4064434⟩,
  ⟨3800205,4064361⟩,
  ⟨3800128,4064288⟩,
  ⟨3800050,4064216⟩,
  ⟨3799973,4064143⟩,
  ⟨3799895,4064070⟩,
  ⟨3799818,4063997⟩,
  ⟨3799741,4063924⟩,
  ⟨3799663,4063852⟩,
  ⟨3799586,4063779⟩,
  ⟨3799509,4063706⟩,
  ⟨3799431,4063633⟩,
  ⟨3799354,4063561⟩,
  ⟨3799277,4063488⟩,
  ⟨3799199,4063415⟩,
  ⟨3799122,4063343⟩,
  ⟨3799045,4063270⟩,
  ⟨3798968,4063197⟩,
  ⟨3798890,4063125⟩,
  ⟨3798813,4063052⟩,
  ⟨3798736,4062979⟩,
  ⟨3798659,4062907⟩,
  ⟨3798581,4062834⟩,
  ⟨3798504,4062761⟩,
  ⟨3798427,4062689⟩,
  ⟨3798350,4062616⟩,
  ⟨3798273,4062544⟩
]

theorem screenA294200Block06400_06432 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06400 screenA294200Boundary06432 screenA294200Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6400 screenA294200Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06432_06464 : List CellEndpoint := [
  ⟨3798195,4062471⟩,
  ⟨3798118,4062399⟩,
  ⟨3798041,4062326⟩,
  ⟨3797964,4062253⟩,
  ⟨3797887,4062181⟩,
  ⟨3797810,4062108⟩,
  ⟨3797733,4062036⟩,
  ⟨3797656,4061963⟩,
  ⟨3797578,4061891⟩,
  ⟨3797501,4061818⟩,
  ⟨3797424,4061746⟩,
  ⟨3797347,4061674⟩,
  ⟨3797270,4061601⟩,
  ⟨3797193,4061529⟩,
  ⟨3797116,4061456⟩,
  ⟨3797039,4061384⟩,
  ⟨3796962,4061311⟩,
  ⟨3796885,4061239⟩,
  ⟨3796808,4061167⟩,
  ⟨3796731,4061094⟩,
  ⟨3796654,4061022⟩,
  ⟨3796577,4060950⟩,
  ⟨3796500,4060877⟩,
  ⟨3796424,4060805⟩,
  ⟨3796347,4060733⟩,
  ⟨3796270,4060660⟩,
  ⟨3796193,4060588⟩,
  ⟨3796116,4060516⟩,
  ⟨3796039,4060443⟩,
  ⟨3795962,4060371⟩,
  ⟨3795885,4060299⟩,
  ⟨3795809,4060227⟩
]

theorem screenA294200Block06432_06464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06432 screenA294200Boundary06464 screenA294200Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6432 screenA294200Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06464_06496 : List CellEndpoint := [
  ⟨3795732,4060154⟩,
  ⟨3795655,4060082⟩,
  ⟨3795578,4060010⟩,
  ⟨3795501,4059938⟩,
  ⟨3795425,4059865⟩,
  ⟨3795348,4059793⟩,
  ⟨3795271,4059721⟩,
  ⟨3795194,4059649⟩,
  ⟨3795117,4059577⟩,
  ⟨3795041,4059505⟩,
  ⟨3794964,4059432⟩,
  ⟨3794887,4059360⟩,
  ⟨3794811,4059288⟩,
  ⟨3794734,4059216⟩,
  ⟨3794657,4059144⟩,
  ⟨3794581,4059072⟩,
  ⟨3794504,4059000⟩,
  ⟨3794427,4058928⟩,
  ⟨3794351,4058856⟩,
  ⟨3794274,4058784⟩,
  ⟨3794197,4058711⟩,
  ⟨3794121,4058639⟩,
  ⟨3794044,4058567⟩,
  ⟨3793968,4058495⟩,
  ⟨3793891,4058423⟩,
  ⟨3793814,4058351⟩,
  ⟨3793738,4058279⟩,
  ⟨3793661,4058207⟩,
  ⟨3793585,4058135⟩,
  ⟨3793508,4058064⟩,
  ⟨3793432,4057992⟩,
  ⟨3793355,4057920⟩
]

theorem screenA294200Block06464_06496 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06464 screenA294200Boundary06496 screenA294200Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6464 screenA294200Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06496_06528 : List CellEndpoint := [
  ⟨3793279,4057848⟩,
  ⟨3793202,4057776⟩,
  ⟨3793126,4057704⟩,
  ⟨3793049,4057632⟩,
  ⟨3792973,4057560⟩,
  ⟨3792896,4057488⟩,
  ⟨3792820,4057416⟩,
  ⟨3792744,4057344⟩,
  ⟨3792667,4057273⟩,
  ⟨3792591,4057201⟩,
  ⟨3792514,4057129⟩,
  ⟨3792438,4057057⟩,
  ⟨3792362,4056985⟩,
  ⟨3792285,4056914⟩,
  ⟨3792209,4056842⟩,
  ⟨3792132,4056770⟩,
  ⟨3792056,4056698⟩,
  ⟨3791980,4056626⟩,
  ⟨3791904,4056555⟩,
  ⟨3791827,4056483⟩,
  ⟨3791751,4056411⟩,
  ⟨3791675,4056340⟩,
  ⟨3791598,4056268⟩,
  ⟨3791522,4056196⟩,
  ⟨3791446,4056124⟩,
  ⟨3791370,4056053⟩,
  ⟨3791293,4055981⟩,
  ⟨3791217,4055909⟩,
  ⟨3791141,4055838⟩,
  ⟨3791065,4055766⟩,
  ⟨3790989,4055694⟩,
  ⟨3790912,4055623⟩
]

theorem screenA294200Block06496_06528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06496 screenA294200Boundary06528 screenA294200Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6496 screenA294200Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06528_06560 : List CellEndpoint := [
  ⟨3790836,4055551⟩,
  ⟨3790760,4055480⟩,
  ⟨3790684,4055408⟩,
  ⟨3790608,4055336⟩,
  ⟨3790532,4055265⟩,
  ⟨3790456,4055193⟩,
  ⟨3790379,4055122⟩,
  ⟨3790303,4055050⟩,
  ⟨3790227,4054979⟩,
  ⟨3790151,4054907⟩,
  ⟨3790075,4054836⟩,
  ⟨3789999,4054764⟩,
  ⟨3789923,4054693⟩,
  ⟨3789847,4054621⟩,
  ⟨3789771,4054550⟩,
  ⟨3789695,4054478⟩,
  ⟨3789619,4054407⟩,
  ⟨3789543,4054335⟩,
  ⟨3789467,4054264⟩,
  ⟨3789391,4054193⟩,
  ⟨3789315,4054121⟩,
  ⟨3789239,4054050⟩,
  ⟨3789163,4053978⟩,
  ⟨3789087,4053907⟩,
  ⟨3789011,4053836⟩,
  ⟨3788935,4053764⟩,
  ⟨3788859,4053693⟩,
  ⟨3788783,4053621⟩,
  ⟨3788708,4053550⟩,
  ⟨3788632,4053479⟩,
  ⟨3788556,4053407⟩,
  ⟨3788480,4053336⟩
]

theorem screenA294200Block06528_06560 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06528 screenA294200Boundary06560 screenA294200Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6528 screenA294200Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06560_06592 : List CellEndpoint := [
  ⟨3788404,4053265⟩,
  ⟨3788328,4053194⟩,
  ⟨3788252,4053122⟩,
  ⟨3788177,4053051⟩,
  ⟨3788101,4052980⟩,
  ⟨3788025,4052909⟩,
  ⟨3787949,4052837⟩,
  ⟨3787874,4052766⟩,
  ⟨3787798,4052695⟩,
  ⟨3787722,4052624⟩,
  ⟨3787646,4052552⟩,
  ⟨3787571,4052481⟩,
  ⟨3787495,4052410⟩,
  ⟨3787419,4052339⟩,
  ⟨3787343,4052268⟩,
  ⟨3787268,4052197⟩,
  ⟨3787192,4052125⟩,
  ⟨3787116,4052054⟩,
  ⟨3787041,4051983⟩,
  ⟨3786965,4051912⟩,
  ⟨3786889,4051841⟩,
  ⟨3786814,4051770⟩,
  ⟨3786738,4051699⟩,
  ⟨3786663,4051628⟩,
  ⟨3786587,4051557⟩,
  ⟨3786511,4051486⟩,
  ⟨3786436,4051415⟩,
  ⟨3786360,4051344⟩,
  ⟨3786285,4051272⟩,
  ⟨3786209,4051201⟩,
  ⟨3786134,4051130⟩,
  ⟨3786058,4051059⟩
]

theorem screenA294200Block06560_06592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06560 screenA294200Boundary06592 screenA294200Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6560 screenA294200Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06592_06624 : List CellEndpoint := [
  ⟨3785982,4050988⟩,
  ⟨3785907,4050918⟩,
  ⟨3785831,4050847⟩,
  ⟨3785756,4050776⟩,
  ⟨3785680,4050705⟩,
  ⟨3785605,4050634⟩,
  ⟨3785530,4050563⟩,
  ⟨3785454,4050492⟩,
  ⟨3785379,4050421⟩,
  ⟨3785303,4050350⟩,
  ⟨3785228,4050279⟩,
  ⟨3785152,4050208⟩,
  ⟨3785077,4050137⟩,
  ⟨3785002,4050067⟩,
  ⟨3784926,4049996⟩,
  ⟨3784851,4049925⟩,
  ⟨3784775,4049854⟩,
  ⟨3784700,4049783⟩,
  ⟨3784625,4049712⟩,
  ⟨3784549,4049642⟩,
  ⟨3784474,4049571⟩,
  ⟨3784399,4049500⟩,
  ⟨3784324,4049429⟩,
  ⟨3784248,4049358⟩,
  ⟨3784173,4049288⟩,
  ⟨3784098,4049217⟩,
  ⟨3784022,4049146⟩,
  ⟨3783947,4049075⟩,
  ⟨3783872,4049005⟩,
  ⟨3783797,4048934⟩,
  ⟨3783721,4048863⟩,
  ⟨3783646,4048793⟩
]

theorem screenA294200Block06592_06624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06592 screenA294200Boundary06624 screenA294200Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6592 screenA294200Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06624_06656 : List CellEndpoint := [
  ⟨3783571,4048722⟩,
  ⟨3783496,4048651⟩,
  ⟨3783421,4048581⟩,
  ⟨3783346,4048510⟩,
  ⟨3783270,4048439⟩,
  ⟨3783195,4048369⟩,
  ⟨3783120,4048298⟩,
  ⟨3783045,4048227⟩,
  ⟨3782970,4048157⟩,
  ⟨3782895,4048086⟩,
  ⟨3782820,4048016⟩,
  ⟨3782744,4047945⟩,
  ⟨3782669,4047875⟩,
  ⟨3782594,4047804⟩,
  ⟨3782519,4047733⟩,
  ⟨3782444,4047663⟩,
  ⟨3782369,4047592⟩,
  ⟨3782294,4047522⟩,
  ⟨3782219,4047451⟩,
  ⟨3782144,4047381⟩,
  ⟨3782069,4047310⟩,
  ⟨3781994,4047240⟩,
  ⟨3781919,4047169⟩,
  ⟨3781844,4047099⟩,
  ⟨3781769,4047028⟩,
  ⟨3781694,4046958⟩,
  ⟨3781619,4046888⟩,
  ⟨3781544,4046817⟩,
  ⟨3781469,4046747⟩,
  ⟨3781394,4046676⟩,
  ⟨3781320,4046606⟩,
  ⟨3781245,4046536⟩
]

theorem screenA294200Block06624_06656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06624 screenA294200Boundary06656 screenA294200Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6624 screenA294200Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06144_06208 : List CellEndpoint := screenA294200Rows06144_06176++screenA294200Rows06176_06208
theorem screenA294200Block06144_06208 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary06208 screenA294200Rows06144_06208 :=
  screenA294200Block06144_06176.append screenA294200Block06176_06208

def screenA294200Rows06208_06272 : List CellEndpoint := screenA294200Rows06208_06240++screenA294200Rows06240_06272
theorem screenA294200Block06208_06272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06208 screenA294200Boundary06272 screenA294200Rows06208_06272 :=
  screenA294200Block06208_06240.append screenA294200Block06240_06272

def screenA294200Rows06144_06272 : List CellEndpoint := screenA294200Rows06144_06208++screenA294200Rows06208_06272
theorem screenA294200Block06144_06272 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary06272 screenA294200Rows06144_06272 :=
  screenA294200Block06144_06208.append screenA294200Block06208_06272

def screenA294200Rows06272_06336 : List CellEndpoint := screenA294200Rows06272_06304++screenA294200Rows06304_06336
theorem screenA294200Block06272_06336 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06272 screenA294200Boundary06336 screenA294200Rows06272_06336 :=
  screenA294200Block06272_06304.append screenA294200Block06304_06336

def screenA294200Rows06336_06400 : List CellEndpoint := screenA294200Rows06336_06368++screenA294200Rows06368_06400
theorem screenA294200Block06336_06400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06336 screenA294200Boundary06400 screenA294200Rows06336_06400 :=
  screenA294200Block06336_06368.append screenA294200Block06368_06400

def screenA294200Rows06272_06400 : List CellEndpoint := screenA294200Rows06272_06336++screenA294200Rows06336_06400
theorem screenA294200Block06272_06400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06272 screenA294200Boundary06400 screenA294200Rows06272_06400 :=
  screenA294200Block06272_06336.append screenA294200Block06336_06400

def screenA294200Rows06144_06400 : List CellEndpoint := screenA294200Rows06144_06272++screenA294200Rows06272_06400
theorem screenA294200Block06144_06400 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary06400 screenA294200Rows06144_06400 :=
  screenA294200Block06144_06272.append screenA294200Block06272_06400

def screenA294200Rows06400_06464 : List CellEndpoint := screenA294200Rows06400_06432++screenA294200Rows06432_06464
theorem screenA294200Block06400_06464 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06400 screenA294200Boundary06464 screenA294200Rows06400_06464 :=
  screenA294200Block06400_06432.append screenA294200Block06432_06464

def screenA294200Rows06464_06528 : List CellEndpoint := screenA294200Rows06464_06496++screenA294200Rows06496_06528
theorem screenA294200Block06464_06528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06464 screenA294200Boundary06528 screenA294200Rows06464_06528 :=
  screenA294200Block06464_06496.append screenA294200Block06496_06528

def screenA294200Rows06400_06528 : List CellEndpoint := screenA294200Rows06400_06464++screenA294200Rows06464_06528
theorem screenA294200Block06400_06528 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06400 screenA294200Boundary06528 screenA294200Rows06400_06528 :=
  screenA294200Block06400_06464.append screenA294200Block06464_06528

def screenA294200Rows06528_06592 : List CellEndpoint := screenA294200Rows06528_06560++screenA294200Rows06560_06592
theorem screenA294200Block06528_06592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06528 screenA294200Boundary06592 screenA294200Rows06528_06592 :=
  screenA294200Block06528_06560.append screenA294200Block06560_06592

def screenA294200Rows06592_06656 : List CellEndpoint := screenA294200Rows06592_06624++screenA294200Rows06624_06656
theorem screenA294200Block06592_06656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06592 screenA294200Boundary06656 screenA294200Rows06592_06656 :=
  screenA294200Block06592_06624.append screenA294200Block06624_06656

def screenA294200Rows06528_06656 : List CellEndpoint := screenA294200Rows06528_06592++screenA294200Rows06592_06656
theorem screenA294200Block06528_06656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06528 screenA294200Boundary06656 screenA294200Rows06528_06656 :=
  screenA294200Block06528_06592.append screenA294200Block06592_06656

def screenA294200Rows06400_06656 : List CellEndpoint := screenA294200Rows06400_06528++screenA294200Rows06528_06656
theorem screenA294200Block06400_06656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06400 screenA294200Boundary06656 screenA294200Rows06400_06656 :=
  screenA294200Block06400_06528.append screenA294200Block06528_06656

def screenA294200Rows06144_06656 : List CellEndpoint := screenA294200Rows06144_06400++screenA294200Rows06400_06656
theorem screenA294200Block06144_06656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06144 screenA294200Boundary06656 screenA294200Rows06144_06656 :=
  screenA294200Block06144_06400.append screenA294200Block06400_06656

end V8.RealModel.ScreenGrid
