import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows12288_12320 : List CellEndpoint := [
  ⟨3411700,3705235⟩,
  ⟨3411654,3705194⟩,
  ⟨3411609,3705152⟩,
  ⟨3411563,3705111⟩,
  ⟨3411517,3705070⟩,
  ⟨3411471,3705029⟩,
  ⟨3411425,3704987⟩,
  ⟨3411379,3704946⟩,
  ⟨3411333,3704905⟩,
  ⟨3411287,3704864⟩,
  ⟨3411241,3704822⟩,
  ⟨3411196,3704781⟩,
  ⟨3411150,3704740⟩,
  ⟨3411104,3704699⟩,
  ⟨3411058,3704658⟩,
  ⟨3411012,3704616⟩,
  ⟨3410966,3704575⟩,
  ⟨3410920,3704534⟩,
  ⟨3410874,3704493⟩,
  ⟨3410828,3704452⟩,
  ⟨3410783,3704410⟩,
  ⟨3410737,3704369⟩,
  ⟨3410691,3704328⟩,
  ⟨3410645,3704287⟩,
  ⟨3410599,3704246⟩,
  ⟨3410553,3704204⟩,
  ⟨3410507,3704163⟩,
  ⟨3410462,3704122⟩,
  ⟨3410416,3704081⟩,
  ⟨3410370,3704040⟩,
  ⟨3410324,3703999⟩,
  ⟨3410278,3703957⟩
]

theorem screenA247400Block12288_12320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary12320 screenA247400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12288 screenA247400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12320_12352 : List CellEndpoint := [
  ⟨3410232,3703916⟩,
  ⟨3410187,3703875⟩,
  ⟨3410141,3703834⟩,
  ⟨3410095,3703793⟩,
  ⟨3410049,3703752⟩,
  ⟨3410003,3703710⟩,
  ⟨3409957,3703669⟩,
  ⟨3409912,3703628⟩,
  ⟨3409866,3703587⟩,
  ⟨3409820,3703546⟩,
  ⟨3409774,3703505⟩,
  ⟨3409728,3703464⟩,
  ⟨3409683,3703423⟩,
  ⟨3409637,3703381⟩,
  ⟨3409591,3703340⟩,
  ⟨3409545,3703299⟩,
  ⟨3409499,3703258⟩,
  ⟨3409454,3703217⟩,
  ⟨3409408,3703176⟩,
  ⟨3409362,3703135⟩,
  ⟨3409316,3703094⟩,
  ⟨3409271,3703053⟩,
  ⟨3409225,3703011⟩,
  ⟨3409179,3702970⟩,
  ⟨3409133,3702929⟩,
  ⟨3409088,3702888⟩,
  ⟨3409042,3702847⟩,
  ⟨3408996,3702806⟩,
  ⟨3408950,3702765⟩,
  ⟨3408905,3702724⟩,
  ⟨3408859,3702683⟩,
  ⟨3408813,3702642⟩
]

theorem screenA247400Block12320_12352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12320 screenA247400Boundary12352 screenA247400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12320 screenA247400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12352_12384 : List CellEndpoint := [
  ⟨3408767,3702601⟩,
  ⟨3408722,3702560⟩,
  ⟨3408676,3702519⟩,
  ⟨3408630,3702477⟩,
  ⟨3408584,3702436⟩,
  ⟨3408539,3702395⟩,
  ⟨3408493,3702354⟩,
  ⟨3408447,3702313⟩,
  ⟨3408402,3702272⟩,
  ⟨3408356,3702231⟩,
  ⟨3408310,3702190⟩,
  ⟨3408264,3702149⟩,
  ⟨3408219,3702108⟩,
  ⟨3408173,3702067⟩,
  ⟨3408127,3702026⟩,
  ⟨3408082,3701985⟩,
  ⟨3408036,3701944⟩,
  ⟨3407990,3701903⟩,
  ⟨3407945,3701862⟩,
  ⟨3407899,3701821⟩,
  ⟨3407853,3701780⟩,
  ⟨3407808,3701739⟩,
  ⟨3407762,3701698⟩,
  ⟨3407716,3701657⟩,
  ⟨3407671,3701616⟩,
  ⟨3407625,3701575⟩,
  ⟨3407579,3701534⟩,
  ⟨3407534,3701493⟩,
  ⟨3407488,3701452⟩,
  ⟨3407442,3701411⟩,
  ⟨3407397,3701370⟩,
  ⟨3407351,3701329⟩
]

theorem screenA247400Block12352_12384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12352 screenA247400Boundary12384 screenA247400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12352 screenA247400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12384_12416 : List CellEndpoint := [
  ⟨3407305,3701288⟩,
  ⟨3407260,3701247⟩,
  ⟨3407214,3701206⟩,
  ⟨3407168,3701165⟩,
  ⟨3407123,3701124⟩,
  ⟨3407077,3701083⟩,
  ⟨3407032,3701042⟩,
  ⟨3406986,3701001⟩,
  ⟨3406940,3700960⟩,
  ⟨3406895,3700919⟩,
  ⟨3406849,3700878⟩,
  ⟨3406804,3700838⟩,
  ⟨3406758,3700797⟩,
  ⟨3406712,3700756⟩,
  ⟨3406667,3700715⟩,
  ⟨3406621,3700674⟩,
  ⟨3406576,3700633⟩,
  ⟨3406530,3700592⟩,
  ⟨3406484,3700551⟩,
  ⟨3406439,3700510⟩,
  ⟨3406393,3700469⟩,
  ⟨3406348,3700428⟩,
  ⟨3406302,3700387⟩,
  ⟨3406256,3700346⟩,
  ⟨3406211,3700306⟩,
  ⟨3406165,3700265⟩,
  ⟨3406120,3700224⟩,
  ⟨3406074,3700183⟩,
  ⟨3406029,3700142⟩,
  ⟨3405983,3700101⟩,
  ⟨3405938,3700060⟩,
  ⟨3405892,3700019⟩
]

theorem screenA247400Block12384_12416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12384 screenA247400Boundary12416 screenA247400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12384 screenA247400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12416_12448 : List CellEndpoint := [
  ⟨3405846,3699978⟩,
  ⟨3405801,3699938⟩,
  ⟨3405755,3699897⟩,
  ⟨3405710,3699856⟩,
  ⟨3405664,3699815⟩,
  ⟨3405619,3699774⟩,
  ⟨3405573,3699733⟩,
  ⟨3405528,3699692⟩,
  ⟨3405482,3699652⟩,
  ⟨3405437,3699611⟩,
  ⟨3405391,3699570⟩,
  ⟨3405346,3699529⟩,
  ⟨3405300,3699488⟩,
  ⟨3405254,3699447⟩,
  ⟨3405209,3699406⟩,
  ⟨3405163,3699366⟩,
  ⟨3405118,3699325⟩,
  ⟨3405072,3699284⟩,
  ⟨3405027,3699243⟩,
  ⟨3404981,3699202⟩,
  ⟨3404936,3699161⟩,
  ⟨3404890,3699121⟩,
  ⟨3404845,3699080⟩,
  ⟨3404799,3699039⟩,
  ⟨3404754,3698998⟩,
  ⟨3404708,3698957⟩,
  ⟨3404663,3698917⟩,
  ⟨3404618,3698876⟩,
  ⟨3404572,3698835⟩,
  ⟨3404527,3698794⟩,
  ⟨3404481,3698753⟩,
  ⟨3404436,3698713⟩
]

theorem screenA247400Block12416_12448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12416 screenA247400Boundary12448 screenA247400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12416 screenA247400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12448_12480 : List CellEndpoint := [
  ⟨3404390,3698672⟩,
  ⟨3404345,3698631⟩,
  ⟨3404299,3698590⟩,
  ⟨3404254,3698549⟩,
  ⟨3404208,3698509⟩,
  ⟨3404163,3698468⟩,
  ⟨3404117,3698427⟩,
  ⟨3404072,3698386⟩,
  ⟨3404027,3698346⟩,
  ⟨3403981,3698305⟩,
  ⟨3403936,3698264⟩,
  ⟨3403890,3698223⟩,
  ⟨3403845,3698183⟩,
  ⟨3403799,3698142⟩,
  ⟨3403754,3698101⟩,
  ⟨3403708,3698060⟩,
  ⟨3403663,3698020⟩,
  ⟨3403618,3697979⟩,
  ⟨3403572,3697938⟩,
  ⟨3403527,3697897⟩,
  ⟨3403481,3697857⟩,
  ⟨3403436,3697816⟩,
  ⟨3403391,3697775⟩,
  ⟨3403345,3697734⟩,
  ⟨3403300,3697694⟩,
  ⟨3403254,3697653⟩,
  ⟨3403209,3697612⟩,
  ⟨3403164,3697572⟩,
  ⟨3403118,3697531⟩,
  ⟨3403073,3697490⟩,
  ⟨3403027,3697449⟩,
  ⟨3402982,3697409⟩
]

theorem screenA247400Block12448_12480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12448 screenA247400Boundary12480 screenA247400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12448 screenA247400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12480_12512 : List CellEndpoint := [
  ⟨3402937,3697368⟩,
  ⟨3402891,3697327⟩,
  ⟨3402846,3697287⟩,
  ⟨3402801,3697246⟩,
  ⟨3402755,3697205⟩,
  ⟨3402710,3697165⟩,
  ⟨3402665,3697124⟩,
  ⟨3402619,3697083⟩,
  ⟨3402574,3697043⟩,
  ⟨3402528,3697002⟩,
  ⟨3402483,3696961⟩,
  ⟨3402438,3696921⟩,
  ⟨3402392,3696880⟩,
  ⟨3402347,3696839⟩,
  ⟨3402302,3696799⟩,
  ⟨3402256,3696758⟩,
  ⟨3402211,3696717⟩,
  ⟨3402166,3696677⟩,
  ⟨3402120,3696636⟩,
  ⟨3402075,3696595⟩,
  ⟨3402030,3696555⟩,
  ⟨3401985,3696514⟩,
  ⟨3401939,3696473⟩,
  ⟨3401894,3696433⟩,
  ⟨3401849,3696392⟩,
  ⟨3401803,3696352⟩,
  ⟨3401758,3696311⟩,
  ⟨3401713,3696270⟩,
  ⟨3401667,3696230⟩,
  ⟨3401622,3696189⟩,
  ⟨3401577,3696148⟩,
  ⟨3401532,3696108⟩
]

theorem screenA247400Block12480_12512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12480 screenA247400Boundary12512 screenA247400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12480 screenA247400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12512_12544 : List CellEndpoint := [
  ⟨3401486,3696067⟩,
  ⟨3401441,3696027⟩,
  ⟨3401396,3695986⟩,
  ⟨3401350,3695945⟩,
  ⟨3401305,3695905⟩,
  ⟨3401260,3695864⟩,
  ⟨3401215,3695824⟩,
  ⟨3401169,3695783⟩,
  ⟨3401124,3695743⟩,
  ⟨3401079,3695702⟩,
  ⟨3401034,3695661⟩,
  ⟨3400988,3695621⟩,
  ⟨3400943,3695580⟩,
  ⟨3400898,3695540⟩,
  ⟨3400853,3695499⟩,
  ⟨3400807,3695459⟩,
  ⟨3400762,3695418⟩,
  ⟨3400717,3695377⟩,
  ⟨3400672,3695337⟩,
  ⟨3400626,3695296⟩,
  ⟨3400581,3695256⟩,
  ⟨3400536,3695215⟩,
  ⟨3400491,3695175⟩,
  ⟨3400446,3695134⟩,
  ⟨3400400,3695094⟩,
  ⟨3400355,3695053⟩,
  ⟨3400310,3695013⟩,
  ⟨3400265,3694972⟩,
  ⟨3400219,3694931⟩,
  ⟨3400174,3694891⟩,
  ⟨3400129,3694850⟩,
  ⟨3400084,3694810⟩
]

theorem screenA247400Block12512_12544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12512 screenA247400Boundary12544 screenA247400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12512 screenA247400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12544_12576 : List CellEndpoint := [
  ⟨3400039,3694769⟩,
  ⟨3399993,3694729⟩,
  ⟨3399948,3694688⟩,
  ⟨3399903,3694648⟩,
  ⟨3399858,3694607⟩,
  ⟨3399813,3694567⟩,
  ⟨3399767,3694526⟩,
  ⟨3399722,3694486⟩,
  ⟨3399677,3694445⟩,
  ⟨3399632,3694405⟩,
  ⟨3399587,3694364⟩,
  ⟨3399542,3694324⟩,
  ⟨3399496,3694283⟩,
  ⟨3399451,3694243⟩,
  ⟨3399406,3694203⟩,
  ⟨3399361,3694162⟩,
  ⟨3399316,3694122⟩,
  ⟨3399271,3694081⟩,
  ⟨3399226,3694041⟩,
  ⟨3399180,3694000⟩,
  ⟨3399135,3693960⟩,
  ⟨3399090,3693919⟩,
  ⟨3399045,3693879⟩,
  ⟨3399000,3693838⟩,
  ⟨3398955,3693798⟩,
  ⟨3398910,3693757⟩,
  ⟨3398864,3693717⟩,
  ⟨3398819,3693677⟩,
  ⟨3398774,3693636⟩,
  ⟨3398729,3693596⟩,
  ⟨3398684,3693555⟩,
  ⟨3398639,3693515⟩
]

theorem screenA247400Block12544_12576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12544 screenA247400Boundary12576 screenA247400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12544 screenA247400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12576_12608 : List CellEndpoint := [
  ⟨3398594,3693474⟩,
  ⟨3398549,3693434⟩,
  ⟨3398504,3693394⟩,
  ⟨3398458,3693353⟩,
  ⟨3398413,3693313⟩,
  ⟨3398368,3693272⟩,
  ⟨3398323,3693232⟩,
  ⟨3398278,3693192⟩,
  ⟨3398233,3693151⟩,
  ⟨3398188,3693111⟩,
  ⟨3398143,3693070⟩,
  ⟨3398098,3693030⟩,
  ⟨3398053,3692990⟩,
  ⟨3398008,3692949⟩,
  ⟨3397963,3692909⟩,
  ⟨3397918,3692868⟩,
  ⟨3397872,3692828⟩,
  ⟨3397827,3692788⟩,
  ⟨3397782,3692747⟩,
  ⟨3397737,3692707⟩,
  ⟨3397692,3692667⟩,
  ⟨3397647,3692626⟩,
  ⟨3397602,3692586⟩,
  ⟨3397557,3692545⟩,
  ⟨3397512,3692505⟩,
  ⟨3397467,3692465⟩,
  ⟨3397422,3692424⟩,
  ⟨3397377,3692384⟩,
  ⟨3397332,3692344⟩,
  ⟨3397287,3692303⟩,
  ⟨3397242,3692263⟩,
  ⟨3397197,3692223⟩
]

theorem screenA247400Block12576_12608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12576 screenA247400Boundary12608 screenA247400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12576 screenA247400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12608_12640 : List CellEndpoint := [
  ⟨3397152,3692182⟩,
  ⟨3397107,3692142⟩,
  ⟨3397062,3692102⟩,
  ⟨3397017,3692061⟩,
  ⟨3396972,3692021⟩,
  ⟨3396927,3691981⟩,
  ⟨3396882,3691940⟩,
  ⟨3396837,3691900⟩,
  ⟨3396792,3691860⟩,
  ⟨3396747,3691819⟩,
  ⟨3396702,3691779⟩,
  ⟨3396657,3691739⟩,
  ⟨3396612,3691699⟩,
  ⟨3396567,3691658⟩,
  ⟨3396522,3691618⟩,
  ⟨3396477,3691578⟩,
  ⟨3396432,3691537⟩,
  ⟨3396387,3691497⟩,
  ⟨3396342,3691457⟩,
  ⟨3396297,3691417⟩,
  ⟨3396252,3691376⟩,
  ⟨3396207,3691336⟩,
  ⟨3396162,3691296⟩,
  ⟨3396117,3691255⟩,
  ⟨3396072,3691215⟩,
  ⟨3396027,3691175⟩,
  ⟨3395982,3691135⟩,
  ⟨3395937,3691094⟩,
  ⟨3395892,3691054⟩,
  ⟨3395847,3691014⟩,
  ⟨3395802,3690974⟩,
  ⟨3395758,3690933⟩
]

theorem screenA247400Block12608_12640 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12608 screenA247400Boundary12640 screenA247400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12608 screenA247400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12640_12672 : List CellEndpoint := [
  ⟨3395713,3690893⟩,
  ⟨3395668,3690853⟩,
  ⟨3395623,3690813⟩,
  ⟨3395578,3690772⟩,
  ⟨3395533,3690732⟩,
  ⟨3395488,3690692⟩,
  ⟨3395443,3690652⟩,
  ⟨3395398,3690612⟩,
  ⟨3395353,3690571⟩,
  ⟨3395308,3690531⟩,
  ⟨3395263,3690491⟩,
  ⟨3395218,3690451⟩,
  ⟨3395174,3690410⟩,
  ⟨3395129,3690370⟩,
  ⟨3395084,3690330⟩,
  ⟨3395039,3690290⟩,
  ⟨3394994,3690250⟩,
  ⟨3394949,3690209⟩,
  ⟨3394904,3690169⟩,
  ⟨3394859,3690129⟩,
  ⟨3394814,3690089⟩,
  ⟨3394770,3690049⟩,
  ⟨3394725,3690009⟩,
  ⟨3394680,3689968⟩,
  ⟨3394635,3689928⟩,
  ⟨3394590,3689888⟩,
  ⟨3394545,3689848⟩,
  ⟨3394500,3689808⟩,
  ⟨3394456,3689767⟩,
  ⟨3394411,3689727⟩,
  ⟨3394366,3689687⟩,
  ⟨3394321,3689647⟩
]

theorem screenA247400Block12640_12672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12640 screenA247400Boundary12672 screenA247400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12640 screenA247400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12672_12704 : List CellEndpoint := [
  ⟨3394276,3689607⟩,
  ⟨3394231,3689567⟩,
  ⟨3394186,3689527⟩,
  ⟨3394142,3689486⟩,
  ⟨3394097,3689446⟩,
  ⟨3394052,3689406⟩,
  ⟨3394007,3689366⟩,
  ⟨3393962,3689326⟩,
  ⟨3393917,3689286⟩,
  ⟨3393873,3689246⟩,
  ⟨3393828,3689205⟩,
  ⟨3393783,3689165⟩,
  ⟨3393738,3689125⟩,
  ⟨3393693,3689085⟩,
  ⟨3393649,3689045⟩,
  ⟨3393604,3689005⟩,
  ⟨3393559,3688965⟩,
  ⟨3393514,3688925⟩,
  ⟨3393469,3688885⟩,
  ⟨3393425,3688844⟩,
  ⟨3393380,3688804⟩,
  ⟨3393335,3688764⟩,
  ⟨3393290,3688724⟩,
  ⟨3393245,3688684⟩,
  ⟨3393201,3688644⟩,
  ⟨3393156,3688604⟩,
  ⟨3393111,3688564⟩,
  ⟨3393066,3688524⟩,
  ⟨3393021,3688484⟩,
  ⟨3392977,3688444⟩,
  ⟨3392932,3688403⟩,
  ⟨3392887,3688363⟩
]

theorem screenA247400Block12672_12704 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12672 screenA247400Boundary12704 screenA247400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12672 screenA247400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12704_12736 : List CellEndpoint := [
  ⟨3392842,3688323⟩,
  ⟨3392798,3688283⟩,
  ⟨3392753,3688243⟩,
  ⟨3392708,3688203⟩,
  ⟨3392663,3688163⟩,
  ⟨3392619,3688123⟩,
  ⟨3392574,3688083⟩,
  ⟨3392529,3688043⟩,
  ⟨3392484,3688003⟩,
  ⟨3392440,3687963⟩,
  ⟨3392395,3687923⟩,
  ⟨3392350,3687883⟩,
  ⟨3392306,3687843⟩,
  ⟨3392261,3687803⟩,
  ⟨3392216,3687763⟩,
  ⟨3392171,3687723⟩,
  ⟨3392127,3687683⟩,
  ⟨3392082,3687643⟩,
  ⟨3392037,3687603⟩,
  ⟨3391993,3687563⟩,
  ⟨3391948,3687523⟩,
  ⟨3391903,3687483⟩,
  ⟨3391858,3687443⟩,
  ⟨3391814,3687403⟩,
  ⟨3391769,3687363⟩,
  ⟨3391724,3687323⟩,
  ⟨3391680,3687283⟩,
  ⟨3391635,3687243⟩,
  ⟨3391590,3687203⟩,
  ⟨3391546,3687163⟩,
  ⟨3391501,3687123⟩,
  ⟨3391456,3687083⟩
]

theorem screenA247400Block12704_12736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12704 screenA247400Boundary12736 screenA247400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12704 screenA247400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12736_12768 : List CellEndpoint := [
  ⟨3391412,3687043⟩,
  ⟨3391367,3687003⟩,
  ⟨3391322,3686963⟩,
  ⟨3391278,3686923⟩,
  ⟨3391233,3686883⟩,
  ⟨3391188,3686843⟩,
  ⟨3391144,3686803⟩,
  ⟨3391099,3686763⟩,
  ⟨3391054,3686723⟩,
  ⟨3391010,3686683⟩,
  ⟨3390965,3686643⟩,
  ⟨3390920,3686603⟩,
  ⟨3390876,3686563⟩,
  ⟨3390831,3686523⟩,
  ⟨3390786,3686483⟩,
  ⟨3390742,3686443⟩,
  ⟨3390697,3686403⟩,
  ⟨3390653,3686363⟩,
  ⟨3390608,3686324⟩,
  ⟨3390563,3686284⟩,
  ⟨3390519,3686244⟩,
  ⟨3390474,3686204⟩,
  ⟨3390429,3686164⟩,
  ⟨3390385,3686124⟩,
  ⟨3390340,3686084⟩,
  ⟨3390296,3686044⟩,
  ⟨3390251,3686004⟩,
  ⟨3390206,3685964⟩,
  ⟨3390162,3685924⟩,
  ⟨3390117,3685885⟩,
  ⟨3390073,3685845⟩,
  ⟨3390028,3685805⟩
]

theorem screenA247400Block12736_12768 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12736 screenA247400Boundary12768 screenA247400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12736 screenA247400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12768_12800 : List CellEndpoint := [
  ⟨3389983,3685765⟩,
  ⟨3389939,3685725⟩,
  ⟨3389894,3685685⟩,
  ⟨3389850,3685645⟩,
  ⟨3389805,3685605⟩,
  ⟨3389761,3685565⟩,
  ⟨3389716,3685526⟩,
  ⟨3389671,3685486⟩,
  ⟨3389627,3685446⟩,
  ⟨3389582,3685406⟩,
  ⟨3389538,3685366⟩,
  ⟨3389493,3685326⟩,
  ⟨3389449,3685286⟩,
  ⟨3389404,3685247⟩,
  ⟨3389359,3685207⟩,
  ⟨3389315,3685167⟩,
  ⟨3389270,3685127⟩,
  ⟨3389226,3685087⟩,
  ⟨3389181,3685047⟩,
  ⟨3389137,3685007⟩,
  ⟨3389092,3684968⟩,
  ⟨3389048,3684928⟩,
  ⟨3389003,3684888⟩,
  ⟨3388959,3684848⟩,
  ⟨3388914,3684808⟩,
  ⟨3388870,3684768⟩,
  ⟨3388825,3684729⟩,
  ⟨3388781,3684689⟩,
  ⟨3388736,3684649⟩,
  ⟨3388691,3684609⟩,
  ⟨3388647,3684569⟩,
  ⟨3388602,3684530⟩
]

theorem screenA247400Block12768_12800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12768 screenA247400Boundary12800 screenA247400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12768 screenA247400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12288_12352 : List CellEndpoint := screenA247400Rows12288_12320++screenA247400Rows12320_12352
theorem screenA247400Block12288_12352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary12352 screenA247400Rows12288_12352 :=
  screenA247400Block12288_12320.append screenA247400Block12320_12352

def screenA247400Rows12352_12416 : List CellEndpoint := screenA247400Rows12352_12384++screenA247400Rows12384_12416
theorem screenA247400Block12352_12416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12352 screenA247400Boundary12416 screenA247400Rows12352_12416 :=
  screenA247400Block12352_12384.append screenA247400Block12384_12416

def screenA247400Rows12288_12416 : List CellEndpoint := screenA247400Rows12288_12352++screenA247400Rows12352_12416
theorem screenA247400Block12288_12416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary12416 screenA247400Rows12288_12416 :=
  screenA247400Block12288_12352.append screenA247400Block12352_12416

def screenA247400Rows12416_12480 : List CellEndpoint := screenA247400Rows12416_12448++screenA247400Rows12448_12480
theorem screenA247400Block12416_12480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12416 screenA247400Boundary12480 screenA247400Rows12416_12480 :=
  screenA247400Block12416_12448.append screenA247400Block12448_12480

def screenA247400Rows12480_12544 : List CellEndpoint := screenA247400Rows12480_12512++screenA247400Rows12512_12544
theorem screenA247400Block12480_12544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12480 screenA247400Boundary12544 screenA247400Rows12480_12544 :=
  screenA247400Block12480_12512.append screenA247400Block12512_12544

def screenA247400Rows12416_12544 : List CellEndpoint := screenA247400Rows12416_12480++screenA247400Rows12480_12544
theorem screenA247400Block12416_12544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12416 screenA247400Boundary12544 screenA247400Rows12416_12544 :=
  screenA247400Block12416_12480.append screenA247400Block12480_12544

def screenA247400Rows12288_12544 : List CellEndpoint := screenA247400Rows12288_12416++screenA247400Rows12416_12544
theorem screenA247400Block12288_12544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary12544 screenA247400Rows12288_12544 :=
  screenA247400Block12288_12416.append screenA247400Block12416_12544

def screenA247400Rows12544_12608 : List CellEndpoint := screenA247400Rows12544_12576++screenA247400Rows12576_12608
theorem screenA247400Block12544_12608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12544 screenA247400Boundary12608 screenA247400Rows12544_12608 :=
  screenA247400Block12544_12576.append screenA247400Block12576_12608

def screenA247400Rows12608_12672 : List CellEndpoint := screenA247400Rows12608_12640++screenA247400Rows12640_12672
theorem screenA247400Block12608_12672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12608 screenA247400Boundary12672 screenA247400Rows12608_12672 :=
  screenA247400Block12608_12640.append screenA247400Block12640_12672

def screenA247400Rows12544_12672 : List CellEndpoint := screenA247400Rows12544_12608++screenA247400Rows12608_12672
theorem screenA247400Block12544_12672 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12544 screenA247400Boundary12672 screenA247400Rows12544_12672 :=
  screenA247400Block12544_12608.append screenA247400Block12608_12672

def screenA247400Rows12672_12736 : List CellEndpoint := screenA247400Rows12672_12704++screenA247400Rows12704_12736
theorem screenA247400Block12672_12736 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12672 screenA247400Boundary12736 screenA247400Rows12672_12736 :=
  screenA247400Block12672_12704.append screenA247400Block12704_12736

def screenA247400Rows12736_12800 : List CellEndpoint := screenA247400Rows12736_12768++screenA247400Rows12768_12800
theorem screenA247400Block12736_12800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12736 screenA247400Boundary12800 screenA247400Rows12736_12800 :=
  screenA247400Block12736_12768.append screenA247400Block12768_12800

def screenA247400Rows12672_12800 : List CellEndpoint := screenA247400Rows12672_12736++screenA247400Rows12736_12800
theorem screenA247400Block12672_12800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12672 screenA247400Boundary12800 screenA247400Rows12672_12800 :=
  screenA247400Block12672_12736.append screenA247400Block12736_12800

def screenA247400Rows12544_12800 : List CellEndpoint := screenA247400Rows12544_12672++screenA247400Rows12672_12800
theorem screenA247400Block12544_12800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12544 screenA247400Boundary12800 screenA247400Rows12544_12800 :=
  screenA247400Block12544_12672.append screenA247400Block12672_12800

def screenA247400Rows12288_12800 : List CellEndpoint := screenA247400Rows12288_12544++screenA247400Rows12544_12800
theorem screenA247400Block12288_12800 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12288 screenA247400Boundary12800 screenA247400Rows12288_12800 :=
  screenA247400Block12288_12544.append screenA247400Block12544_12800

end V8.RealModel.ScreenGrid
