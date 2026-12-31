import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows08192_08224 : List CellEndpoint := [
  ⟨3726123,3994981⟩,
  ⟨3726061,3994923⟩,
  ⟨3726000,3994866⟩,
  ⟨3725938,3994808⟩,
  ⟨3725876,3994750⟩,
  ⟨3725814,3994692⟩,
  ⟨3725752,3994634⟩,
  ⟨3725690,3994576⟩,
  ⟨3725628,3994519⟩,
  ⟨3725567,3994461⟩,
  ⟨3725505,3994403⟩,
  ⟨3725443,3994345⟩,
  ⟨3725381,3994288⟩,
  ⟨3725319,3994230⟩,
  ⟨3725258,3994172⟩,
  ⟨3725196,3994114⟩,
  ⟨3725134,3994057⟩,
  ⟨3725072,3993999⟩,
  ⟨3725011,3993941⟩,
  ⟨3724949,3993883⟩,
  ⟨3724887,3993826⟩,
  ⟨3724825,3993768⟩,
  ⟨3724764,3993710⟩,
  ⟨3724702,3993653⟩,
  ⟨3724640,3993595⟩,
  ⟨3724579,3993537⟩,
  ⟨3724517,3993479⟩,
  ⟨3724455,3993422⟩,
  ⟨3724393,3993364⟩,
  ⟨3724332,3993306⟩,
  ⟨3724270,3993249⟩,
  ⟨3724208,3993191⟩
]

theorem screenA353500Block08192_08224 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary08224 screenA353500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8192 screenA353500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08224_08256 : List CellEndpoint := [
  ⟨3724147,3993133⟩,
  ⟨3724085,3993076⟩,
  ⟨3724023,3993018⟩,
  ⟨3723962,3992961⟩,
  ⟨3723900,3992903⟩,
  ⟨3723839,3992845⟩,
  ⟨3723777,3992788⟩,
  ⟨3723715,3992730⟩,
  ⟨3723654,3992673⟩,
  ⟨3723592,3992615⟩,
  ⟨3723530,3992557⟩,
  ⟨3723469,3992500⟩,
  ⟨3723407,3992442⟩,
  ⟨3723346,3992385⟩,
  ⟨3723284,3992327⟩,
  ⟨3723223,3992270⟩,
  ⟨3723161,3992212⟩,
  ⟨3723099,3992154⟩,
  ⟨3723038,3992097⟩,
  ⟨3722976,3992039⟩,
  ⟨3722915,3991982⟩,
  ⟨3722853,3991924⟩,
  ⟨3722792,3991867⟩,
  ⟨3722730,3991809⟩,
  ⟨3722669,3991752⟩,
  ⟨3722607,3991694⟩,
  ⟨3722546,3991637⟩,
  ⟨3722484,3991579⟩,
  ⟨3722423,3991522⟩,
  ⟨3722361,3991465⟩,
  ⟨3722300,3991407⟩,
  ⟨3722238,3991350⟩
]

theorem screenA353500Block08224_08256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08224 screenA353500Boundary08256 screenA353500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8224 screenA353500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08256_08288 : List CellEndpoint := [
  ⟨3722177,3991292⟩,
  ⟨3722115,3991235⟩,
  ⟨3722054,3991177⟩,
  ⟨3721992,3991120⟩,
  ⟨3721931,3991062⟩,
  ⟨3721870,3991005⟩,
  ⟨3721808,3990948⟩,
  ⟨3721747,3990890⟩,
  ⟨3721685,3990833⟩,
  ⟨3721624,3990775⟩,
  ⟨3721562,3990718⟩,
  ⟨3721501,3990661⟩,
  ⟨3721440,3990603⟩,
  ⟨3721378,3990546⟩,
  ⟨3721317,3990489⟩,
  ⟨3721256,3990431⟩,
  ⟨3721194,3990374⟩,
  ⟨3721133,3990317⟩,
  ⟨3721071,3990259⟩,
  ⟨3721010,3990202⟩,
  ⟨3720949,3990145⟩,
  ⟨3720887,3990087⟩,
  ⟨3720826,3990030⟩,
  ⟨3720765,3989973⟩,
  ⟨3720703,3989915⟩,
  ⟨3720642,3989858⟩,
  ⟨3720581,3989801⟩,
  ⟨3720520,3989744⟩,
  ⟨3720458,3989686⟩,
  ⟨3720397,3989629⟩,
  ⟨3720336,3989572⟩,
  ⟨3720274,3989514⟩
]

theorem screenA353500Block08256_08288 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08256 screenA353500Boundary08288 screenA353500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8256 screenA353500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08288_08320 : List CellEndpoint := [
  ⟨3720213,3989457⟩,
  ⟨3720152,3989400⟩,
  ⟨3720091,3989343⟩,
  ⟨3720029,3989286⟩,
  ⟨3719968,3989228⟩,
  ⟨3719907,3989171⟩,
  ⟨3719846,3989114⟩,
  ⟨3719785,3989057⟩,
  ⟨3719723,3988999⟩,
  ⟨3719662,3988942⟩,
  ⟨3719601,3988885⟩,
  ⟨3719540,3988828⟩,
  ⟨3719479,3988771⟩,
  ⟨3719417,3988714⟩,
  ⟨3719356,3988656⟩,
  ⟨3719295,3988599⟩,
  ⟨3719234,3988542⟩,
  ⟨3719173,3988485⟩,
  ⟨3719112,3988428⟩,
  ⟨3719050,3988371⟩,
  ⟨3718989,3988314⟩,
  ⟨3718928,3988256⟩,
  ⟨3718867,3988199⟩,
  ⟨3718806,3988142⟩,
  ⟨3718745,3988085⟩,
  ⟨3718684,3988028⟩,
  ⟨3718623,3987971⟩,
  ⟨3718562,3987914⟩,
  ⟨3718500,3987857⟩,
  ⟨3718439,3987800⟩,
  ⟨3718378,3987743⟩,
  ⟨3718317,3987686⟩
]

theorem screenA353500Block08288_08320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08288 screenA353500Boundary08320 screenA353500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8288 screenA353500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08320_08352 : List CellEndpoint := [
  ⟨3718256,3987629⟩,
  ⟨3718195,3987572⟩,
  ⟨3718134,3987515⟩,
  ⟨3718073,3987457⟩,
  ⟨3718012,3987400⟩,
  ⟨3717951,3987343⟩,
  ⟨3717890,3987286⟩,
  ⟨3717829,3987229⟩,
  ⟨3717768,3987172⟩,
  ⟨3717707,3987115⟩,
  ⟨3717646,3987058⟩,
  ⟨3717585,3987001⟩,
  ⟨3717524,3986944⟩,
  ⟨3717463,3986887⟩,
  ⟨3717402,3986831⟩,
  ⟨3717341,3986774⟩,
  ⟨3717280,3986717⟩,
  ⟨3717219,3986660⟩,
  ⟨3717158,3986603⟩,
  ⟨3717097,3986546⟩,
  ⟨3717036,3986489⟩,
  ⟨3716975,3986432⟩,
  ⟨3716914,3986375⟩,
  ⟨3716853,3986318⟩,
  ⟨3716793,3986261⟩,
  ⟨3716732,3986204⟩,
  ⟨3716671,3986147⟩,
  ⟨3716610,3986091⟩,
  ⟨3716549,3986034⟩,
  ⟨3716488,3985977⟩,
  ⟨3716427,3985920⟩,
  ⟨3716366,3985863⟩
]

theorem screenA353500Block08320_08352 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08320 screenA353500Boundary08352 screenA353500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8320 screenA353500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08352_08384 : List CellEndpoint := [
  ⟨3716305,3985806⟩,
  ⟨3716245,3985749⟩,
  ⟨3716184,3985693⟩,
  ⟨3716123,3985636⟩,
  ⟨3716062,3985579⟩,
  ⟨3716001,3985522⟩,
  ⟨3715940,3985465⟩,
  ⟨3715880,3985408⟩,
  ⟨3715819,3985352⟩,
  ⟨3715758,3985295⟩,
  ⟨3715697,3985238⟩,
  ⟨3715636,3985181⟩,
  ⟨3715576,3985124⟩,
  ⟨3715515,3985068⟩,
  ⟨3715454,3985011⟩,
  ⟨3715393,3984954⟩,
  ⟨3715333,3984897⟩,
  ⟨3715272,3984841⟩,
  ⟨3715211,3984784⟩,
  ⟨3715150,3984727⟩,
  ⟨3715090,3984670⟩,
  ⟨3715029,3984614⟩,
  ⟨3714968,3984557⟩,
  ⟨3714907,3984500⟩,
  ⟨3714847,3984444⟩,
  ⟨3714786,3984387⟩,
  ⟨3714725,3984330⟩,
  ⟨3714665,3984273⟩,
  ⟨3714604,3984217⟩,
  ⟨3714543,3984160⟩,
  ⟨3714482,3984103⟩,
  ⟨3714422,3984047⟩
]

theorem screenA353500Block08352_08384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08352 screenA353500Boundary08384 screenA353500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8352 screenA353500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08384_08416 : List CellEndpoint := [
  ⟨3714361,3983990⟩,
  ⟨3714300,3983933⟩,
  ⟨3714240,3983877⟩,
  ⟨3714179,3983820⟩,
  ⟨3714119,3983763⟩,
  ⟨3714058,3983707⟩,
  ⟨3713997,3983650⟩,
  ⟨3713937,3983594⟩,
  ⟨3713876,3983537⟩,
  ⟨3713815,3983480⟩,
  ⟨3713755,3983424⟩,
  ⟨3713694,3983367⟩,
  ⟨3713634,3983311⟩,
  ⟨3713573,3983254⟩,
  ⟨3713512,3983197⟩,
  ⟨3713452,3983141⟩,
  ⟨3713391,3983084⟩,
  ⟨3713331,3983028⟩,
  ⟨3713270,3982971⟩,
  ⟨3713210,3982915⟩,
  ⟨3713149,3982858⟩,
  ⟨3713088,3982802⟩,
  ⟨3713028,3982745⟩,
  ⟨3712967,3982689⟩,
  ⟨3712907,3982632⟩,
  ⟨3712846,3982575⟩,
  ⟨3712786,3982519⟩,
  ⟨3712725,3982462⟩,
  ⟨3712665,3982406⟩,
  ⟨3712604,3982350⟩,
  ⟨3712544,3982293⟩,
  ⟨3712483,3982237⟩
]

theorem screenA353500Block08384_08416 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08384 screenA353500Boundary08416 screenA353500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8384 screenA353500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08416_08448 : List CellEndpoint := [
  ⟨3712423,3982180⟩,
  ⟨3712362,3982124⟩,
  ⟨3712302,3982067⟩,
  ⟨3712242,3982011⟩,
  ⟨3712181,3981954⟩,
  ⟨3712121,3981898⟩,
  ⟨3712060,3981841⟩,
  ⟨3712000,3981785⟩,
  ⟨3711939,3981729⟩,
  ⟨3711879,3981672⟩,
  ⟨3711819,3981616⟩,
  ⟨3711758,3981559⟩,
  ⟨3711698,3981503⟩,
  ⟨3711637,3981447⟩,
  ⟨3711577,3981390⟩,
  ⟨3711517,3981334⟩,
  ⟨3711456,3981277⟩,
  ⟨3711396,3981221⟩,
  ⟨3711336,3981165⟩,
  ⟨3711275,3981108⟩,
  ⟨3711215,3981052⟩,
  ⟨3711155,3980996⟩,
  ⟨3711094,3980939⟩,
  ⟨3711034,3980883⟩,
  ⟨3710974,3980827⟩,
  ⟨3710913,3980770⟩,
  ⟨3710853,3980714⟩,
  ⟨3710793,3980658⟩,
  ⟨3710732,3980601⟩,
  ⟨3710672,3980545⟩,
  ⟨3710612,3980489⟩,
  ⟨3710551,3980433⟩
]

theorem screenA353500Block08416_08448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08416 screenA353500Boundary08448 screenA353500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8416 screenA353500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08448_08480 : List CellEndpoint := [
  ⟨3710491,3980376⟩,
  ⟨3710431,3980320⟩,
  ⟨3710371,3980264⟩,
  ⟨3710310,3980207⟩,
  ⟨3710250,3980151⟩,
  ⟨3710190,3980095⟩,
  ⟨3710130,3980039⟩,
  ⟨3710069,3979982⟩,
  ⟨3710009,3979926⟩,
  ⟨3709949,3979870⟩,
  ⟨3709889,3979814⟩,
  ⟨3709829,3979758⟩,
  ⟨3709768,3979701⟩,
  ⟨3709708,3979645⟩,
  ⟨3709648,3979589⟩,
  ⟨3709588,3979533⟩,
  ⟨3709528,3979477⟩,
  ⟨3709467,3979420⟩,
  ⟨3709407,3979364⟩,
  ⟨3709347,3979308⟩,
  ⟨3709287,3979252⟩,
  ⟨3709227,3979196⟩,
  ⟨3709167,3979140⟩,
  ⟨3709107,3979083⟩,
  ⟨3709046,3979027⟩,
  ⟨3708986,3978971⟩,
  ⟨3708926,3978915⟩,
  ⟨3708866,3978859⟩,
  ⟨3708806,3978803⟩,
  ⟨3708746,3978747⟩,
  ⟨3708686,3978691⟩,
  ⟨3708626,3978635⟩
]

theorem screenA353500Block08448_08480 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08448 screenA353500Boundary08480 screenA353500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8448 screenA353500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08480_08512 : List CellEndpoint := [
  ⟨3708566,3978578⟩,
  ⟨3708505,3978522⟩,
  ⟨3708445,3978466⟩,
  ⟨3708385,3978410⟩,
  ⟨3708325,3978354⟩,
  ⟨3708265,3978298⟩,
  ⟨3708205,3978242⟩,
  ⟨3708145,3978186⟩,
  ⟨3708085,3978130⟩,
  ⟨3708025,3978074⟩,
  ⟨3707965,3978018⟩,
  ⟨3707905,3977962⟩,
  ⟨3707845,3977906⟩,
  ⟨3707785,3977850⟩,
  ⟨3707725,3977794⟩,
  ⟨3707665,3977738⟩,
  ⟨3707605,3977682⟩,
  ⟨3707545,3977626⟩,
  ⟨3707485,3977570⟩,
  ⟨3707425,3977514⟩,
  ⟨3707365,3977458⟩,
  ⟨3707305,3977402⟩,
  ⟨3707245,3977346⟩,
  ⟨3707185,3977290⟩,
  ⟨3707125,3977234⟩,
  ⟨3707065,3977178⟩,
  ⟨3707005,3977122⟩,
  ⟨3706945,3977066⟩,
  ⟨3706886,3977010⟩,
  ⟨3706826,3976954⟩,
  ⟨3706766,3976899⟩,
  ⟨3706706,3976843⟩
]

theorem screenA353500Block08480_08512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08480 screenA353500Boundary08512 screenA353500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8480 screenA353500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08512_08544 : List CellEndpoint := [
  ⟨3706646,3976787⟩,
  ⟨3706586,3976731⟩,
  ⟨3706526,3976675⟩,
  ⟨3706466,3976619⟩,
  ⟨3706406,3976563⟩,
  ⟨3706347,3976507⟩,
  ⟨3706287,3976451⟩,
  ⟨3706227,3976396⟩,
  ⟨3706167,3976340⟩,
  ⟨3706107,3976284⟩,
  ⟨3706047,3976228⟩,
  ⟨3705988,3976172⟩,
  ⟨3705928,3976116⟩,
  ⟨3705868,3976061⟩,
  ⟨3705808,3976005⟩,
  ⟨3705748,3975949⟩,
  ⟨3705688,3975893⟩,
  ⟨3705629,3975837⟩,
  ⟨3705569,3975782⟩,
  ⟨3705509,3975726⟩,
  ⟨3705449,3975670⟩,
  ⟨3705390,3975614⟩,
  ⟨3705330,3975558⟩,
  ⟨3705270,3975503⟩,
  ⟨3705210,3975447⟩,
  ⟨3705151,3975391⟩,
  ⟨3705091,3975335⟩,
  ⟨3705031,3975280⟩,
  ⟨3704971,3975224⟩,
  ⟨3704912,3975168⟩,
  ⟨3704852,3975112⟩,
  ⟨3704792,3975057⟩
]

theorem screenA353500Block08512_08544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08512 screenA353500Boundary08544 screenA353500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8512 screenA353500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08544_08576 : List CellEndpoint := [
  ⟨3704732,3975001⟩,
  ⟨3704673,3974945⟩,
  ⟨3704613,3974890⟩,
  ⟨3704553,3974834⟩,
  ⟨3704494,3974778⟩,
  ⟨3704434,3974723⟩,
  ⟨3704374,3974667⟩,
  ⟨3704315,3974611⟩,
  ⟨3704255,3974556⟩,
  ⟨3704195,3974500⟩,
  ⟨3704136,3974444⟩,
  ⟨3704076,3974389⟩,
  ⟨3704017,3974333⟩,
  ⟨3703957,3974277⟩,
  ⟨3703897,3974222⟩,
  ⟨3703838,3974166⟩,
  ⟨3703778,3974110⟩,
  ⟨3703718,3974055⟩,
  ⟨3703659,3973999⟩,
  ⟨3703599,3973944⟩,
  ⟨3703540,3973888⟩,
  ⟨3703480,3973832⟩,
  ⟨3703421,3973777⟩,
  ⟨3703361,3973721⟩,
  ⟨3703301,3973666⟩,
  ⟨3703242,3973610⟩,
  ⟨3703182,3973555⟩,
  ⟨3703123,3973499⟩,
  ⟨3703063,3973443⟩,
  ⟨3703004,3973388⟩,
  ⟨3702944,3973332⟩,
  ⟨3702885,3973277⟩
]

theorem screenA353500Block08544_08576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08544 screenA353500Boundary08576 screenA353500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8544 screenA353500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08576_08608 : List CellEndpoint := [
  ⟨3702825,3973221⟩,
  ⟨3702766,3973166⟩,
  ⟨3702706,3973110⟩,
  ⟨3702647,3973055⟩,
  ⟨3702587,3972999⟩,
  ⟨3702528,3972944⟩,
  ⟨3702468,3972888⟩,
  ⟨3702409,3972833⟩,
  ⟨3702349,3972777⟩,
  ⟨3702290,3972722⟩,
  ⟨3702230,3972666⟩,
  ⟨3702171,3972611⟩,
  ⟨3702112,3972555⟩,
  ⟨3702052,3972500⟩,
  ⟨3701993,3972445⟩,
  ⟨3701933,3972389⟩,
  ⟨3701874,3972334⟩,
  ⟨3701814,3972278⟩,
  ⟨3701755,3972223⟩,
  ⟨3701696,3972167⟩,
  ⟨3701636,3972112⟩,
  ⟨3701577,3972057⟩,
  ⟨3701517,3972001⟩,
  ⟨3701458,3971946⟩,
  ⟨3701399,3971890⟩,
  ⟨3701339,3971835⟩,
  ⟨3701280,3971780⟩,
  ⟨3701221,3971724⟩,
  ⟨3701161,3971669⟩,
  ⟨3701102,3971613⟩,
  ⟨3701043,3971558⟩,
  ⟨3700983,3971503⟩
]

theorem screenA353500Block08576_08608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08576 screenA353500Boundary08608 screenA353500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8576 screenA353500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08608_08640 : List CellEndpoint := [
  ⟨3700924,3971447⟩,
  ⟨3700865,3971392⟩,
  ⟨3700805,3971337⟩,
  ⟨3700746,3971281⟩,
  ⟨3700687,3971226⟩,
  ⟨3700627,3971171⟩,
  ⟨3700568,3971116⟩,
  ⟨3700509,3971060⟩,
  ⟨3700449,3971005⟩,
  ⟨3700390,3970950⟩,
  ⟨3700331,3970894⟩,
  ⟨3700272,3970839⟩,
  ⟨3700212,3970784⟩,
  ⟨3700153,3970729⟩,
  ⟨3700094,3970673⟩,
  ⟨3700035,3970618⟩,
  ⟨3699975,3970563⟩,
  ⟨3699916,3970507⟩,
  ⟨3699857,3970452⟩,
  ⟨3699798,3970397⟩,
  ⟨3699738,3970342⟩,
  ⟨3699679,3970287⟩,
  ⟨3699620,3970231⟩,
  ⟨3699561,3970176⟩,
  ⟨3699502,3970121⟩,
  ⟨3699442,3970066⟩,
  ⟨3699383,3970011⟩,
  ⟨3699324,3969955⟩,
  ⟨3699265,3969900⟩,
  ⟨3699206,3969845⟩,
  ⟨3699147,3969790⟩,
  ⟨3699087,3969735⟩
]

theorem screenA353500Block08608_08640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08608 screenA353500Boundary08640 screenA353500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8608 screenA353500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08640_08672 : List CellEndpoint := [
  ⟨3699028,3969679⟩,
  ⟨3698969,3969624⟩,
  ⟨3698910,3969569⟩,
  ⟨3698851,3969514⟩,
  ⟨3698792,3969459⟩,
  ⟨3698733,3969404⟩,
  ⟨3698674,3969349⟩,
  ⟨3698614,3969294⟩,
  ⟨3698555,3969238⟩,
  ⟨3698496,3969183⟩,
  ⟨3698437,3969128⟩,
  ⟨3698378,3969073⟩,
  ⟨3698319,3969018⟩,
  ⟨3698260,3968963⟩,
  ⟨3698201,3968908⟩,
  ⟨3698142,3968853⟩,
  ⟨3698083,3968798⟩,
  ⟨3698024,3968743⟩,
  ⟨3697965,3968688⟩,
  ⟨3697906,3968633⟩,
  ⟨3697847,3968577⟩,
  ⟨3697788,3968522⟩,
  ⟨3697729,3968467⟩,
  ⟨3697670,3968412⟩,
  ⟨3697611,3968357⟩,
  ⟨3697552,3968302⟩,
  ⟨3697493,3968247⟩,
  ⟨3697434,3968192⟩,
  ⟨3697375,3968137⟩,
  ⟨3697316,3968082⟩,
  ⟨3697257,3968027⟩,
  ⟨3697198,3967972⟩
]

theorem screenA353500Block08640_08672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08640 screenA353500Boundary08672 screenA353500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8640 screenA353500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08672_08704 : List CellEndpoint := [
  ⟨3697139,3967917⟩,
  ⟨3697080,3967862⟩,
  ⟨3697021,3967807⟩,
  ⟨3696962,3967752⟩,
  ⟨3696903,3967697⟩,
  ⟨3696844,3967643⟩,
  ⟨3696785,3967588⟩,
  ⟨3696726,3967533⟩,
  ⟨3696667,3967478⟩,
  ⟨3696608,3967423⟩,
  ⟨3696550,3967368⟩,
  ⟨3696491,3967313⟩,
  ⟨3696432,3967258⟩,
  ⟨3696373,3967203⟩,
  ⟨3696314,3967148⟩,
  ⟨3696255,3967093⟩,
  ⟨3696196,3967038⟩,
  ⟨3696137,3966984⟩,
  ⟨3696079,3966929⟩,
  ⟨3696020,3966874⟩,
  ⟨3695961,3966819⟩,
  ⟨3695902,3966764⟩,
  ⟨3695843,3966709⟩,
  ⟨3695784,3966654⟩,
  ⟨3695726,3966600⟩,
  ⟨3695667,3966545⟩,
  ⟨3695608,3966490⟩,
  ⟨3695549,3966435⟩,
  ⟨3695490,3966380⟩,
  ⟨3695432,3966325⟩,
  ⟨3695373,3966271⟩,
  ⟨3695314,3966216⟩
]

theorem screenA353500Block08672_08704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08672 screenA353500Boundary08704 screenA353500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 8672 screenA353500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows08192_08256 : List CellEndpoint := screenA353500Rows08192_08224++screenA353500Rows08224_08256
theorem screenA353500Block08192_08256 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary08256 screenA353500Rows08192_08256 :=
  screenA353500Block08192_08224.append screenA353500Block08224_08256

def screenA353500Rows08256_08320 : List CellEndpoint := screenA353500Rows08256_08288++screenA353500Rows08288_08320
theorem screenA353500Block08256_08320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08256 screenA353500Boundary08320 screenA353500Rows08256_08320 :=
  screenA353500Block08256_08288.append screenA353500Block08288_08320

def screenA353500Rows08192_08320 : List CellEndpoint := screenA353500Rows08192_08256++screenA353500Rows08256_08320
theorem screenA353500Block08192_08320 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary08320 screenA353500Rows08192_08320 :=
  screenA353500Block08192_08256.append screenA353500Block08256_08320

def screenA353500Rows08320_08384 : List CellEndpoint := screenA353500Rows08320_08352++screenA353500Rows08352_08384
theorem screenA353500Block08320_08384 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08320 screenA353500Boundary08384 screenA353500Rows08320_08384 :=
  screenA353500Block08320_08352.append screenA353500Block08352_08384

def screenA353500Rows08384_08448 : List CellEndpoint := screenA353500Rows08384_08416++screenA353500Rows08416_08448
theorem screenA353500Block08384_08448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08384 screenA353500Boundary08448 screenA353500Rows08384_08448 :=
  screenA353500Block08384_08416.append screenA353500Block08416_08448

def screenA353500Rows08320_08448 : List CellEndpoint := screenA353500Rows08320_08384++screenA353500Rows08384_08448
theorem screenA353500Block08320_08448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08320 screenA353500Boundary08448 screenA353500Rows08320_08448 :=
  screenA353500Block08320_08384.append screenA353500Block08384_08448

def screenA353500Rows08192_08448 : List CellEndpoint := screenA353500Rows08192_08320++screenA353500Rows08320_08448
theorem screenA353500Block08192_08448 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary08448 screenA353500Rows08192_08448 :=
  screenA353500Block08192_08320.append screenA353500Block08320_08448

def screenA353500Rows08448_08512 : List CellEndpoint := screenA353500Rows08448_08480++screenA353500Rows08480_08512
theorem screenA353500Block08448_08512 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08448 screenA353500Boundary08512 screenA353500Rows08448_08512 :=
  screenA353500Block08448_08480.append screenA353500Block08480_08512

def screenA353500Rows08512_08576 : List CellEndpoint := screenA353500Rows08512_08544++screenA353500Rows08544_08576
theorem screenA353500Block08512_08576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08512 screenA353500Boundary08576 screenA353500Rows08512_08576 :=
  screenA353500Block08512_08544.append screenA353500Block08544_08576

def screenA353500Rows08448_08576 : List CellEndpoint := screenA353500Rows08448_08512++screenA353500Rows08512_08576
theorem screenA353500Block08448_08576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08448 screenA353500Boundary08576 screenA353500Rows08448_08576 :=
  screenA353500Block08448_08512.append screenA353500Block08512_08576

def screenA353500Rows08576_08640 : List CellEndpoint := screenA353500Rows08576_08608++screenA353500Rows08608_08640
theorem screenA353500Block08576_08640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08576 screenA353500Boundary08640 screenA353500Rows08576_08640 :=
  screenA353500Block08576_08608.append screenA353500Block08608_08640

def screenA353500Rows08640_08704 : List CellEndpoint := screenA353500Rows08640_08672++screenA353500Rows08672_08704
theorem screenA353500Block08640_08704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08640 screenA353500Boundary08704 screenA353500Rows08640_08704 :=
  screenA353500Block08640_08672.append screenA353500Block08672_08704

def screenA353500Rows08576_08704 : List CellEndpoint := screenA353500Rows08576_08640++screenA353500Rows08640_08704
theorem screenA353500Block08576_08704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08576 screenA353500Boundary08704 screenA353500Rows08576_08704 :=
  screenA353500Block08576_08640.append screenA353500Block08640_08704

def screenA353500Rows08448_08704 : List CellEndpoint := screenA353500Rows08448_08576++screenA353500Rows08576_08704
theorem screenA353500Block08448_08704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08448 screenA353500Boundary08704 screenA353500Rows08448_08704 :=
  screenA353500Block08448_08576.append screenA353500Block08576_08704

def screenA353500Rows08192_08704 : List CellEndpoint := screenA353500Rows08192_08448++screenA353500Rows08448_08704
theorem screenA353500Block08192_08704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary08192 screenA353500Boundary08704 screenA353500Rows08192_08704 :=
  screenA353500Block08192_08448.append screenA353500Block08448_08704

end V8.RealModel.ScreenGrid
