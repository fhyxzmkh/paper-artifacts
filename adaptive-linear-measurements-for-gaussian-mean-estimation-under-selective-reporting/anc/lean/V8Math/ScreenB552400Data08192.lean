import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows08192_08224 : List CellEndpoint := [
  ⟨3845149,4107022⟩,
  ⟨3845088,4106966⟩,
  ⟨3845028,4106909⟩,
  ⟨3844968,4106853⟩,
  ⟨3844908,4106797⟩,
  ⟨3844848,4106740⟩,
  ⟨3844787,4106684⟩,
  ⟨3844727,4106628⟩,
  ⟨3844667,4106571⟩,
  ⟨3844607,4106515⟩,
  ⟨3844547,4106458⟩,
  ⟨3844487,4106402⟩,
  ⟨3844426,4106346⟩,
  ⟨3844366,4106289⟩,
  ⟨3844306,4106233⟩,
  ⟨3844246,4106177⟩,
  ⟨3844186,4106120⟩,
  ⟨3844126,4106064⟩,
  ⟨3844066,4106008⟩,
  ⟨3844006,4105952⟩,
  ⟨3843945,4105895⟩,
  ⟨3843885,4105839⟩,
  ⟨3843825,4105783⟩,
  ⟨3843765,4105726⟩,
  ⟨3843705,4105670⟩,
  ⟨3843645,4105614⟩,
  ⟨3843585,4105558⟩,
  ⟨3843525,4105501⟩,
  ⟨3843465,4105445⟩,
  ⟨3843405,4105389⟩,
  ⟨3843345,4105333⟩,
  ⟨3843285,4105276⟩
]

theorem screenB552400Block08192_08224 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary08224 screenB552400Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8192 screenB552400Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08224_08256 : List CellEndpoint := [
  ⟨3843225,4105220⟩,
  ⟨3843165,4105164⟩,
  ⟨3843105,4105108⟩,
  ⟨3843045,4105052⟩,
  ⟨3842985,4104995⟩,
  ⟨3842925,4104939⟩,
  ⟨3842865,4104883⟩,
  ⟨3842805,4104827⟩,
  ⟨3842745,4104771⟩,
  ⟨3842685,4104715⟩,
  ⟨3842625,4104658⟩,
  ⟨3842565,4104602⟩,
  ⟨3842505,4104546⟩,
  ⟨3842445,4104490⟩,
  ⟨3842385,4104434⟩,
  ⟨3842325,4104378⟩,
  ⟨3842265,4104322⟩,
  ⟨3842205,4104265⟩,
  ⟨3842145,4104209⟩,
  ⟨3842086,4104153⟩,
  ⟨3842026,4104097⟩,
  ⟨3841966,4104041⟩,
  ⟨3841906,4103985⟩,
  ⟨3841846,4103929⟩,
  ⟨3841786,4103873⟩,
  ⟨3841726,4103817⟩,
  ⟨3841666,4103761⟩,
  ⟨3841607,4103705⟩,
  ⟨3841547,4103649⟩,
  ⟨3841487,4103593⟩,
  ⟨3841427,4103537⟩,
  ⟨3841367,4103480⟩
]

theorem screenB552400Block08224_08256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08224 screenB552400Boundary08256 screenB552400Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8224 screenB552400Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08256_08288 : List CellEndpoint := [
  ⟨3841307,4103424⟩,
  ⟨3841248,4103368⟩,
  ⟨3841188,4103312⟩,
  ⟨3841128,4103256⟩,
  ⟨3841068,4103200⟩,
  ⟨3841008,4103144⟩,
  ⟨3840949,4103088⟩,
  ⟨3840889,4103032⟩,
  ⟨3840829,4102976⟩,
  ⟨3840769,4102921⟩,
  ⟨3840710,4102865⟩,
  ⟨3840650,4102809⟩,
  ⟨3840590,4102753⟩,
  ⟨3840530,4102697⟩,
  ⟨3840471,4102641⟩,
  ⟨3840411,4102585⟩,
  ⟨3840351,4102529⟩,
  ⟨3840291,4102473⟩,
  ⟨3840232,4102417⟩,
  ⟨3840172,4102361⟩,
  ⟨3840112,4102305⟩,
  ⟨3840053,4102249⟩,
  ⟨3839993,4102193⟩,
  ⟨3839933,4102138⟩,
  ⟨3839874,4102082⟩,
  ⟨3839814,4102026⟩,
  ⟨3839754,4101970⟩,
  ⟨3839695,4101914⟩,
  ⟨3839635,4101858⟩,
  ⟨3839575,4101802⟩,
  ⟨3839516,4101747⟩,
  ⟨3839456,4101691⟩
]

theorem screenB552400Block08256_08288 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08256 screenB552400Boundary08288 screenB552400Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8256 screenB552400Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08288_08320 : List CellEndpoint := [
  ⟨3839397,4101635⟩,
  ⟨3839337,4101579⟩,
  ⟨3839277,4101523⟩,
  ⟨3839218,4101467⟩,
  ⟨3839158,4101412⟩,
  ⟨3839099,4101356⟩,
  ⟨3839039,4101300⟩,
  ⟨3838979,4101244⟩,
  ⟨3838920,4101189⟩,
  ⟨3838860,4101133⟩,
  ⟨3838801,4101077⟩,
  ⟨3838741,4101021⟩,
  ⟨3838682,4100965⟩,
  ⟨3838622,4100910⟩,
  ⟨3838563,4100854⟩,
  ⟨3838503,4100798⟩,
  ⟨3838444,4100742⟩,
  ⟨3838384,4100687⟩,
  ⟨3838325,4100631⟩,
  ⟨3838265,4100575⟩,
  ⟨3838206,4100520⟩,
  ⟨3838146,4100464⟩,
  ⟨3838087,4100408⟩,
  ⟨3838027,4100353⟩,
  ⟨3837968,4100297⟩,
  ⟨3837908,4100241⟩,
  ⟨3837849,4100185⟩,
  ⟨3837789,4100130⟩,
  ⟨3837730,4100074⟩,
  ⟨3837670,4100018⟩,
  ⟨3837611,4099963⟩,
  ⟨3837551,4099907⟩
]

theorem screenB552400Block08288_08320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08288 screenB552400Boundary08320 screenB552400Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8288 screenB552400Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08320_08352 : List CellEndpoint := [
  ⟨3837492,4099852⟩,
  ⟨3837432,4099796⟩,
  ⟨3837373,4099740⟩,
  ⟨3837314,4099685⟩,
  ⟨3837254,4099629⟩,
  ⟨3837195,4099573⟩,
  ⟨3837135,4099518⟩,
  ⟨3837076,4099462⟩,
  ⟨3837017,4099407⟩,
  ⟨3836957,4099351⟩,
  ⟨3836898,4099296⟩,
  ⟨3836838,4099240⟩,
  ⟨3836779,4099184⟩,
  ⟨3836720,4099129⟩,
  ⟨3836660,4099073⟩,
  ⟨3836601,4099018⟩,
  ⟨3836542,4098962⟩,
  ⟨3836482,4098907⟩,
  ⟨3836423,4098851⟩,
  ⟨3836364,4098796⟩,
  ⟨3836304,4098740⟩,
  ⟨3836245,4098685⟩,
  ⟨3836186,4098629⟩,
  ⟨3836127,4098574⟩,
  ⟨3836067,4098518⟩,
  ⟨3836008,4098463⟩,
  ⟨3835949,4098407⟩,
  ⟨3835889,4098352⟩,
  ⟨3835830,4098296⟩,
  ⟨3835771,4098241⟩,
  ⟨3835712,4098185⟩,
  ⟨3835652,4098130⟩
]

theorem screenB552400Block08320_08352 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08320 screenB552400Boundary08352 screenB552400Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8320 screenB552400Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08352_08384 : List CellEndpoint := [
  ⟨3835593,4098074⟩,
  ⟨3835534,4098019⟩,
  ⟨3835475,4097964⟩,
  ⟨3835415,4097908⟩,
  ⟨3835356,4097853⟩,
  ⟨3835297,4097797⟩,
  ⟨3835238,4097742⟩,
  ⟨3835179,4097686⟩,
  ⟨3835119,4097631⟩,
  ⟨3835060,4097576⟩,
  ⟨3835001,4097520⟩,
  ⟨3834942,4097465⟩,
  ⟨3834883,4097410⟩,
  ⟨3834824,4097354⟩,
  ⟨3834764,4097299⟩,
  ⟨3834705,4097243⟩,
  ⟨3834646,4097188⟩,
  ⟨3834587,4097133⟩,
  ⟨3834528,4097077⟩,
  ⟨3834469,4097022⟩,
  ⟨3834410,4096967⟩,
  ⟨3834351,4096911⟩,
  ⟨3834291,4096856⟩,
  ⟨3834232,4096801⟩,
  ⟨3834173,4096745⟩,
  ⟨3834114,4096690⟩,
  ⟨3834055,4096635⟩,
  ⟨3833996,4096580⟩,
  ⟨3833937,4096524⟩,
  ⟨3833878,4096469⟩,
  ⟨3833819,4096414⟩,
  ⟨3833760,4096359⟩
]

theorem screenB552400Block08352_08384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08352 screenB552400Boundary08384 screenB552400Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8352 screenB552400Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08384_08416 : List CellEndpoint := [
  ⟨3833701,4096303⟩,
  ⟨3833642,4096248⟩,
  ⟨3833583,4096193⟩,
  ⟨3833524,4096138⟩,
  ⟨3833465,4096082⟩,
  ⟨3833406,4096027⟩,
  ⟨3833347,4095972⟩,
  ⟨3833288,4095917⟩,
  ⟨3833229,4095861⟩,
  ⟨3833170,4095806⟩,
  ⟨3833111,4095751⟩,
  ⟨3833052,4095696⟩,
  ⟨3832993,4095641⟩,
  ⟨3832934,4095586⟩,
  ⟨3832875,4095530⟩,
  ⟨3832816,4095475⟩,
  ⟨3832757,4095420⟩,
  ⟨3832698,4095365⟩,
  ⟨3832639,4095310⟩,
  ⟨3832580,4095255⟩,
  ⟨3832521,4095199⟩,
  ⟨3832462,4095144⟩,
  ⟨3832403,4095089⟩,
  ⟨3832345,4095034⟩,
  ⟨3832286,4094979⟩,
  ⟨3832227,4094924⟩,
  ⟨3832168,4094869⟩,
  ⟨3832109,4094814⟩,
  ⟨3832050,4094759⟩,
  ⟨3831991,4094703⟩,
  ⟨3831932,4094648⟩,
  ⟨3831874,4094593⟩
]

theorem screenB552400Block08384_08416 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08384 screenB552400Boundary08416 screenB552400Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8384 screenB552400Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08416_08448 : List CellEndpoint := [
  ⟨3831815,4094538⟩,
  ⟨3831756,4094483⟩,
  ⟨3831697,4094428⟩,
  ⟨3831638,4094373⟩,
  ⟨3831579,4094318⟩,
  ⟨3831521,4094263⟩,
  ⟨3831462,4094208⟩,
  ⟨3831403,4094153⟩,
  ⟨3831344,4094098⟩,
  ⟨3831285,4094043⟩,
  ⟨3831227,4093988⟩,
  ⟨3831168,4093933⟩,
  ⟨3831109,4093878⟩,
  ⟨3831050,4093823⟩,
  ⟨3830991,4093768⟩,
  ⟨3830933,4093713⟩,
  ⟨3830874,4093658⟩,
  ⟨3830815,4093603⟩,
  ⟨3830756,4093548⟩,
  ⟨3830698,4093493⟩,
  ⟨3830639,4093438⟩,
  ⟨3830580,4093383⟩,
  ⟨3830521,4093328⟩,
  ⟨3830463,4093273⟩,
  ⟨3830404,4093218⟩,
  ⟨3830345,4093163⟩,
  ⟨3830287,4093109⟩,
  ⟨3830228,4093054⟩,
  ⟨3830169,4092999⟩,
  ⟨3830111,4092944⟩,
  ⟨3830052,4092889⟩,
  ⟨3829993,4092834⟩
]

theorem screenB552400Block08416_08448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08416 screenB552400Boundary08448 screenB552400Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8416 screenB552400Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08448_08480 : List CellEndpoint := [
  ⟨3829934,4092779⟩,
  ⟨3829876,4092724⟩,
  ⟨3829817,4092669⟩,
  ⟨3829759,4092615⟩,
  ⟨3829700,4092560⟩,
  ⟨3829641,4092505⟩,
  ⟨3829583,4092450⟩,
  ⟨3829524,4092395⟩,
  ⟨3829465,4092340⟩,
  ⟨3829407,4092286⟩,
  ⟨3829348,4092231⟩,
  ⟨3829289,4092176⟩,
  ⟨3829231,4092121⟩,
  ⟨3829172,4092066⟩,
  ⟨3829114,4092012⟩,
  ⟨3829055,4091957⟩,
  ⟨3828997,4091902⟩,
  ⟨3828938,4091847⟩,
  ⟨3828879,4091792⟩,
  ⟨3828821,4091738⟩,
  ⟨3828762,4091683⟩,
  ⟨3828704,4091628⟩,
  ⟨3828645,4091573⟩,
  ⟨3828587,4091519⟩,
  ⟨3828528,4091464⟩,
  ⟨3828470,4091409⟩,
  ⟨3828411,4091354⟩,
  ⟨3828353,4091300⟩,
  ⟨3828294,4091245⟩,
  ⟨3828236,4091190⟩,
  ⟨3828177,4091136⟩,
  ⟨3828119,4091081⟩
]

theorem screenB552400Block08448_08480 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08448 screenB552400Boundary08480 screenB552400Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8448 screenB552400Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08480_08512 : List CellEndpoint := [
  ⟨3828060,4091026⟩,
  ⟨3828002,4090971⟩,
  ⟨3827943,4090917⟩,
  ⟨3827885,4090862⟩,
  ⟨3827826,4090807⟩,
  ⟨3827768,4090753⟩,
  ⟨3827709,4090698⟩,
  ⟨3827651,4090643⟩,
  ⟨3827593,4090589⟩,
  ⟨3827534,4090534⟩,
  ⟨3827476,4090480⟩,
  ⟨3827417,4090425⟩,
  ⟨3827359,4090370⟩,
  ⟨3827300,4090316⟩,
  ⟨3827242,4090261⟩,
  ⟨3827184,4090206⟩,
  ⟨3827125,4090152⟩,
  ⟨3827067,4090097⟩,
  ⟨3827009,4090043⟩,
  ⟨3826950,4089988⟩,
  ⟨3826892,4089934⟩,
  ⟨3826834,4089879⟩,
  ⟨3826775,4089824⟩,
  ⟨3826717,4089770⟩,
  ⟨3826658,4089715⟩,
  ⟨3826600,4089661⟩,
  ⟨3826542,4089606⟩,
  ⟨3826484,4089552⟩,
  ⟨3826425,4089497⟩,
  ⟨3826367,4089443⟩,
  ⟨3826309,4089388⟩,
  ⟨3826250,4089334⟩
]

theorem screenB552400Block08480_08512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08480 screenB552400Boundary08512 screenB552400Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8480 screenB552400Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08512_08544 : List CellEndpoint := [
  ⟨3826192,4089279⟩,
  ⟨3826134,4089225⟩,
  ⟨3826075,4089170⟩,
  ⟨3826017,4089116⟩,
  ⟨3825959,4089061⟩,
  ⟨3825901,4089007⟩,
  ⟨3825842,4088952⟩,
  ⟨3825784,4088898⟩,
  ⟨3825726,4088843⟩,
  ⟨3825668,4088789⟩,
  ⟨3825610,4088734⟩,
  ⟨3825551,4088680⟩,
  ⟨3825493,4088625⟩,
  ⟨3825435,4088571⟩,
  ⟨3825377,4088517⟩,
  ⟨3825318,4088462⟩,
  ⟨3825260,4088408⟩,
  ⟨3825202,4088353⟩,
  ⟨3825144,4088299⟩,
  ⟨3825086,4088244⟩,
  ⟨3825028,4088190⟩,
  ⟨3824969,4088136⟩,
  ⟨3824911,4088081⟩,
  ⟨3824853,4088027⟩,
  ⟨3824795,4087973⟩,
  ⟨3824737,4087918⟩,
  ⟨3824679,4087864⟩,
  ⟨3824620,4087809⟩,
  ⟨3824562,4087755⟩,
  ⟨3824504,4087701⟩,
  ⟨3824446,4087646⟩,
  ⟨3824388,4087592⟩
]

theorem screenB552400Block08512_08544 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08512 screenB552400Boundary08544 screenB552400Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8512 screenB552400Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08544_08576 : List CellEndpoint := [
  ⟨3824330,4087538⟩,
  ⟨3824272,4087483⟩,
  ⟨3824214,4087429⟩,
  ⟨3824156,4087375⟩,
  ⟨3824097,4087321⟩,
  ⟨3824039,4087266⟩,
  ⟨3823981,4087212⟩,
  ⟨3823923,4087158⟩,
  ⟨3823865,4087103⟩,
  ⟨3823807,4087049⟩,
  ⟨3823749,4086995⟩,
  ⟨3823691,4086941⟩,
  ⟨3823633,4086886⟩,
  ⟨3823575,4086832⟩,
  ⟨3823517,4086778⟩,
  ⟨3823459,4086724⟩,
  ⟨3823401,4086669⟩,
  ⟨3823343,4086615⟩,
  ⟨3823285,4086561⟩,
  ⟨3823227,4086507⟩,
  ⟨3823169,4086452⟩,
  ⟨3823111,4086398⟩,
  ⟨3823053,4086344⟩,
  ⟨3822995,4086290⟩,
  ⟨3822937,4086236⟩,
  ⟨3822879,4086182⟩,
  ⟨3822821,4086127⟩,
  ⟨3822763,4086073⟩,
  ⟨3822705,4086019⟩,
  ⟨3822647,4085965⟩,
  ⟨3822589,4085911⟩,
  ⟨3822531,4085857⟩
]

theorem screenB552400Block08544_08576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08544 screenB552400Boundary08576 screenB552400Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8544 screenB552400Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08576_08608 : List CellEndpoint := [
  ⟨3822473,4085802⟩,
  ⟨3822415,4085748⟩,
  ⟨3822358,4085694⟩,
  ⟨3822300,4085640⟩,
  ⟨3822242,4085586⟩,
  ⟨3822184,4085532⟩,
  ⟨3822126,4085478⟩,
  ⟨3822068,4085424⟩,
  ⟨3822010,4085369⟩,
  ⟨3821952,4085315⟩,
  ⟨3821894,4085261⟩,
  ⟨3821837,4085207⟩,
  ⟨3821779,4085153⟩,
  ⟨3821721,4085099⟩,
  ⟨3821663,4085045⟩,
  ⟨3821605,4084991⟩,
  ⟨3821547,4084937⟩,
  ⟨3821490,4084883⟩,
  ⟨3821432,4084829⟩,
  ⟨3821374,4084775⟩,
  ⟨3821316,4084721⟩,
  ⟨3821258,4084667⟩,
  ⟨3821200,4084613⟩,
  ⟨3821143,4084559⟩,
  ⟨3821085,4084505⟩,
  ⟨3821027,4084451⟩,
  ⟨3820969,4084397⟩,
  ⟨3820912,4084343⟩,
  ⟨3820854,4084289⟩,
  ⟨3820796,4084235⟩,
  ⟨3820738,4084181⟩,
  ⟨3820681,4084127⟩
]

theorem screenB552400Block08576_08608 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08576 screenB552400Boundary08608 screenB552400Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8576 screenB552400Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08608_08640 : List CellEndpoint := [
  ⟨3820623,4084073⟩,
  ⟨3820565,4084019⟩,
  ⟨3820507,4083965⟩,
  ⟨3820450,4083911⟩,
  ⟨3820392,4083857⟩,
  ⟨3820334,4083803⟩,
  ⟨3820276,4083749⟩,
  ⟨3820219,4083695⟩,
  ⟨3820161,4083641⟩,
  ⟨3820103,4083587⟩,
  ⟨3820046,4083533⟩,
  ⟨3819988,4083480⟩,
  ⟨3819930,4083426⟩,
  ⟨3819873,4083372⟩,
  ⟨3819815,4083318⟩,
  ⟨3819757,4083264⟩,
  ⟨3819700,4083210⟩,
  ⟨3819642,4083156⟩,
  ⟨3819584,4083102⟩,
  ⟨3819527,4083049⟩,
  ⟨3819469,4082995⟩,
  ⟨3819412,4082941⟩,
  ⟨3819354,4082887⟩,
  ⟨3819296,4082833⟩,
  ⟨3819239,4082779⟩,
  ⟨3819181,4082726⟩,
  ⟨3819124,4082672⟩,
  ⟨3819066,4082618⟩,
  ⟨3819008,4082564⟩,
  ⟨3818951,4082510⟩,
  ⟨3818893,4082456⟩,
  ⟨3818836,4082403⟩
]

theorem screenB552400Block08608_08640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08608 screenB552400Boundary08640 screenB552400Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8608 screenB552400Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08640_08672 : List CellEndpoint := [
  ⟨3818778,4082349⟩,
  ⟨3818721,4082295⟩,
  ⟨3818663,4082241⟩,
  ⟨3818605,4082188⟩,
  ⟨3818548,4082134⟩,
  ⟨3818490,4082080⟩,
  ⟨3818433,4082026⟩,
  ⟨3818375,4081973⟩,
  ⟨3818318,4081919⟩,
  ⟨3818260,4081865⟩,
  ⟨3818203,4081811⟩,
  ⟨3818145,4081758⟩,
  ⟨3818088,4081704⟩,
  ⟨3818030,4081650⟩,
  ⟨3817973,4081597⟩,
  ⟨3817915,4081543⟩,
  ⟨3817858,4081489⟩,
  ⟨3817800,4081435⟩,
  ⟨3817743,4081382⟩,
  ⟨3817685,4081328⟩,
  ⟨3817628,4081274⟩,
  ⟨3817571,4081221⟩,
  ⟨3817513,4081167⟩,
  ⟨3817456,4081113⟩,
  ⟨3817398,4081060⟩,
  ⟨3817341,4081006⟩,
  ⟨3817283,4080953⟩,
  ⟨3817226,4080899⟩,
  ⟨3817169,4080845⟩,
  ⟨3817111,4080792⟩,
  ⟨3817054,4080738⟩,
  ⟨3816996,4080684⟩
]

theorem screenB552400Block08640_08672 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08640 screenB552400Boundary08672 screenB552400Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8640 screenB552400Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08672_08704 : List CellEndpoint := [
  ⟨3816939,4080631⟩,
  ⟨3816882,4080577⟩,
  ⟨3816824,4080524⟩,
  ⟨3816767,4080470⟩,
  ⟨3816710,4080416⟩,
  ⟨3816652,4080363⟩,
  ⟨3816595,4080309⟩,
  ⟨3816538,4080256⟩,
  ⟨3816480,4080202⟩,
  ⟨3816423,4080149⟩,
  ⟨3816366,4080095⟩,
  ⟨3816308,4080041⟩,
  ⟨3816251,4079988⟩,
  ⟨3816194,4079934⟩,
  ⟨3816136,4079881⟩,
  ⟨3816079,4079827⟩,
  ⟨3816022,4079774⟩,
  ⟨3815964,4079720⟩,
  ⟨3815907,4079667⟩,
  ⟨3815850,4079613⟩,
  ⟨3815793,4079560⟩,
  ⟨3815735,4079506⟩,
  ⟨3815678,4079453⟩,
  ⟨3815621,4079399⟩,
  ⟨3815564,4079346⟩,
  ⟨3815506,4079292⟩,
  ⟨3815449,4079239⟩,
  ⟨3815392,4079186⟩,
  ⟨3815335,4079132⟩,
  ⟨3815277,4079079⟩,
  ⟨3815220,4079025⟩,
  ⟨3815163,4078972⟩
]

theorem screenB552400Block08672_08704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08672 screenB552400Boundary08704 screenB552400Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8672 screenB552400Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08704_08736 : List CellEndpoint := [
  ⟨3815106,4078918⟩,
  ⟨3815049,4078865⟩,
  ⟨3814991,4078811⟩,
  ⟨3814934,4078758⟩,
  ⟨3814877,4078705⟩,
  ⟨3814820,4078651⟩,
  ⟨3814763,4078598⟩,
  ⟨3814705,4078544⟩,
  ⟨3814648,4078491⟩,
  ⟨3814591,4078438⟩,
  ⟨3814534,4078384⟩,
  ⟨3814477,4078331⟩,
  ⟨3814420,4078278⟩,
  ⟨3814363,4078224⟩,
  ⟨3814305,4078171⟩,
  ⟨3814248,4078118⟩,
  ⟨3814191,4078064⟩,
  ⟨3814134,4078011⟩,
  ⟨3814077,4077958⟩,
  ⟨3814020,4077904⟩,
  ⟨3813963,4077851⟩,
  ⟨3813906,4077798⟩,
  ⟨3813849,4077744⟩,
  ⟨3813792,4077691⟩,
  ⟨3813734,4077638⟩,
  ⟨3813677,4077584⟩,
  ⟨3813620,4077531⟩,
  ⟨3813563,4077478⟩,
  ⟨3813506,4077425⟩,
  ⟨3813449,4077371⟩,
  ⟨3813392,4077318⟩,
  ⟨3813335,4077265⟩
]

theorem screenB552400Block08704_08736 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08704 screenB552400Boundary08736 screenB552400Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8704 screenB552400Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08736_08768 : List CellEndpoint := [
  ⟨3813278,4077212⟩,
  ⟨3813221,4077158⟩,
  ⟨3813164,4077105⟩,
  ⟨3813107,4077052⟩,
  ⟨3813050,4076999⟩,
  ⟨3812993,4076945⟩,
  ⟨3812936,4076892⟩,
  ⟨3812879,4076839⟩,
  ⟨3812822,4076786⟩,
  ⟨3812765,4076732⟩,
  ⟨3812708,4076679⟩,
  ⟨3812651,4076626⟩,
  ⟨3812594,4076573⟩,
  ⟨3812537,4076520⟩,
  ⟨3812480,4076467⟩,
  ⟨3812423,4076413⟩,
  ⟨3812366,4076360⟩,
  ⟨3812309,4076307⟩,
  ⟨3812252,4076254⟩,
  ⟨3812196,4076201⟩,
  ⟨3812139,4076148⟩,
  ⟨3812082,4076094⟩,
  ⟨3812025,4076041⟩,
  ⟨3811968,4075988⟩,
  ⟨3811911,4075935⟩,
  ⟨3811854,4075882⟩,
  ⟨3811797,4075829⟩,
  ⟨3811740,4075776⟩,
  ⟨3811683,4075723⟩,
  ⟨3811627,4075670⟩,
  ⟨3811570,4075616⟩,
  ⟨3811513,4075563⟩
]

theorem screenB552400Block08736_08768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08736 screenB552400Boundary08768 screenB552400Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8736 screenB552400Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08768_08800 : List CellEndpoint := [
  ⟨3811456,4075510⟩,
  ⟨3811399,4075457⟩,
  ⟨3811342,4075404⟩,
  ⟨3811286,4075351⟩,
  ⟨3811229,4075298⟩,
  ⟨3811172,4075245⟩,
  ⟨3811115,4075192⟩,
  ⟨3811058,4075139⟩,
  ⟨3811001,4075086⟩,
  ⟨3810945,4075033⟩,
  ⟨3810888,4074980⟩,
  ⟨3810831,4074927⟩,
  ⟨3810774,4074874⟩,
  ⟨3810717,4074821⟩,
  ⟨3810661,4074768⟩,
  ⟨3810604,4074715⟩,
  ⟨3810547,4074662⟩,
  ⟨3810490,4074609⟩,
  ⟨3810434,4074556⟩,
  ⟨3810377,4074503⟩,
  ⟨3810320,4074450⟩,
  ⟨3810263,4074397⟩,
  ⟨3810207,4074344⟩,
  ⟨3810150,4074291⟩,
  ⟨3810093,4074238⟩,
  ⟨3810036,4074185⟩,
  ⟨3809980,4074132⟩,
  ⟨3809923,4074079⟩,
  ⟨3809866,4074026⟩,
  ⟨3809810,4073973⟩,
  ⟨3809753,4073920⟩,
  ⟨3809696,4073868⟩
]

theorem screenB552400Block08768_08800 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08768 screenB552400Boundary08800 screenB552400Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8768 screenB552400Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08800_08832 : List CellEndpoint := [
  ⟨3809640,4073815⟩,
  ⟨3809583,4073762⟩,
  ⟨3809526,4073709⟩,
  ⟨3809470,4073656⟩,
  ⟨3809413,4073603⟩,
  ⟨3809356,4073550⟩,
  ⟨3809300,4073497⟩,
  ⟨3809243,4073444⟩,
  ⟨3809186,4073392⟩,
  ⟨3809130,4073339⟩,
  ⟨3809073,4073286⟩,
  ⟨3809016,4073233⟩,
  ⟨3808960,4073180⟩,
  ⟨3808903,4073127⟩,
  ⟨3808847,4073075⟩,
  ⟨3808790,4073022⟩,
  ⟨3808733,4072969⟩,
  ⟨3808677,4072916⟩,
  ⟨3808620,4072863⟩,
  ⟨3808564,4072810⟩,
  ⟨3808507,4072758⟩,
  ⟨3808451,4072705⟩,
  ⟨3808394,4072652⟩,
  ⟨3808337,4072599⟩,
  ⟨3808281,4072547⟩,
  ⟨3808224,4072494⟩,
  ⟨3808168,4072441⟩,
  ⟨3808111,4072388⟩,
  ⟨3808055,4072335⟩,
  ⟨3807998,4072283⟩,
  ⟨3807942,4072230⟩,
  ⟨3807885,4072177⟩
]

theorem screenB552400Block08800_08832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08800 screenB552400Boundary08832 screenB552400Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8800 screenB552400Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08832_08864 : List CellEndpoint := [
  ⟨3807829,4072124⟩,
  ⟨3807772,4072072⟩,
  ⟨3807716,4072019⟩,
  ⟨3807659,4071966⟩,
  ⟨3807603,4071914⟩,
  ⟨3807546,4071861⟩,
  ⟨3807490,4071808⟩,
  ⟨3807433,4071755⟩,
  ⟨3807377,4071703⟩,
  ⟨3807320,4071650⟩,
  ⟨3807264,4071597⟩,
  ⟨3807207,4071545⟩,
  ⟨3807151,4071492⟩,
  ⟨3807095,4071439⟩,
  ⟨3807038,4071387⟩,
  ⟨3806982,4071334⟩,
  ⟨3806925,4071281⟩,
  ⟨3806869,4071229⟩,
  ⟨3806812,4071176⟩,
  ⟨3806756,4071124⟩,
  ⟨3806700,4071071⟩,
  ⟨3806643,4071018⟩,
  ⟨3806587,4070966⟩,
  ⟨3806530,4070913⟩,
  ⟨3806474,4070860⟩,
  ⟨3806418,4070808⟩,
  ⟨3806361,4070755⟩,
  ⟨3806305,4070703⟩,
  ⟨3806249,4070650⟩,
  ⟨3806192,4070598⟩,
  ⟨3806136,4070545⟩,
  ⟨3806080,4070492⟩
]

theorem screenB552400Block08832_08864 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08832 screenB552400Boundary08864 screenB552400Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8832 screenB552400Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08864_08896 : List CellEndpoint := [
  ⟨3806023,4070440⟩,
  ⟨3805967,4070387⟩,
  ⟨3805911,4070335⟩,
  ⟨3805854,4070282⟩,
  ⟨3805798,4070230⟩,
  ⟨3805742,4070177⟩,
  ⟨3805685,4070125⟩,
  ⟨3805629,4070072⟩,
  ⟨3805573,4070020⟩,
  ⟨3805516,4069967⟩,
  ⟨3805460,4069914⟩,
  ⟨3805404,4069862⟩,
  ⟨3805348,4069809⟩,
  ⟨3805291,4069757⟩,
  ⟨3805235,4069704⟩,
  ⟨3805179,4069652⟩,
  ⟨3805123,4069600⟩,
  ⟨3805066,4069547⟩,
  ⟨3805010,4069495⟩,
  ⟨3804954,4069442⟩,
  ⟨3804898,4069390⟩,
  ⟨3804841,4069337⟩,
  ⟨3804785,4069285⟩,
  ⟨3804729,4069232⟩,
  ⟨3804673,4069180⟩,
  ⟨3804616,4069127⟩,
  ⟨3804560,4069075⟩,
  ⟨3804504,4069023⟩,
  ⟨3804448,4068970⟩,
  ⟨3804392,4068918⟩,
  ⟨3804336,4068865⟩,
  ⟨3804279,4068813⟩
]

theorem screenB552400Block08864_08896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08864 screenB552400Boundary08896 screenB552400Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8864 screenB552400Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08896_08928 : List CellEndpoint := [
  ⟨3804223,4068761⟩,
  ⟨3804167,4068708⟩,
  ⟨3804111,4068656⟩,
  ⟨3804055,4068603⟩,
  ⟨3803999,4068551⟩,
  ⟨3803942,4068499⟩,
  ⟨3803886,4068446⟩,
  ⟨3803830,4068394⟩,
  ⟨3803774,4068342⟩,
  ⟨3803718,4068289⟩,
  ⟨3803662,4068237⟩,
  ⟨3803606,4068185⟩,
  ⟨3803550,4068132⟩,
  ⟨3803493,4068080⟩,
  ⟨3803437,4068028⟩,
  ⟨3803381,4067975⟩,
  ⟨3803325,4067923⟩,
  ⟨3803269,4067871⟩,
  ⟨3803213,4067818⟩,
  ⟨3803157,4067766⟩,
  ⟨3803101,4067714⟩,
  ⟨3803045,4067662⟩,
  ⟨3802989,4067609⟩,
  ⟨3802933,4067557⟩,
  ⟨3802877,4067505⟩,
  ⟨3802821,4067452⟩,
  ⟨3802765,4067400⟩,
  ⟨3802709,4067348⟩,
  ⟨3802653,4067296⟩,
  ⟨3802597,4067243⟩,
  ⟨3802541,4067191⟩,
  ⟨3802485,4067139⟩
]

theorem screenB552400Block08896_08928 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08896 screenB552400Boundary08928 screenB552400Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8896 screenB552400Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08928_08960 : List CellEndpoint := [
  ⟨3802429,4067087⟩,
  ⟨3802373,4067035⟩,
  ⟨3802317,4066982⟩,
  ⟨3802261,4066930⟩,
  ⟨3802205,4066878⟩,
  ⟨3802149,4066826⟩,
  ⟨3802093,4066774⟩,
  ⟨3802037,4066721⟩,
  ⟨3801981,4066669⟩,
  ⟨3801925,4066617⟩,
  ⟨3801869,4066565⟩,
  ⟨3801813,4066513⟩,
  ⟨3801757,4066460⟩,
  ⟨3801701,4066408⟩,
  ⟨3801645,4066356⟩,
  ⟨3801589,4066304⟩,
  ⟨3801533,4066252⟩,
  ⟨3801478,4066200⟩,
  ⟨3801422,4066148⟩,
  ⟨3801366,4066096⟩,
  ⟨3801310,4066043⟩,
  ⟨3801254,4065991⟩,
  ⟨3801198,4065939⟩,
  ⟨3801142,4065887⟩,
  ⟨3801086,4065835⟩,
  ⟨3801030,4065783⟩,
  ⟨3800975,4065731⟩,
  ⟨3800919,4065679⟩,
  ⟨3800863,4065627⟩,
  ⟨3800807,4065575⟩,
  ⟨3800751,4065522⟩,
  ⟨3800695,4065470⟩
]

theorem screenB552400Block08928_08960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08928 screenB552400Boundary08960 screenB552400Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8928 screenB552400Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08960_08992 : List CellEndpoint := [
  ⟨3800639,4065418⟩,
  ⟨3800584,4065366⟩,
  ⟨3800528,4065314⟩,
  ⟨3800472,4065262⟩,
  ⟨3800416,4065210⟩,
  ⟨3800360,4065158⟩,
  ⟨3800305,4065106⟩,
  ⟨3800249,4065054⟩,
  ⟨3800193,4065002⟩,
  ⟨3800137,4064950⟩,
  ⟨3800081,4064898⟩,
  ⟨3800026,4064846⟩,
  ⟨3799970,4064794⟩,
  ⟨3799914,4064742⟩,
  ⟨3799858,4064690⟩,
  ⟨3799803,4064638⟩,
  ⟨3799747,4064586⟩,
  ⟨3799691,4064534⟩,
  ⟨3799635,4064482⟩,
  ⟨3799580,4064430⟩,
  ⟨3799524,4064378⟩,
  ⟨3799468,4064326⟩,
  ⟨3799412,4064274⟩,
  ⟨3799357,4064222⟩,
  ⟨3799301,4064171⟩,
  ⟨3799245,4064119⟩,
  ⟨3799190,4064067⟩,
  ⟨3799134,4064015⟩,
  ⟨3799078,4063963⟩,
  ⟨3799023,4063911⟩,
  ⟨3798967,4063859⟩,
  ⟨3798911,4063807⟩
]

theorem screenB552400Block08960_08992 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08960 screenB552400Boundary08992 screenB552400Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8960 screenB552400Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08992_09024 : List CellEndpoint := [
  ⟨3798856,4063755⟩,
  ⟨3798800,4063703⟩,
  ⟨3798744,4063651⟩,
  ⟨3798689,4063600⟩,
  ⟨3798633,4063548⟩,
  ⟨3798577,4063496⟩,
  ⟨3798522,4063444⟩,
  ⟨3798466,4063392⟩,
  ⟨3798410,4063340⟩,
  ⟨3798355,4063288⟩,
  ⟨3798299,4063237⟩,
  ⟨3798244,4063185⟩,
  ⟨3798188,4063133⟩,
  ⟨3798132,4063081⟩,
  ⟨3798077,4063029⟩,
  ⟨3798021,4062977⟩,
  ⟨3797966,4062926⟩,
  ⟨3797910,4062874⟩,
  ⟨3797854,4062822⟩,
  ⟨3797799,4062770⟩,
  ⟨3797743,4062718⟩,
  ⟨3797688,4062667⟩,
  ⟨3797632,4062615⟩,
  ⟨3797577,4062563⟩,
  ⟨3797521,4062511⟩,
  ⟨3797466,4062460⟩,
  ⟨3797410,4062408⟩,
  ⟨3797355,4062356⟩,
  ⟨3797299,4062304⟩,
  ⟨3797243,4062253⟩,
  ⟨3797188,4062201⟩,
  ⟨3797132,4062149⟩
]

theorem screenB552400Block08992_09024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08992 screenB552400Boundary09024 screenB552400Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 8992 screenB552400Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09024_09056 : List CellEndpoint := [
  ⟨3797077,4062097⟩,
  ⟨3797021,4062046⟩,
  ⟨3796966,4061994⟩,
  ⟨3796910,4061942⟩,
  ⟨3796855,4061891⟩,
  ⟨3796800,4061839⟩,
  ⟨3796744,4061787⟩,
  ⟨3796689,4061735⟩,
  ⟨3796633,4061684⟩,
  ⟨3796578,4061632⟩,
  ⟨3796522,4061580⟩,
  ⟨3796467,4061529⟩,
  ⟨3796411,4061477⟩,
  ⟨3796356,4061425⟩,
  ⟨3796301,4061374⟩,
  ⟨3796245,4061322⟩,
  ⟨3796190,4061270⟩,
  ⟨3796134,4061219⟩,
  ⟨3796079,4061167⟩,
  ⟨3796023,4061116⟩,
  ⟨3795968,4061064⟩,
  ⟨3795913,4061012⟩,
  ⟨3795857,4060961⟩,
  ⟨3795802,4060909⟩,
  ⟨3795747,4060857⟩,
  ⟨3795691,4060806⟩,
  ⟨3795636,4060754⟩,
  ⟨3795580,4060703⟩,
  ⟨3795525,4060651⟩,
  ⟨3795470,4060600⟩,
  ⟨3795414,4060548⟩,
  ⟨3795359,4060496⟩
]

theorem screenB552400Block09024_09056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09024 screenB552400Boundary09056 screenB552400Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9024 screenB552400Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09056_09088 : List CellEndpoint := [
  ⟨3795304,4060445⟩,
  ⟨3795248,4060393⟩,
  ⟨3795193,4060342⟩,
  ⟨3795138,4060290⟩,
  ⟨3795082,4060239⟩,
  ⟨3795027,4060187⟩,
  ⟨3794972,4060136⟩,
  ⟨3794917,4060084⟩,
  ⟨3794861,4060033⟩,
  ⟨3794806,4059981⟩,
  ⟨3794751,4059929⟩,
  ⟨3794695,4059878⟩,
  ⟨3794640,4059826⟩,
  ⟨3794585,4059775⟩,
  ⟨3794530,4059723⟩,
  ⟨3794474,4059672⟩,
  ⟨3794419,4059621⟩,
  ⟨3794364,4059569⟩,
  ⟨3794309,4059518⟩,
  ⟨3794253,4059466⟩,
  ⟨3794198,4059415⟩,
  ⟨3794143,4059363⟩,
  ⟨3794088,4059312⟩,
  ⟨3794032,4059260⟩,
  ⟨3793977,4059209⟩,
  ⟨3793922,4059157⟩,
  ⟨3793867,4059106⟩,
  ⟨3793812,4059055⟩,
  ⟨3793756,4059003⟩,
  ⟨3793701,4058952⟩,
  ⟨3793646,4058900⟩,
  ⟨3793591,4058849⟩
]

theorem screenB552400Block09056_09088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09056 screenB552400Boundary09088 screenB552400Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9056 screenB552400Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09088_09120 : List CellEndpoint := [
  ⟨3793536,4058798⟩,
  ⟨3793480,4058746⟩,
  ⟨3793425,4058695⟩,
  ⟨3793370,4058643⟩,
  ⟨3793315,4058592⟩,
  ⟨3793260,4058541⟩,
  ⟨3793205,4058489⟩,
  ⟨3793150,4058438⟩,
  ⟨3793094,4058386⟩,
  ⟨3793039,4058335⟩,
  ⟨3792984,4058284⟩,
  ⟨3792929,4058232⟩,
  ⟨3792874,4058181⟩,
  ⟨3792819,4058130⟩,
  ⟨3792764,4058078⟩,
  ⟨3792709,4058027⟩,
  ⟨3792653,4057976⟩,
  ⟨3792598,4057924⟩,
  ⟨3792543,4057873⟩,
  ⟨3792488,4057822⟩,
  ⟨3792433,4057771⟩,
  ⟨3792378,4057719⟩,
  ⟨3792323,4057668⟩,
  ⟨3792268,4057617⟩,
  ⟨3792213,4057565⟩,
  ⟨3792158,4057514⟩,
  ⟨3792103,4057463⟩,
  ⟨3792048,4057412⟩,
  ⟨3791993,4057360⟩,
  ⟨3791938,4057309⟩,
  ⟨3791883,4057258⟩,
  ⟨3791828,4057207⟩
]

theorem screenB552400Block09088_09120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09088 screenB552400Boundary09120 screenB552400Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9088 screenB552400Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09120_09152 : List CellEndpoint := [
  ⟨3791773,4057155⟩,
  ⟨3791718,4057104⟩,
  ⟨3791663,4057053⟩,
  ⟨3791608,4057002⟩,
  ⟨3791553,4056950⟩,
  ⟨3791498,4056899⟩,
  ⟨3791443,4056848⟩,
  ⟨3791388,4056797⟩,
  ⟨3791333,4056746⟩,
  ⟨3791278,4056694⟩,
  ⟨3791223,4056643⟩,
  ⟨3791168,4056592⟩,
  ⟨3791113,4056541⟩,
  ⟨3791058,4056490⟩,
  ⟨3791003,4056439⟩,
  ⟨3790948,4056387⟩,
  ⟨3790893,4056336⟩,
  ⟨3790838,4056285⟩,
  ⟨3790783,4056234⟩,
  ⟨3790728,4056183⟩,
  ⟨3790674,4056132⟩,
  ⟨3790619,4056081⟩,
  ⟨3790564,4056029⟩,
  ⟨3790509,4055978⟩,
  ⟨3790454,4055927⟩,
  ⟨3790399,4055876⟩,
  ⟨3790344,4055825⟩,
  ⟨3790289,4055774⟩,
  ⟨3790234,4055723⟩,
  ⟨3790180,4055672⟩,
  ⟨3790125,4055621⟩,
  ⟨3790070,4055569⟩
]

theorem screenB552400Block09120_09152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09120 screenB552400Boundary09152 screenB552400Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9120 screenB552400Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09152_09184 : List CellEndpoint := [
  ⟨3790015,4055518⟩,
  ⟨3789960,4055467⟩,
  ⟨3789905,4055416⟩,
  ⟨3789850,4055365⟩,
  ⟨3789796,4055314⟩,
  ⟨3789741,4055263⟩,
  ⟨3789686,4055212⟩,
  ⟨3789631,4055161⟩,
  ⟨3789576,4055110⟩,
  ⟨3789522,4055059⟩,
  ⟨3789467,4055008⟩,
  ⟨3789412,4054957⟩,
  ⟨3789357,4054906⟩,
  ⟨3789302,4054855⟩,
  ⟨3789248,4054804⟩,
  ⟨3789193,4054753⟩,
  ⟨3789138,4054702⟩,
  ⟨3789083,4054651⟩,
  ⟨3789028,4054600⟩,
  ⟨3788974,4054549⟩,
  ⟨3788919,4054498⟩,
  ⟨3788864,4054447⟩,
  ⟨3788809,4054396⟩,
  ⟨3788755,4054345⟩,
  ⟨3788700,4054294⟩,
  ⟨3788645,4054243⟩,
  ⟨3788591,4054192⟩,
  ⟨3788536,4054141⟩,
  ⟨3788481,4054090⟩,
  ⟨3788426,4054039⟩,
  ⟨3788372,4053988⟩,
  ⟨3788317,4053937⟩
]

theorem screenB552400Block09152_09184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09152 screenB552400Boundary09184 screenB552400Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9152 screenB552400Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows09184_09216 : List CellEndpoint := [
  ⟨3788262,4053886⟩,
  ⟨3788208,4053836⟩,
  ⟨3788153,4053785⟩,
  ⟨3788098,4053734⟩,
  ⟨3788044,4053683⟩,
  ⟨3787989,4053632⟩,
  ⟨3787934,4053581⟩,
  ⟨3787880,4053530⟩,
  ⟨3787825,4053479⟩,
  ⟨3787770,4053428⟩,
  ⟨3787716,4053378⟩,
  ⟨3787661,4053327⟩,
  ⟨3787606,4053276⟩,
  ⟨3787552,4053225⟩,
  ⟨3787497,4053174⟩,
  ⟨3787442,4053123⟩,
  ⟨3787388,4053072⟩,
  ⟨3787333,4053022⟩,
  ⟨3787279,4052971⟩,
  ⟨3787224,4052920⟩,
  ⟨3787169,4052869⟩,
  ⟨3787115,4052818⟩,
  ⟨3787060,4052768⟩,
  ⟨3787006,4052717⟩,
  ⟨3786951,4052666⟩,
  ⟨3786897,4052615⟩,
  ⟨3786842,4052564⟩,
  ⟨3786787,4052514⟩,
  ⟨3786733,4052463⟩,
  ⟨3786678,4052412⟩,
  ⟨3786624,4052361⟩,
  ⟨3786569,4052310⟩
]

theorem screenB552400Block09184_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09184 screenB552400Boundary09216 screenB552400Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 9184 screenB552400Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows08192_08256 : List CellEndpoint := screenB552400Rows08192_08224++screenB552400Rows08224_08256
theorem screenB552400Block08192_08256 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary08256 screenB552400Rows08192_08256 :=
  screenB552400Block08192_08224.append screenB552400Block08224_08256

def screenB552400Rows08256_08320 : List CellEndpoint := screenB552400Rows08256_08288++screenB552400Rows08288_08320
theorem screenB552400Block08256_08320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08256 screenB552400Boundary08320 screenB552400Rows08256_08320 :=
  screenB552400Block08256_08288.append screenB552400Block08288_08320

def screenB552400Rows08192_08320 : List CellEndpoint := screenB552400Rows08192_08256++screenB552400Rows08256_08320
theorem screenB552400Block08192_08320 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary08320 screenB552400Rows08192_08320 :=
  screenB552400Block08192_08256.append screenB552400Block08256_08320

def screenB552400Rows08320_08384 : List CellEndpoint := screenB552400Rows08320_08352++screenB552400Rows08352_08384
theorem screenB552400Block08320_08384 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08320 screenB552400Boundary08384 screenB552400Rows08320_08384 :=
  screenB552400Block08320_08352.append screenB552400Block08352_08384

def screenB552400Rows08384_08448 : List CellEndpoint := screenB552400Rows08384_08416++screenB552400Rows08416_08448
theorem screenB552400Block08384_08448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08384 screenB552400Boundary08448 screenB552400Rows08384_08448 :=
  screenB552400Block08384_08416.append screenB552400Block08416_08448

def screenB552400Rows08320_08448 : List CellEndpoint := screenB552400Rows08320_08384++screenB552400Rows08384_08448
theorem screenB552400Block08320_08448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08320 screenB552400Boundary08448 screenB552400Rows08320_08448 :=
  screenB552400Block08320_08384.append screenB552400Block08384_08448

def screenB552400Rows08192_08448 : List CellEndpoint := screenB552400Rows08192_08320++screenB552400Rows08320_08448
theorem screenB552400Block08192_08448 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary08448 screenB552400Rows08192_08448 :=
  screenB552400Block08192_08320.append screenB552400Block08320_08448

def screenB552400Rows08448_08512 : List CellEndpoint := screenB552400Rows08448_08480++screenB552400Rows08480_08512
theorem screenB552400Block08448_08512 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08448 screenB552400Boundary08512 screenB552400Rows08448_08512 :=
  screenB552400Block08448_08480.append screenB552400Block08480_08512

def screenB552400Rows08512_08576 : List CellEndpoint := screenB552400Rows08512_08544++screenB552400Rows08544_08576
theorem screenB552400Block08512_08576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08512 screenB552400Boundary08576 screenB552400Rows08512_08576 :=
  screenB552400Block08512_08544.append screenB552400Block08544_08576

def screenB552400Rows08448_08576 : List CellEndpoint := screenB552400Rows08448_08512++screenB552400Rows08512_08576
theorem screenB552400Block08448_08576 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08448 screenB552400Boundary08576 screenB552400Rows08448_08576 :=
  screenB552400Block08448_08512.append screenB552400Block08512_08576

def screenB552400Rows08576_08640 : List CellEndpoint := screenB552400Rows08576_08608++screenB552400Rows08608_08640
theorem screenB552400Block08576_08640 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08576 screenB552400Boundary08640 screenB552400Rows08576_08640 :=
  screenB552400Block08576_08608.append screenB552400Block08608_08640

def screenB552400Rows08640_08704 : List CellEndpoint := screenB552400Rows08640_08672++screenB552400Rows08672_08704
theorem screenB552400Block08640_08704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08640 screenB552400Boundary08704 screenB552400Rows08640_08704 :=
  screenB552400Block08640_08672.append screenB552400Block08672_08704

def screenB552400Rows08576_08704 : List CellEndpoint := screenB552400Rows08576_08640++screenB552400Rows08640_08704
theorem screenB552400Block08576_08704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08576 screenB552400Boundary08704 screenB552400Rows08576_08704 :=
  screenB552400Block08576_08640.append screenB552400Block08640_08704

def screenB552400Rows08448_08704 : List CellEndpoint := screenB552400Rows08448_08576++screenB552400Rows08576_08704
theorem screenB552400Block08448_08704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08448 screenB552400Boundary08704 screenB552400Rows08448_08704 :=
  screenB552400Block08448_08576.append screenB552400Block08576_08704

def screenB552400Rows08192_08704 : List CellEndpoint := screenB552400Rows08192_08448++screenB552400Rows08448_08704
theorem screenB552400Block08192_08704 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary08704 screenB552400Rows08192_08704 :=
  screenB552400Block08192_08448.append screenB552400Block08448_08704

def screenB552400Rows08704_08768 : List CellEndpoint := screenB552400Rows08704_08736++screenB552400Rows08736_08768
theorem screenB552400Block08704_08768 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08704 screenB552400Boundary08768 screenB552400Rows08704_08768 :=
  screenB552400Block08704_08736.append screenB552400Block08736_08768

def screenB552400Rows08768_08832 : List CellEndpoint := screenB552400Rows08768_08800++screenB552400Rows08800_08832
theorem screenB552400Block08768_08832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08768 screenB552400Boundary08832 screenB552400Rows08768_08832 :=
  screenB552400Block08768_08800.append screenB552400Block08800_08832

def screenB552400Rows08704_08832 : List CellEndpoint := screenB552400Rows08704_08768++screenB552400Rows08768_08832
theorem screenB552400Block08704_08832 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08704 screenB552400Boundary08832 screenB552400Rows08704_08832 :=
  screenB552400Block08704_08768.append screenB552400Block08768_08832

def screenB552400Rows08832_08896 : List CellEndpoint := screenB552400Rows08832_08864++screenB552400Rows08864_08896
theorem screenB552400Block08832_08896 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08832 screenB552400Boundary08896 screenB552400Rows08832_08896 :=
  screenB552400Block08832_08864.append screenB552400Block08864_08896

def screenB552400Rows08896_08960 : List CellEndpoint := screenB552400Rows08896_08928++screenB552400Rows08928_08960
theorem screenB552400Block08896_08960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08896 screenB552400Boundary08960 screenB552400Rows08896_08960 :=
  screenB552400Block08896_08928.append screenB552400Block08928_08960

def screenB552400Rows08832_08960 : List CellEndpoint := screenB552400Rows08832_08896++screenB552400Rows08896_08960
theorem screenB552400Block08832_08960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08832 screenB552400Boundary08960 screenB552400Rows08832_08960 :=
  screenB552400Block08832_08896.append screenB552400Block08896_08960

def screenB552400Rows08704_08960 : List CellEndpoint := screenB552400Rows08704_08832++screenB552400Rows08832_08960
theorem screenB552400Block08704_08960 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08704 screenB552400Boundary08960 screenB552400Rows08704_08960 :=
  screenB552400Block08704_08832.append screenB552400Block08832_08960

def screenB552400Rows08960_09024 : List CellEndpoint := screenB552400Rows08960_08992++screenB552400Rows08992_09024
theorem screenB552400Block08960_09024 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08960 screenB552400Boundary09024 screenB552400Rows08960_09024 :=
  screenB552400Block08960_08992.append screenB552400Block08992_09024

def screenB552400Rows09024_09088 : List CellEndpoint := screenB552400Rows09024_09056++screenB552400Rows09056_09088
theorem screenB552400Block09024_09088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09024 screenB552400Boundary09088 screenB552400Rows09024_09088 :=
  screenB552400Block09024_09056.append screenB552400Block09056_09088

def screenB552400Rows08960_09088 : List CellEndpoint := screenB552400Rows08960_09024++screenB552400Rows09024_09088
theorem screenB552400Block08960_09088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08960 screenB552400Boundary09088 screenB552400Rows08960_09088 :=
  screenB552400Block08960_09024.append screenB552400Block09024_09088

def screenB552400Rows09088_09152 : List CellEndpoint := screenB552400Rows09088_09120++screenB552400Rows09120_09152
theorem screenB552400Block09088_09152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09088 screenB552400Boundary09152 screenB552400Rows09088_09152 :=
  screenB552400Block09088_09120.append screenB552400Block09120_09152

def screenB552400Rows09152_09216 : List CellEndpoint := screenB552400Rows09152_09184++screenB552400Rows09184_09216
theorem screenB552400Block09152_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09152 screenB552400Boundary09216 screenB552400Rows09152_09216 :=
  screenB552400Block09152_09184.append screenB552400Block09184_09216

def screenB552400Rows09088_09216 : List CellEndpoint := screenB552400Rows09088_09152++screenB552400Rows09152_09216
theorem screenB552400Block09088_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary09088 screenB552400Boundary09216 screenB552400Rows09088_09216 :=
  screenB552400Block09088_09152.append screenB552400Block09152_09216

def screenB552400Rows08960_09216 : List CellEndpoint := screenB552400Rows08960_09088++screenB552400Rows09088_09216
theorem screenB552400Block08960_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08960 screenB552400Boundary09216 screenB552400Rows08960_09216 :=
  screenB552400Block08960_09088.append screenB552400Block09088_09216

def screenB552400Rows08704_09216 : List CellEndpoint := screenB552400Rows08704_08960++screenB552400Rows08960_09216
theorem screenB552400Block08704_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08704 screenB552400Boundary09216 screenB552400Rows08704_09216 :=
  screenB552400Block08704_08960.append screenB552400Block08960_09216

def screenB552400Rows08192_09216 : List CellEndpoint := screenB552400Rows08192_08704++screenB552400Rows08704_09216
theorem screenB552400Block08192_09216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary08192 screenB552400Boundary09216 screenB552400Rows08192_09216 :=
  screenB552400Block08192_08704.append screenB552400Block08704_09216

end V8.RealModel.ScreenGrid
