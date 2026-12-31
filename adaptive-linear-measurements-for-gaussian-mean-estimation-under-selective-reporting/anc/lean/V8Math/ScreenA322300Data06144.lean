import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows06144_06176 : List CellEndpoint := [
  ⟨3846213,4107703⟩,
  ⟨3846133,4107628⟩,
  ⟨3846053,4107552⟩,
  ⟨3845973,4107477⟩,
  ⟨3845893,4107402⟩,
  ⟨3845814,4107327⟩,
  ⟨3845734,4107252⟩,
  ⟨3845654,4107177⟩,
  ⟨3845574,4107102⟩,
  ⟨3845494,4107026⟩,
  ⟨3845415,4106951⟩,
  ⟨3845335,4106876⟩,
  ⟨3845255,4106801⟩,
  ⟨3845175,4106726⟩,
  ⟨3845096,4106651⟩,
  ⟨3845016,4106576⟩,
  ⟨3844936,4106501⟩,
  ⟨3844857,4106426⟩,
  ⟨3844777,4106351⟩,
  ⟨3844697,4106276⟩,
  ⟨3844618,4106201⟩,
  ⟨3844538,4106126⟩,
  ⟨3844458,4106051⟩,
  ⟨3844379,4105976⟩,
  ⟨3844299,4105901⟩,
  ⟨3844220,4105826⟩,
  ⟨3844140,4105751⟩,
  ⟨3844060,4105676⟩,
  ⟨3843981,4105601⟩,
  ⟨3843901,4105526⟩,
  ⟨3843822,4105452⟩,
  ⟨3843742,4105377⟩
]

theorem screenA322300Block06144_06176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary06176 screenA322300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6144 screenA322300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06176_06208 : List CellEndpoint := [
  ⟨3843663,4105302⟩,
  ⟨3843583,4105227⟩,
  ⟨3843504,4105152⟩,
  ⟨3843424,4105077⟩,
  ⟨3843345,4105003⟩,
  ⟨3843265,4104928⟩,
  ⟨3843186,4104853⟩,
  ⟨3843106,4104778⟩,
  ⟨3843027,4104703⟩,
  ⟨3842948,4104629⟩,
  ⟨3842868,4104554⟩,
  ⟨3842789,4104479⟩,
  ⟨3842709,4104404⟩,
  ⟨3842630,4104330⟩,
  ⟨3842551,4104255⟩,
  ⟨3842471,4104180⟩,
  ⟨3842392,4104106⟩,
  ⟨3842313,4104031⟩,
  ⟨3842233,4103956⟩,
  ⟨3842154,4103882⟩,
  ⟨3842075,4103807⟩,
  ⟨3841995,4103732⟩,
  ⟨3841916,4103658⟩,
  ⟨3841837,4103583⟩,
  ⟨3841758,4103508⟩,
  ⟨3841678,4103434⟩,
  ⟨3841599,4103359⟩,
  ⟨3841520,4103285⟩,
  ⟨3841441,4103210⟩,
  ⟨3841362,4103136⟩,
  ⟨3841282,4103061⟩,
  ⟨3841203,4102987⟩
]

theorem screenA322300Block06176_06208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06176 screenA322300Boundary06208 screenA322300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6176 screenA322300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06208_06240 : List CellEndpoint := [
  ⟨3841124,4102912⟩,
  ⟨3841045,4102838⟩,
  ⟨3840966,4102763⟩,
  ⟨3840887,4102689⟩,
  ⟨3840808,4102614⟩,
  ⟨3840729,4102540⟩,
  ⟨3840649,4102465⟩,
  ⟨3840570,4102391⟩,
  ⟨3840491,4102316⟩,
  ⟨3840412,4102242⟩,
  ⟨3840333,4102167⟩,
  ⟨3840254,4102093⟩,
  ⟨3840175,4102019⟩,
  ⟨3840096,4101944⟩,
  ⟨3840017,4101870⟩,
  ⟨3839938,4101796⟩,
  ⟨3839859,4101721⟩,
  ⟨3839780,4101647⟩,
  ⟨3839701,4101573⟩,
  ⟨3839622,4101498⟩,
  ⟨3839543,4101424⟩,
  ⟨3839464,4101350⟩,
  ⟨3839386,4101275⟩,
  ⟨3839307,4101201⟩,
  ⟨3839228,4101127⟩,
  ⟨3839149,4101053⟩,
  ⟨3839070,4100978⟩,
  ⟨3838991,4100904⟩,
  ⟨3838912,4100830⟩,
  ⟨3838833,4100756⟩,
  ⟨3838755,4100682⟩,
  ⟨3838676,4100607⟩
]

theorem screenA322300Block06208_06240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06208 screenA322300Boundary06240 screenA322300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6208 screenA322300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06240_06272 : List CellEndpoint := [
  ⟨3838597,4100533⟩,
  ⟨3838518,4100459⟩,
  ⟨3838439,4100385⟩,
  ⟨3838361,4100311⟩,
  ⟨3838282,4100237⟩,
  ⟨3838203,4100163⟩,
  ⟨3838124,4100088⟩,
  ⟨3838046,4100014⟩,
  ⟨3837967,4099940⟩,
  ⟨3837888,4099866⟩,
  ⟨3837810,4099792⟩,
  ⟨3837731,4099718⟩,
  ⟨3837652,4099644⟩,
  ⟨3837574,4099570⟩,
  ⟨3837495,4099496⟩,
  ⟨3837416,4099422⟩,
  ⟨3837338,4099348⟩,
  ⟨3837259,4099274⟩,
  ⟨3837181,4099200⟩,
  ⟨3837102,4099126⟩,
  ⟨3837023,4099052⟩,
  ⟨3836945,4098978⟩,
  ⟨3836866,4098904⟩,
  ⟨3836788,4098830⟩,
  ⟨3836709,4098756⟩,
  ⟨3836631,4098682⟩,
  ⟨3836552,4098608⟩,
  ⟨3836474,4098535⟩,
  ⟨3836395,4098461⟩,
  ⟨3836317,4098387⟩,
  ⟨3836238,4098313⟩,
  ⟨3836160,4098239⟩
]

theorem screenA322300Block06240_06272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06240 screenA322300Boundary06272 screenA322300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6240 screenA322300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06272_06304 : List CellEndpoint := [
  ⟨3836081,4098165⟩,
  ⟨3836003,4098092⟩,
  ⟨3835924,4098018⟩,
  ⟨3835846,4097944⟩,
  ⟨3835768,4097870⟩,
  ⟨3835689,4097796⟩,
  ⟨3835611,4097723⟩,
  ⟨3835532,4097649⟩,
  ⟨3835454,4097575⟩,
  ⟨3835376,4097501⟩,
  ⟨3835297,4097428⟩,
  ⟨3835219,4097354⟩,
  ⟨3835141,4097280⟩,
  ⟨3835062,4097206⟩,
  ⟨3834984,4097133⟩,
  ⟨3834906,4097059⟩,
  ⟨3834828,4096985⟩,
  ⟨3834749,4096912⟩,
  ⟨3834671,4096838⟩,
  ⟨3834593,4096765⟩,
  ⟨3834515,4096691⟩,
  ⟨3834436,4096617⟩,
  ⟨3834358,4096544⟩,
  ⟨3834280,4096470⟩,
  ⟨3834202,4096397⟩,
  ⟨3834124,4096323⟩,
  ⟨3834046,4096249⟩,
  ⟨3833967,4096176⟩,
  ⟨3833889,4096102⟩,
  ⟨3833811,4096029⟩,
  ⟨3833733,4095955⟩,
  ⟨3833655,4095882⟩
]

theorem screenA322300Block06272_06304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06272 screenA322300Boundary06304 screenA322300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6272 screenA322300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06304_06336 : List CellEndpoint := [
  ⟨3833577,4095808⟩,
  ⟨3833499,4095735⟩,
  ⟨3833421,4095661⟩,
  ⟨3833343,4095588⟩,
  ⟨3833265,4095514⟩,
  ⟨3833186,4095441⟩,
  ⟨3833108,4095368⟩,
  ⟨3833030,4095294⟩,
  ⟨3832952,4095221⟩,
  ⟨3832874,4095147⟩,
  ⟨3832796,4095074⟩,
  ⟨3832718,4095001⟩,
  ⟨3832640,4094927⟩,
  ⟨3832563,4094854⟩,
  ⟨3832485,4094780⟩,
  ⟨3832407,4094707⟩,
  ⟨3832329,4094634⟩,
  ⟨3832251,4094560⟩,
  ⟨3832173,4094487⟩,
  ⟨3832095,4094414⟩,
  ⟨3832017,4094341⟩,
  ⟨3831939,4094267⟩,
  ⟨3831861,4094194⟩,
  ⟨3831784,4094121⟩,
  ⟨3831706,4094048⟩,
  ⟨3831628,4093974⟩,
  ⟨3831550,4093901⟩,
  ⟨3831472,4093828⟩,
  ⟨3831394,4093755⟩,
  ⟨3831317,4093681⟩,
  ⟨3831239,4093608⟩,
  ⟨3831161,4093535⟩
]

theorem screenA322300Block06304_06336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06304 screenA322300Boundary06336 screenA322300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6304 screenA322300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06336_06368 : List CellEndpoint := [
  ⟨3831083,4093462⟩,
  ⟨3831006,4093389⟩,
  ⟨3830928,4093316⟩,
  ⟨3830850,4093242⟩,
  ⟨3830772,4093169⟩,
  ⟨3830695,4093096⟩,
  ⟨3830617,4093023⟩,
  ⟨3830539,4092950⟩,
  ⟨3830462,4092877⟩,
  ⟨3830384,4092804⟩,
  ⟨3830306,4092731⟩,
  ⟨3830229,4092658⟩,
  ⟨3830151,4092585⟩,
  ⟨3830074,4092512⟩,
  ⟨3829996,4092439⟩,
  ⟨3829918,4092366⟩,
  ⟨3829841,4092293⟩,
  ⟨3829763,4092220⟩,
  ⟨3829686,4092147⟩,
  ⟨3829608,4092074⟩,
  ⟨3829531,4092001⟩,
  ⟨3829453,4091928⟩,
  ⟨3829375,4091855⟩,
  ⟨3829298,4091782⟩,
  ⟨3829220,4091709⟩,
  ⟨3829143,4091636⟩,
  ⟨3829066,4091563⟩,
  ⟨3828988,4091490⟩,
  ⟨3828911,4091418⟩,
  ⟨3828833,4091345⟩,
  ⟨3828756,4091272⟩,
  ⟨3828678,4091199⟩
]

theorem screenA322300Block06336_06368 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06336 screenA322300Boundary06368 screenA322300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6336 screenA322300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06368_06400 : List CellEndpoint := [
  ⟨3828601,4091126⟩,
  ⟨3828523,4091053⟩,
  ⟨3828446,4090981⟩,
  ⟨3828369,4090908⟩,
  ⟨3828291,4090835⟩,
  ⟨3828214,4090762⟩,
  ⟨3828137,4090689⟩,
  ⟨3828059,4090617⟩,
  ⟨3827982,4090544⟩,
  ⟨3827905,4090471⟩,
  ⟨3827827,4090398⟩,
  ⟨3827750,4090326⟩,
  ⟨3827673,4090253⟩,
  ⟨3827596,4090180⟩,
  ⟨3827518,4090108⟩,
  ⟨3827441,4090035⟩,
  ⟨3827364,4089962⟩,
  ⟨3827287,4089890⟩,
  ⟨3827209,4089817⟩,
  ⟨3827132,4089744⟩,
  ⟨3827055,4089672⟩,
  ⟨3826978,4089599⟩,
  ⟨3826901,4089526⟩,
  ⟨3826823,4089454⟩,
  ⟨3826746,4089381⟩,
  ⟨3826669,4089309⟩,
  ⟨3826592,4089236⟩,
  ⟨3826515,4089164⟩,
  ⟨3826438,4089091⟩,
  ⟨3826361,4089019⟩,
  ⟨3826284,4088946⟩,
  ⟨3826206,4088873⟩
]

theorem screenA322300Block06368_06400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06368 screenA322300Boundary06400 screenA322300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6368 screenA322300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06400_06432 : List CellEndpoint := [
  ⟨3826129,4088801⟩,
  ⟨3826052,4088728⟩,
  ⟨3825975,4088656⟩,
  ⟨3825898,4088584⟩,
  ⟨3825821,4088511⟩,
  ⟨3825744,4088439⟩,
  ⟨3825667,4088366⟩,
  ⟨3825590,4088294⟩,
  ⟨3825513,4088221⟩,
  ⟨3825436,4088149⟩,
  ⟨3825359,4088076⟩,
  ⟨3825282,4088004⟩,
  ⟨3825205,4087932⟩,
  ⟨3825128,4087859⟩,
  ⟨3825052,4087787⟩,
  ⟨3824975,4087715⟩,
  ⟨3824898,4087642⟩,
  ⟨3824821,4087570⟩,
  ⟨3824744,4087498⟩,
  ⟨3824667,4087425⟩,
  ⟨3824590,4087353⟩,
  ⟨3824513,4087281⟩,
  ⟨3824437,4087208⟩,
  ⟨3824360,4087136⟩,
  ⟨3824283,4087064⟩,
  ⟨3824206,4086992⟩,
  ⟨3824129,4086919⟩,
  ⟨3824052,4086847⟩,
  ⟨3823976,4086775⟩,
  ⟨3823899,4086703⟩,
  ⟨3823822,4086631⟩,
  ⟨3823745,4086558⟩
]

theorem screenA322300Block06400_06432 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06400 screenA322300Boundary06432 screenA322300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6400 screenA322300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06432_06464 : List CellEndpoint := [
  ⟨3823669,4086486⟩,
  ⟨3823592,4086414⟩,
  ⟨3823515,4086342⟩,
  ⟨3823439,4086270⟩,
  ⟨3823362,4086198⟩,
  ⟨3823285,4086125⟩,
  ⟨3823208,4086053⟩,
  ⟨3823132,4085981⟩,
  ⟨3823055,4085909⟩,
  ⟨3822978,4085837⟩,
  ⟨3822902,4085765⟩,
  ⟨3822825,4085693⟩,
  ⟨3822749,4085621⟩,
  ⟨3822672,4085549⟩,
  ⟨3822595,4085477⟩,
  ⟨3822519,4085405⟩,
  ⟨3822442,4085333⟩,
  ⟨3822366,4085261⟩,
  ⟨3822289,4085189⟩,
  ⟨3822213,4085117⟩,
  ⟨3822136,4085045⟩,
  ⟨3822060,4084973⟩,
  ⟨3821983,4084901⟩,
  ⟨3821907,4084829⟩,
  ⟨3821830,4084757⟩,
  ⟨3821754,4084685⟩,
  ⟨3821677,4084613⟩,
  ⟨3821601,4084541⟩,
  ⟨3821524,4084469⟩,
  ⟨3821448,4084397⟩,
  ⟨3821371,4084325⟩,
  ⟨3821295,4084253⟩
]

theorem screenA322300Block06432_06464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06432 screenA322300Boundary06464 screenA322300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6432 screenA322300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06464_06496 : List CellEndpoint := [
  ⟨3821219,4084182⟩,
  ⟨3821142,4084110⟩,
  ⟨3821066,4084038⟩,
  ⟨3820989,4083966⟩,
  ⟨3820913,4083894⟩,
  ⟨3820837,4083822⟩,
  ⟨3820760,4083751⟩,
  ⟨3820684,4083679⟩,
  ⟨3820608,4083607⟩,
  ⟨3820531,4083535⟩,
  ⟨3820455,4083464⟩,
  ⟨3820379,4083392⟩,
  ⟨3820303,4083320⟩,
  ⟨3820226,4083248⟩,
  ⟨3820150,4083177⟩,
  ⟨3820074,4083105⟩,
  ⟨3819997,4083033⟩,
  ⟨3819921,4082962⟩,
  ⟨3819845,4082890⟩,
  ⟨3819769,4082818⟩,
  ⟨3819693,4082747⟩,
  ⟨3819616,4082675⟩,
  ⟨3819540,4082603⟩,
  ⟨3819464,4082532⟩,
  ⟨3819388,4082460⟩,
  ⟨3819312,4082388⟩,
  ⟨3819236,4082317⟩,
  ⟨3819160,4082245⟩,
  ⟨3819083,4082174⟩,
  ⟨3819007,4082102⟩,
  ⟨3818931,4082030⟩,
  ⟨3818855,4081959⟩
]

theorem screenA322300Block06464_06496 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06464 screenA322300Boundary06496 screenA322300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6464 screenA322300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06496_06528 : List CellEndpoint := [
  ⟨3818779,4081887⟩,
  ⟨3818703,4081816⟩,
  ⟨3818627,4081744⟩,
  ⟨3818551,4081673⟩,
  ⟨3818475,4081601⟩,
  ⟨3818399,4081530⟩,
  ⟨3818323,4081458⟩,
  ⟨3818247,4081387⟩,
  ⟨3818171,4081315⟩,
  ⟨3818095,4081244⟩,
  ⟨3818019,4081172⟩,
  ⟨3817943,4081101⟩,
  ⟨3817867,4081030⟩,
  ⟨3817791,4080958⟩,
  ⟨3817715,4080887⟩,
  ⟨3817639,4080815⟩,
  ⟨3817563,4080744⟩,
  ⟨3817487,4080673⟩,
  ⟨3817411,4080601⟩,
  ⟨3817336,4080530⟩,
  ⟨3817260,4080459⟩,
  ⟨3817184,4080387⟩,
  ⟨3817108,4080316⟩,
  ⟨3817032,4080245⟩,
  ⟨3816956,4080173⟩,
  ⟨3816881,4080102⟩,
  ⟨3816805,4080031⟩,
  ⟨3816729,4079959⟩,
  ⟨3816653,4079888⟩,
  ⟨3816577,4079817⟩,
  ⟨3816502,4079746⟩,
  ⟨3816426,4079674⟩
]

theorem screenA322300Block06496_06528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06496 screenA322300Boundary06528 screenA322300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6496 screenA322300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06528_06560 : List CellEndpoint := [
  ⟨3816350,4079603⟩,
  ⟨3816274,4079532⟩,
  ⟨3816199,4079461⟩,
  ⟨3816123,4079390⟩,
  ⟨3816047,4079318⟩,
  ⟨3815971,4079247⟩,
  ⟨3815896,4079176⟩,
  ⟨3815820,4079105⟩,
  ⟨3815744,4079034⟩,
  ⟨3815669,4078963⟩,
  ⟨3815593,4078891⟩,
  ⟨3815517,4078820⟩,
  ⟨3815442,4078749⟩,
  ⟨3815366,4078678⟩,
  ⟨3815291,4078607⟩,
  ⟨3815215,4078536⟩,
  ⟨3815139,4078465⟩,
  ⟨3815064,4078394⟩,
  ⟨3814988,4078323⟩,
  ⟨3814913,4078252⟩,
  ⟨3814837,4078181⟩,
  ⟨3814762,4078110⟩,
  ⟨3814686,4078039⟩,
  ⟨3814611,4077968⟩,
  ⟨3814535,4077897⟩,
  ⟨3814460,4077826⟩,
  ⟨3814384,4077755⟩,
  ⟨3814309,4077684⟩,
  ⟨3814233,4077613⟩,
  ⟨3814158,4077542⟩,
  ⟨3814082,4077471⟩,
  ⟨3814007,4077400⟩
]

theorem screenA322300Block06528_06560 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06528 screenA322300Boundary06560 screenA322300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6528 screenA322300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06560_06592 : List CellEndpoint := [
  ⟨3813931,4077329⟩,
  ⟨3813856,4077258⟩,
  ⟨3813781,4077187⟩,
  ⟨3813705,4077116⟩,
  ⟨3813630,4077045⟩,
  ⟨3813554,4076975⟩,
  ⟨3813479,4076904⟩,
  ⟨3813404,4076833⟩,
  ⟨3813328,4076762⟩,
  ⟨3813253,4076691⟩,
  ⟨3813178,4076620⟩,
  ⟨3813102,4076550⟩,
  ⟨3813027,4076479⟩,
  ⟨3812952,4076408⟩,
  ⟨3812876,4076337⟩,
  ⟨3812801,4076266⟩,
  ⟨3812726,4076196⟩,
  ⟨3812651,4076125⟩,
  ⟨3812575,4076054⟩,
  ⟨3812500,4075983⟩,
  ⟨3812425,4075913⟩,
  ⟨3812350,4075842⟩,
  ⟨3812275,4075771⟩,
  ⟨3812199,4075701⟩,
  ⟨3812124,4075630⟩,
  ⟨3812049,4075559⟩,
  ⟨3811974,4075489⟩,
  ⟨3811899,4075418⟩,
  ⟨3811824,4075347⟩,
  ⟨3811748,4075277⟩,
  ⟨3811673,4075206⟩,
  ⟨3811598,4075135⟩
]

theorem screenA322300Block06560_06592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06560 screenA322300Boundary06592 screenA322300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6560 screenA322300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06592_06624 : List CellEndpoint := [
  ⟨3811523,4075065⟩,
  ⟨3811448,4074994⟩,
  ⟨3811373,4074924⟩,
  ⟨3811298,4074853⟩,
  ⟨3811223,4074782⟩,
  ⟨3811148,4074712⟩,
  ⟨3811073,4074641⟩,
  ⟨3810998,4074571⟩,
  ⟨3810923,4074500⟩,
  ⟨3810847,4074430⟩,
  ⟨3810772,4074359⟩,
  ⟨3810697,4074289⟩,
  ⟨3810623,4074218⟩,
  ⟨3810548,4074148⟩,
  ⟨3810473,4074077⟩,
  ⟨3810398,4074007⟩,
  ⟨3810323,4073936⟩,
  ⟨3810248,4073866⟩,
  ⟨3810173,4073795⟩,
  ⟨3810098,4073725⟩,
  ⟨3810023,4073655⟩,
  ⟨3809948,4073584⟩,
  ⟨3809873,4073514⟩,
  ⟨3809798,4073443⟩,
  ⟨3809723,4073373⟩,
  ⟨3809649,4073303⟩,
  ⟨3809574,4073232⟩,
  ⟨3809499,4073162⟩,
  ⟨3809424,4073092⟩,
  ⟨3809349,4073021⟩,
  ⟨3809274,4072951⟩,
  ⟨3809200,4072881⟩
]

theorem screenA322300Block06592_06624 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06592 screenA322300Boundary06624 screenA322300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6592 screenA322300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06624_06656 : List CellEndpoint := [
  ⟨3809125,4072810⟩,
  ⟨3809050,4072740⟩,
  ⟨3808975,4072670⟩,
  ⟨3808901,4072599⟩,
  ⟨3808826,4072529⟩,
  ⟨3808751,4072459⟩,
  ⟨3808676,4072389⟩,
  ⟨3808602,4072318⟩,
  ⟨3808527,4072248⟩,
  ⟨3808452,4072178⟩,
  ⟨3808377,4072108⟩,
  ⟨3808303,4072038⟩,
  ⟨3808228,4071967⟩,
  ⟨3808153,4071897⟩,
  ⟨3808079,4071827⟩,
  ⟨3808004,4071757⟩,
  ⟨3807930,4071687⟩,
  ⟨3807855,4071617⟩,
  ⟨3807780,4071547⟩,
  ⟨3807706,4071476⟩,
  ⟨3807631,4071406⟩,
  ⟨3807556,4071336⟩,
  ⟨3807482,4071266⟩,
  ⟨3807407,4071196⟩,
  ⟨3807333,4071126⟩,
  ⟨3807258,4071056⟩,
  ⟨3807184,4070986⟩,
  ⟨3807109,4070916⟩,
  ⟨3807035,4070846⟩,
  ⟨3806960,4070776⟩,
  ⟨3806886,4070706⟩,
  ⟨3806811,4070636⟩
]

theorem screenA322300Block06624_06656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06624 screenA322300Boundary06656 screenA322300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 6624 screenA322300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows06144_06208 : List CellEndpoint := screenA322300Rows06144_06176++screenA322300Rows06176_06208
theorem screenA322300Block06144_06208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary06208 screenA322300Rows06144_06208 :=
  screenA322300Block06144_06176.append screenA322300Block06176_06208

def screenA322300Rows06208_06272 : List CellEndpoint := screenA322300Rows06208_06240++screenA322300Rows06240_06272
theorem screenA322300Block06208_06272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06208 screenA322300Boundary06272 screenA322300Rows06208_06272 :=
  screenA322300Block06208_06240.append screenA322300Block06240_06272

def screenA322300Rows06144_06272 : List CellEndpoint := screenA322300Rows06144_06208++screenA322300Rows06208_06272
theorem screenA322300Block06144_06272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary06272 screenA322300Rows06144_06272 :=
  screenA322300Block06144_06208.append screenA322300Block06208_06272

def screenA322300Rows06272_06336 : List CellEndpoint := screenA322300Rows06272_06304++screenA322300Rows06304_06336
theorem screenA322300Block06272_06336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06272 screenA322300Boundary06336 screenA322300Rows06272_06336 :=
  screenA322300Block06272_06304.append screenA322300Block06304_06336

def screenA322300Rows06336_06400 : List CellEndpoint := screenA322300Rows06336_06368++screenA322300Rows06368_06400
theorem screenA322300Block06336_06400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06336 screenA322300Boundary06400 screenA322300Rows06336_06400 :=
  screenA322300Block06336_06368.append screenA322300Block06368_06400

def screenA322300Rows06272_06400 : List CellEndpoint := screenA322300Rows06272_06336++screenA322300Rows06336_06400
theorem screenA322300Block06272_06400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06272 screenA322300Boundary06400 screenA322300Rows06272_06400 :=
  screenA322300Block06272_06336.append screenA322300Block06336_06400

def screenA322300Rows06144_06400 : List CellEndpoint := screenA322300Rows06144_06272++screenA322300Rows06272_06400
theorem screenA322300Block06144_06400 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary06400 screenA322300Rows06144_06400 :=
  screenA322300Block06144_06272.append screenA322300Block06272_06400

def screenA322300Rows06400_06464 : List CellEndpoint := screenA322300Rows06400_06432++screenA322300Rows06432_06464
theorem screenA322300Block06400_06464 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06400 screenA322300Boundary06464 screenA322300Rows06400_06464 :=
  screenA322300Block06400_06432.append screenA322300Block06432_06464

def screenA322300Rows06464_06528 : List CellEndpoint := screenA322300Rows06464_06496++screenA322300Rows06496_06528
theorem screenA322300Block06464_06528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06464 screenA322300Boundary06528 screenA322300Rows06464_06528 :=
  screenA322300Block06464_06496.append screenA322300Block06496_06528

def screenA322300Rows06400_06528 : List CellEndpoint := screenA322300Rows06400_06464++screenA322300Rows06464_06528
theorem screenA322300Block06400_06528 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06400 screenA322300Boundary06528 screenA322300Rows06400_06528 :=
  screenA322300Block06400_06464.append screenA322300Block06464_06528

def screenA322300Rows06528_06592 : List CellEndpoint := screenA322300Rows06528_06560++screenA322300Rows06560_06592
theorem screenA322300Block06528_06592 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06528 screenA322300Boundary06592 screenA322300Rows06528_06592 :=
  screenA322300Block06528_06560.append screenA322300Block06560_06592

def screenA322300Rows06592_06656 : List CellEndpoint := screenA322300Rows06592_06624++screenA322300Rows06624_06656
theorem screenA322300Block06592_06656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06592 screenA322300Boundary06656 screenA322300Rows06592_06656 :=
  screenA322300Block06592_06624.append screenA322300Block06624_06656

def screenA322300Rows06528_06656 : List CellEndpoint := screenA322300Rows06528_06592++screenA322300Rows06592_06656
theorem screenA322300Block06528_06656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06528 screenA322300Boundary06656 screenA322300Rows06528_06656 :=
  screenA322300Block06528_06592.append screenA322300Block06592_06656

def screenA322300Rows06400_06656 : List CellEndpoint := screenA322300Rows06400_06528++screenA322300Rows06528_06656
theorem screenA322300Block06400_06656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06400 screenA322300Boundary06656 screenA322300Rows06400_06656 :=
  screenA322300Block06400_06528.append screenA322300Block06528_06656

def screenA322300Rows06144_06656 : List CellEndpoint := screenA322300Rows06144_06400++screenA322300Rows06400_06656
theorem screenA322300Block06144_06656 : GridCertificateBlock screenA322300Parameters screenA322300Boundary06144 screenA322300Boundary06656 screenA322300Rows06144_06656 :=
  screenA322300Block06144_06400.append screenA322300Block06400_06656

end V8.RealModel.ScreenGrid
