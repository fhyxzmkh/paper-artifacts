import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows05120_05152 : List CellEndpoint := [
  ⟨3847509,4108896⟩,
  ⟨3847413,4108805⟩,
  ⟨3847317,4108715⟩,
  ⟨3847222,4108625⟩,
  ⟨3847126,4108535⟩,
  ⟨3847030,4108445⟩,
  ⟨3846934,4108354⟩,
  ⟨3846839,4108264⟩,
  ⟨3846743,4108174⟩,
  ⟨3846648,4108084⟩,
  ⟨3846552,4107994⟩,
  ⟨3846456,4107904⟩,
  ⟨3846361,4107814⟩,
  ⟨3846265,4107724⟩,
  ⟨3846170,4107634⟩,
  ⟨3846074,4107544⟩,
  ⟨3845979,4107454⟩,
  ⟨3845883,4107364⟩,
  ⟨3845788,4107274⟩,
  ⟨3845692,4107184⟩,
  ⟨3845597,4107094⟩,
  ⟨3845502,4107004⟩,
  ⟨3845406,4106914⟩,
  ⟨3845311,4106825⟩,
  ⟨3845216,4106735⟩,
  ⟨3845120,4106645⟩,
  ⟨3845025,4106555⟩,
  ⟨3844930,4106465⟩,
  ⟨3844834,4106375⟩,
  ⟨3844739,4106286⟩,
  ⟨3844644,4106196⟩,
  ⟨3844548,4106106⟩
]

theorem screenA230300Block05120_05152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary05152 screenA230300Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5120 screenA230300Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05152_05184 : List CellEndpoint := [
  ⟨3844453,4106016⟩,
  ⟨3844358,4105927⟩,
  ⟨3844263,4105837⟩,
  ⟨3844168,4105747⟩,
  ⟨3844073,4105658⟩,
  ⟨3843977,4105568⟩,
  ⟨3843882,4105478⟩,
  ⟨3843787,4105389⟩,
  ⟨3843692,4105299⟩,
  ⟨3843597,4105210⟩,
  ⟨3843502,4105120⟩,
  ⟨3843407,4105030⟩,
  ⟨3843312,4104941⟩,
  ⟨3843217,4104851⟩,
  ⟨3843122,4104762⟩,
  ⟨3843027,4104672⟩,
  ⟨3842932,4104583⟩,
  ⟨3842837,4104493⟩,
  ⟨3842742,4104404⟩,
  ⟨3842647,4104315⟩,
  ⟨3842552,4104225⟩,
  ⟨3842457,4104136⟩,
  ⟨3842362,4104046⟩,
  ⟨3842268,4103957⟩,
  ⟨3842173,4103868⟩,
  ⟨3842078,4103778⟩,
  ⟨3841983,4103689⟩,
  ⟨3841888,4103600⟩,
  ⟨3841794,4103510⟩,
  ⟨3841699,4103421⟩,
  ⟨3841604,4103332⟩,
  ⟨3841509,4103243⟩
]

theorem screenA230300Block05152_05184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05152 screenA230300Boundary05184 screenA230300Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5152 screenA230300Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05184_05216 : List CellEndpoint := [
  ⟨3841415,4103153⟩,
  ⟨3841320,4103064⟩,
  ⟨3841225,4102975⟩,
  ⟨3841131,4102886⟩,
  ⟨3841036,4102797⟩,
  ⟨3840941,4102707⟩,
  ⟨3840847,4102618⟩,
  ⟨3840752,4102529⟩,
  ⟨3840658,4102440⟩,
  ⟨3840563,4102351⟩,
  ⟨3840468,4102262⟩,
  ⟨3840374,4102173⟩,
  ⟨3840279,4102084⟩,
  ⟨3840185,4101995⟩,
  ⟨3840090,4101906⟩,
  ⟨3839996,4101817⟩,
  ⟨3839901,4101728⟩,
  ⟨3839807,4101639⟩,
  ⟨3839713,4101550⟩,
  ⟨3839618,4101461⟩,
  ⟨3839524,4101372⟩,
  ⟨3839429,4101283⟩,
  ⟨3839335,4101194⟩,
  ⟨3839241,4101105⟩,
  ⟨3839146,4101016⟩,
  ⟨3839052,4100928⟩,
  ⟨3838958,4100839⟩,
  ⟨3838864,4100750⟩,
  ⟨3838769,4100661⟩,
  ⟨3838675,4100572⟩,
  ⟨3838581,4100484⟩,
  ⟨3838487,4100395⟩
]

theorem screenA230300Block05184_05216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05184 screenA230300Boundary05216 screenA230300Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5184 screenA230300Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05216_05248 : List CellEndpoint := [
  ⟨3838392,4100306⟩,
  ⟨3838298,4100217⟩,
  ⟨3838204,4100129⟩,
  ⟨3838110,4100040⟩,
  ⟨3838016,4099951⟩,
  ⟨3837922,4099863⟩,
  ⟨3837828,4099774⟩,
  ⟨3837733,4099685⟩,
  ⟨3837639,4099597⟩,
  ⟨3837545,4099508⟩,
  ⟨3837451,4099420⟩,
  ⟨3837357,4099331⟩,
  ⟨3837263,4099242⟩,
  ⟨3837169,4099154⟩,
  ⟨3837075,4099065⟩,
  ⟨3836981,4098977⟩,
  ⟨3836887,4098888⟩,
  ⟨3836794,4098800⟩,
  ⟨3836700,4098711⟩,
  ⟨3836606,4098623⟩,
  ⟨3836512,4098535⟩,
  ⟨3836418,4098446⟩,
  ⟨3836324,4098358⟩,
  ⟨3836230,4098269⟩,
  ⟨3836136,4098181⟩,
  ⟨3836043,4098093⟩,
  ⟨3835949,4098004⟩,
  ⟨3835855,4097916⟩,
  ⟨3835761,4097828⟩,
  ⟨3835668,4097739⟩,
  ⟨3835574,4097651⟩,
  ⟨3835480,4097563⟩
]

theorem screenA230300Block05216_05248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05216 screenA230300Boundary05248 screenA230300Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5216 screenA230300Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05248_05280 : List CellEndpoint := [
  ⟨3835387,4097475⟩,
  ⟨3835293,4097386⟩,
  ⟨3835199,4097298⟩,
  ⟨3835106,4097210⟩,
  ⟨3835012,4097122⟩,
  ⟨3834918,4097033⟩,
  ⟨3834825,4096945⟩,
  ⟨3834731,4096857⟩,
  ⟨3834638,4096769⟩,
  ⟨3834544,4096681⟩,
  ⟨3834451,4096593⟩,
  ⟨3834357,4096505⟩,
  ⟨3834264,4096417⟩,
  ⟨3834170,4096329⟩,
  ⟨3834077,4096241⟩,
  ⟨3833983,4096153⟩,
  ⟨3833890,4096065⟩,
  ⟨3833796,4095977⟩,
  ⟨3833703,4095889⟩,
  ⟨3833609,4095801⟩,
  ⟨3833516,4095713⟩,
  ⟨3833423,4095625⟩,
  ⟨3833329,4095537⟩,
  ⟨3833236,4095449⟩,
  ⟨3833143,4095361⟩,
  ⟨3833049,4095273⟩,
  ⟨3832956,4095185⟩,
  ⟨3832863,4095097⟩,
  ⟨3832770,4095010⟩,
  ⟨3832676,4094922⟩,
  ⟨3832583,4094834⟩,
  ⟨3832490,4094746⟩
]

theorem screenA230300Block05248_05280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05248 screenA230300Boundary05280 screenA230300Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5248 screenA230300Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05280_05312 : List CellEndpoint := [
  ⟨3832397,4094658⟩,
  ⟨3832304,4094571⟩,
  ⟨3832210,4094483⟩,
  ⟨3832117,4094395⟩,
  ⟨3832024,4094307⟩,
  ⟨3831931,4094220⟩,
  ⟨3831838,4094132⟩,
  ⟨3831745,4094044⟩,
  ⟨3831652,4093957⟩,
  ⟨3831559,4093869⟩,
  ⟨3831466,4093781⟩,
  ⟨3831373,4093694⟩,
  ⟨3831280,4093606⟩,
  ⟨3831187,4093519⟩,
  ⟨3831094,4093431⟩,
  ⟨3831001,4093344⟩,
  ⟨3830908,4093256⟩,
  ⟨3830815,4093169⟩,
  ⟨3830722,4093081⟩,
  ⟨3830629,4092994⟩,
  ⟨3830536,4092906⟩,
  ⟨3830443,4092819⟩,
  ⟨3830351,4092731⟩,
  ⟨3830258,4092644⟩,
  ⟨3830165,4092556⟩,
  ⟨3830072,4092469⟩,
  ⟨3829979,4092382⟩,
  ⟨3829887,4092294⟩,
  ⟨3829794,4092207⟩,
  ⟨3829701,4092119⟩,
  ⟨3829608,4092032⟩,
  ⟨3829516,4091945⟩
]

theorem screenA230300Block05280_05312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05280 screenA230300Boundary05312 screenA230300Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5280 screenA230300Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05312_05344 : List CellEndpoint := [
  ⟨3829423,4091858⟩,
  ⟨3829330,4091770⟩,
  ⟨3829238,4091683⟩,
  ⟨3829145,4091596⟩,
  ⟨3829052,4091508⟩,
  ⟨3828960,4091421⟩,
  ⟨3828867,4091334⟩,
  ⟨3828775,4091247⟩,
  ⟨3828682,4091160⟩,
  ⟨3828589,4091072⟩,
  ⟨3828497,4090985⟩,
  ⟨3828404,4090898⟩,
  ⟨3828312,4090811⟩,
  ⟨3828219,4090724⟩,
  ⟨3828127,4090637⟩,
  ⟨3828034,4090550⟩,
  ⟨3827942,4090463⟩,
  ⟨3827850,4090376⟩,
  ⟨3827757,4090289⟩,
  ⟨3827665,4090202⟩,
  ⟨3827572,4090115⟩,
  ⟨3827480,4090028⟩,
  ⟨3827388,4089941⟩,
  ⟨3827295,4089854⟩,
  ⟨3827203,4089767⟩,
  ⟨3827111,4089680⟩,
  ⟨3827018,4089593⟩,
  ⟨3826926,4089506⟩,
  ⟨3826834,4089419⟩,
  ⟨3826742,4089332⟩,
  ⟨3826649,4089245⟩,
  ⟨3826557,4089159⟩
]

theorem screenA230300Block05312_05344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05312 screenA230300Boundary05344 screenA230300Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5312 screenA230300Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05344_05376 : List CellEndpoint := [
  ⟨3826465,4089072⟩,
  ⟨3826373,4088985⟩,
  ⟨3826281,4088898⟩,
  ⟨3826188,4088811⟩,
  ⟨3826096,4088725⟩,
  ⟨3826004,4088638⟩,
  ⟨3825912,4088551⟩,
  ⟨3825820,4088464⟩,
  ⟨3825728,4088378⟩,
  ⟨3825636,4088291⟩,
  ⟨3825544,4088204⟩,
  ⟨3825452,4088118⟩,
  ⟨3825360,4088031⟩,
  ⟨3825268,4087944⟩,
  ⟨3825176,4087858⟩,
  ⟨3825084,4087771⟩,
  ⟨3824992,4087684⟩,
  ⟨3824900,4087598⟩,
  ⟨3824808,4087511⟩,
  ⟨3824716,4087425⟩,
  ⟨3824624,4087338⟩,
  ⟨3824532,4087252⟩,
  ⟨3824440,4087165⟩,
  ⟨3824348,4087079⟩,
  ⟨3824257,4086992⟩,
  ⟨3824165,4086906⟩,
  ⟨3824073,4086819⟩,
  ⟨3823981,4086733⟩,
  ⟨3823889,4086646⟩,
  ⟨3823798,4086560⟩,
  ⟨3823706,4086474⟩,
  ⟨3823614,4086387⟩
]

theorem screenA230300Block05344_05376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05344 screenA230300Boundary05376 screenA230300Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5344 screenA230300Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05376_05408 : List CellEndpoint := [
  ⟨3823522,4086301⟩,
  ⟨3823431,4086215⟩,
  ⟨3823339,4086128⟩,
  ⟨3823247,4086042⟩,
  ⟨3823156,4085956⟩,
  ⟨3823064,4085869⟩,
  ⟨3822972,4085783⟩,
  ⟨3822881,4085697⟩,
  ⟨3822789,4085610⟩,
  ⟨3822698,4085524⟩,
  ⟨3822606,4085438⟩,
  ⟨3822515,4085352⟩,
  ⟨3822423,4085266⟩,
  ⟨3822331,4085179⟩,
  ⟨3822240,4085093⟩,
  ⟨3822148,4085007⟩,
  ⟨3822057,4084921⟩,
  ⟨3821966,4084835⟩,
  ⟨3821874,4084749⟩,
  ⟨3821783,4084663⟩,
  ⟨3821691,4084577⟩,
  ⟨3821600,4084491⟩,
  ⟨3821508,4084404⟩,
  ⟨3821417,4084318⟩,
  ⟨3821326,4084232⟩,
  ⟨3821234,4084146⟩,
  ⟨3821143,4084060⟩,
  ⟨3821052,4083974⟩,
  ⟨3820960,4083888⟩,
  ⟨3820869,4083803⟩,
  ⟨3820778,4083717⟩,
  ⟨3820687,4083631⟩
]

theorem screenA230300Block05376_05408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05376 screenA230300Boundary05408 screenA230300Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5376 screenA230300Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05408_05440 : List CellEndpoint := [
  ⟨3820595,4083545⟩,
  ⟨3820504,4083459⟩,
  ⟨3820413,4083373⟩,
  ⟨3820322,4083287⟩,
  ⟨3820231,4083201⟩,
  ⟨3820139,4083115⟩,
  ⟨3820048,4083030⟩,
  ⟨3819957,4082944⟩,
  ⟨3819866,4082858⟩,
  ⟨3819775,4082772⟩,
  ⟨3819684,4082686⟩,
  ⟨3819593,4082601⟩,
  ⟨3819502,4082515⟩,
  ⟨3819411,4082429⟩,
  ⟨3819320,4082344⟩,
  ⟨3819229,4082258⟩,
  ⟨3819138,4082172⟩,
  ⟨3819047,4082087⟩,
  ⟨3818956,4082001⟩,
  ⟨3818865,4081915⟩,
  ⟨3818774,4081830⟩,
  ⟨3818683,4081744⟩,
  ⟨3818592,4081658⟩,
  ⟨3818501,4081573⟩,
  ⟨3818410,4081487⟩,
  ⟨3818319,4081402⟩,
  ⟨3818228,4081316⟩,
  ⟨3818137,4081231⟩,
  ⟨3818047,4081145⟩,
  ⟨3817956,4081060⟩,
  ⟨3817865,4080974⟩,
  ⟨3817774,4080889⟩
]

theorem screenA230300Block05408_05440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05408 screenA230300Boundary05440 screenA230300Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5408 screenA230300Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05440_05472 : List CellEndpoint := [
  ⟨3817683,4080803⟩,
  ⟨3817593,4080718⟩,
  ⟨3817502,4080632⟩,
  ⟨3817411,4080547⟩,
  ⟨3817321,4080462⟩,
  ⟨3817230,4080376⟩,
  ⟨3817139,4080291⟩,
  ⟨3817048,4080205⟩,
  ⟨3816958,4080120⟩,
  ⟨3816867,4080035⟩,
  ⟨3816777,4079950⟩,
  ⟨3816686,4079864⟩,
  ⟨3816595,4079779⟩,
  ⟨3816505,4079694⟩,
  ⟨3816414,4079608⟩,
  ⟨3816324,4079523⟩,
  ⟨3816233,4079438⟩,
  ⟨3816143,4079353⟩,
  ⟨3816052,4079268⟩,
  ⟨3815962,4079182⟩,
  ⟨3815871,4079097⟩,
  ⟨3815781,4079012⟩,
  ⟨3815690,4078927⟩,
  ⟨3815600,4078842⟩,
  ⟨3815509,4078757⟩,
  ⟨3815419,4078672⟩,
  ⟨3815329,4078586⟩,
  ⟨3815238,4078501⟩,
  ⟨3815148,4078416⟩,
  ⟨3815058,4078331⟩,
  ⟨3814967,4078246⟩,
  ⟨3814877,4078161⟩
]

theorem screenA230300Block05440_05472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05440 screenA230300Boundary05472 screenA230300Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5440 screenA230300Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05472_05504 : List CellEndpoint := [
  ⟨3814787,4078076⟩,
  ⟨3814696,4077991⟩,
  ⟨3814606,4077906⟩,
  ⟨3814516,4077821⟩,
  ⟨3814426,4077736⟩,
  ⟨3814335,4077651⟩,
  ⟨3814245,4077566⟩,
  ⟨3814155,4077482⟩,
  ⟨3814065,4077397⟩,
  ⟨3813975,4077312⟩,
  ⟨3813884,4077227⟩,
  ⟨3813794,4077142⟩,
  ⟨3813704,4077057⟩,
  ⟨3813614,4076972⟩,
  ⟨3813524,4076888⟩,
  ⟨3813434,4076803⟩,
  ⟨3813344,4076718⟩,
  ⟨3813254,4076633⟩,
  ⟨3813164,4076548⟩,
  ⟨3813074,4076464⟩,
  ⟨3812984,4076379⟩,
  ⟨3812894,4076294⟩,
  ⟨3812804,4076210⟩,
  ⟨3812714,4076125⟩,
  ⟨3812624,4076040⟩,
  ⟨3812534,4075956⟩,
  ⟨3812444,4075871⟩,
  ⟨3812354,4075786⟩,
  ⟨3812264,4075702⟩,
  ⟨3812174,4075617⟩,
  ⟨3812084,4075533⟩,
  ⟨3811994,4075448⟩
]

theorem screenA230300Block05472_05504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05472 screenA230300Boundary05504 screenA230300Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5472 screenA230300Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05504_05536 : List CellEndpoint := [
  ⟨3811905,4075363⟩,
  ⟨3811815,4075279⟩,
  ⟨3811725,4075194⟩,
  ⟨3811635,4075110⟩,
  ⟨3811545,4075025⟩,
  ⟨3811456,4074941⟩,
  ⟨3811366,4074856⟩,
  ⟨3811276,4074772⟩,
  ⟨3811186,4074687⟩,
  ⟨3811097,4074603⟩,
  ⟨3811007,4074519⟩,
  ⟨3810917,4074434⟩,
  ⟨3810828,4074350⟩,
  ⟨3810738,4074265⟩,
  ⟨3810648,4074181⟩,
  ⟨3810559,4074097⟩,
  ⟨3810469,4074012⟩,
  ⟨3810380,4073928⟩,
  ⟨3810290,4073844⟩,
  ⟨3810200,4073759⟩,
  ⟨3810111,4073675⟩,
  ⟨3810021,4073591⟩,
  ⟨3809932,4073507⟩,
  ⟨3809842,4073422⟩,
  ⟨3809753,4073338⟩,
  ⟨3809663,4073254⟩,
  ⟨3809574,4073170⟩,
  ⟨3809484,4073085⟩,
  ⟨3809395,4073001⟩,
  ⟨3809306,4072917⟩,
  ⟨3809216,4072833⟩,
  ⟨3809127,4072749⟩
]

theorem screenA230300Block05504_05536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05504 screenA230300Boundary05536 screenA230300Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5504 screenA230300Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05536_05568 : List CellEndpoint := [
  ⟨3809037,4072665⟩,
  ⟨3808948,4072581⟩,
  ⟨3808859,4072496⟩,
  ⟨3808769,4072412⟩,
  ⟨3808680,4072328⟩,
  ⟨3808591,4072244⟩,
  ⟨3808501,4072160⟩,
  ⟨3808412,4072076⟩,
  ⟨3808323,4071992⟩,
  ⟨3808234,4071908⟩,
  ⟨3808144,4071824⟩,
  ⟨3808055,4071740⟩,
  ⟨3807966,4071656⟩,
  ⟨3807877,4071572⟩,
  ⟨3807787,4071488⟩,
  ⟨3807698,4071404⟩,
  ⟨3807609,4071321⟩,
  ⟨3807520,4071237⟩,
  ⟨3807431,4071153⟩,
  ⟨3807342,4071069⟩,
  ⟨3807253,4070985⟩,
  ⟨3807164,4070901⟩,
  ⟨3807074,4070817⟩,
  ⟨3806985,4070734⟩,
  ⟨3806896,4070650⟩,
  ⟨3806807,4070566⟩,
  ⟨3806718,4070482⟩,
  ⟨3806629,4070398⟩,
  ⟨3806540,4070315⟩,
  ⟨3806451,4070231⟩,
  ⟨3806362,4070147⟩,
  ⟨3806273,4070064⟩
]

theorem screenA230300Block05536_05568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05536 screenA230300Boundary05568 screenA230300Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5536 screenA230300Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05568_05600 : List CellEndpoint := [
  ⟨3806185,4069980⟩,
  ⟨3806096,4069896⟩,
  ⟨3806007,4069813⟩,
  ⟨3805918,4069729⟩,
  ⟨3805829,4069645⟩,
  ⟨3805740,4069562⟩,
  ⟨3805651,4069478⟩,
  ⟨3805562,4069394⟩,
  ⟨3805474,4069311⟩,
  ⟨3805385,4069227⟩,
  ⟨3805296,4069144⟩,
  ⟨3805207,4069060⟩,
  ⟨3805118,4068977⟩,
  ⟨3805030,4068893⟩,
  ⟨3804941,4068810⟩,
  ⟨3804852,4068726⟩,
  ⟨3804764,4068643⟩,
  ⟨3804675,4068559⟩,
  ⟨3804586,4068476⟩,
  ⟨3804498,4068392⟩,
  ⟨3804409,4068309⟩,
  ⟨3804320,4068226⟩,
  ⟨3804232,4068142⟩,
  ⟨3804143,4068059⟩,
  ⟨3804054,4067975⟩,
  ⟨3803966,4067892⟩,
  ⟨3803877,4067809⟩,
  ⟨3803789,4067725⟩,
  ⟨3803700,4067642⟩,
  ⟨3803612,4067559⟩,
  ⟨3803523,4067475⟩,
  ⟨3803435,4067392⟩
]

theorem screenA230300Block05568_05600 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05568 screenA230300Boundary05600 screenA230300Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5568 screenA230300Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05600_05632 : List CellEndpoint := [
  ⟨3803346,4067309⟩,
  ⟨3803258,4067226⟩,
  ⟨3803169,4067142⟩,
  ⟨3803081,4067059⟩,
  ⟨3802992,4066976⟩,
  ⟨3802904,4066893⟩,
  ⟨3802816,4066810⟩,
  ⟨3802727,4066726⟩,
  ⟨3802639,4066643⟩,
  ⟨3802551,4066560⟩,
  ⟨3802462,4066477⟩,
  ⟨3802374,4066394⟩,
  ⟨3802286,4066311⟩,
  ⟨3802197,4066228⟩,
  ⟨3802109,4066145⟩,
  ⟨3802021,4066062⟩,
  ⟨3801932,4065979⟩,
  ⟨3801844,4065896⟩,
  ⟨3801756,4065813⟩,
  ⟨3801668,4065730⟩,
  ⟨3801579,4065647⟩,
  ⟨3801491,4065564⟩,
  ⟨3801403,4065481⟩,
  ⟨3801315,4065398⟩,
  ⟨3801227,4065315⟩,
  ⟨3801139,4065232⟩,
  ⟨3801051,4065149⟩,
  ⟨3800962,4065066⟩,
  ⟨3800874,4064983⟩,
  ⟨3800786,4064900⟩,
  ⟨3800698,4064817⟩,
  ⟨3800610,4064734⟩
]

theorem screenA230300Block05600_05632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05600 screenA230300Boundary05632 screenA230300Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5600 screenA230300Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05120_05184 : List CellEndpoint := screenA230300Rows05120_05152++screenA230300Rows05152_05184
theorem screenA230300Block05120_05184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary05184 screenA230300Rows05120_05184 :=
  screenA230300Block05120_05152.append screenA230300Block05152_05184

def screenA230300Rows05184_05248 : List CellEndpoint := screenA230300Rows05184_05216++screenA230300Rows05216_05248
theorem screenA230300Block05184_05248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05184 screenA230300Boundary05248 screenA230300Rows05184_05248 :=
  screenA230300Block05184_05216.append screenA230300Block05216_05248

def screenA230300Rows05120_05248 : List CellEndpoint := screenA230300Rows05120_05184++screenA230300Rows05184_05248
theorem screenA230300Block05120_05248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary05248 screenA230300Rows05120_05248 :=
  screenA230300Block05120_05184.append screenA230300Block05184_05248

def screenA230300Rows05248_05312 : List CellEndpoint := screenA230300Rows05248_05280++screenA230300Rows05280_05312
theorem screenA230300Block05248_05312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05248 screenA230300Boundary05312 screenA230300Rows05248_05312 :=
  screenA230300Block05248_05280.append screenA230300Block05280_05312

def screenA230300Rows05312_05376 : List CellEndpoint := screenA230300Rows05312_05344++screenA230300Rows05344_05376
theorem screenA230300Block05312_05376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05312 screenA230300Boundary05376 screenA230300Rows05312_05376 :=
  screenA230300Block05312_05344.append screenA230300Block05344_05376

def screenA230300Rows05248_05376 : List CellEndpoint := screenA230300Rows05248_05312++screenA230300Rows05312_05376
theorem screenA230300Block05248_05376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05248 screenA230300Boundary05376 screenA230300Rows05248_05376 :=
  screenA230300Block05248_05312.append screenA230300Block05312_05376

def screenA230300Rows05120_05376 : List CellEndpoint := screenA230300Rows05120_05248++screenA230300Rows05248_05376
theorem screenA230300Block05120_05376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary05376 screenA230300Rows05120_05376 :=
  screenA230300Block05120_05248.append screenA230300Block05248_05376

def screenA230300Rows05376_05440 : List CellEndpoint := screenA230300Rows05376_05408++screenA230300Rows05408_05440
theorem screenA230300Block05376_05440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05376 screenA230300Boundary05440 screenA230300Rows05376_05440 :=
  screenA230300Block05376_05408.append screenA230300Block05408_05440

def screenA230300Rows05440_05504 : List CellEndpoint := screenA230300Rows05440_05472++screenA230300Rows05472_05504
theorem screenA230300Block05440_05504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05440 screenA230300Boundary05504 screenA230300Rows05440_05504 :=
  screenA230300Block05440_05472.append screenA230300Block05472_05504

def screenA230300Rows05376_05504 : List CellEndpoint := screenA230300Rows05376_05440++screenA230300Rows05440_05504
theorem screenA230300Block05376_05504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05376 screenA230300Boundary05504 screenA230300Rows05376_05504 :=
  screenA230300Block05376_05440.append screenA230300Block05440_05504

def screenA230300Rows05504_05568 : List CellEndpoint := screenA230300Rows05504_05536++screenA230300Rows05536_05568
theorem screenA230300Block05504_05568 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05504 screenA230300Boundary05568 screenA230300Rows05504_05568 :=
  screenA230300Block05504_05536.append screenA230300Block05536_05568

def screenA230300Rows05568_05632 : List CellEndpoint := screenA230300Rows05568_05600++screenA230300Rows05600_05632
theorem screenA230300Block05568_05632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05568 screenA230300Boundary05632 screenA230300Rows05568_05632 :=
  screenA230300Block05568_05600.append screenA230300Block05600_05632

def screenA230300Rows05504_05632 : List CellEndpoint := screenA230300Rows05504_05568++screenA230300Rows05568_05632
theorem screenA230300Block05504_05632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05504 screenA230300Boundary05632 screenA230300Rows05504_05632 :=
  screenA230300Block05504_05568.append screenA230300Block05568_05632

def screenA230300Rows05376_05632 : List CellEndpoint := screenA230300Rows05376_05504++screenA230300Rows05504_05632
theorem screenA230300Block05376_05632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05376 screenA230300Boundary05632 screenA230300Rows05376_05632 :=
  screenA230300Block05376_05504.append screenA230300Block05504_05632

def screenA230300Rows05120_05632 : List CellEndpoint := screenA230300Rows05120_05376++screenA230300Rows05376_05632
theorem screenA230300Block05120_05632 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05120 screenA230300Boundary05632 screenA230300Rows05120_05632 :=
  screenA230300Block05120_05376.append screenA230300Block05376_05632

end V8.RealModel.ScreenGrid
