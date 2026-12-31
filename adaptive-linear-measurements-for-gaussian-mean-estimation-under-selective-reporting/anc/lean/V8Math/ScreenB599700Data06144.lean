import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows06144_06176 : List CellEndpoint := [
  ⟨4003962,4256622⟩,
  ⟨4003885,4256549⟩,
  ⟨4003808,4256477⟩,
  ⟨4003731,4256404⟩,
  ⟨4003654,4256331⟩,
  ⟨4003577,4256258⟩,
  ⟨4003500,4256185⟩,
  ⟨4003423,4256113⟩,
  ⟨4003346,4256040⟩,
  ⟨4003269,4255967⟩,
  ⟨4003193,4255895⟩,
  ⟨4003116,4255822⟩,
  ⟨4003039,4255749⟩,
  ⟨4002962,4255677⟩,
  ⟨4002885,4255604⟩,
  ⟨4002808,4255531⟩,
  ⟨4002731,4255459⟩,
  ⟨4002655,4255386⟩,
  ⟨4002578,4255313⟩,
  ⟨4002501,4255241⟩,
  ⟨4002424,4255168⟩,
  ⟨4002347,4255095⟩,
  ⟨4002271,4255023⟩,
  ⟨4002194,4254950⟩,
  ⟨4002117,4254878⟩,
  ⟨4002040,4254805⟩,
  ⟨4001964,4254733⟩,
  ⟨4001887,4254660⟩,
  ⟨4001810,4254588⟩,
  ⟨4001734,4254515⟩,
  ⟨4001657,4254443⟩,
  ⟨4001580,4254370⟩
]

theorem screenB599700Block06144_06176 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary06176 screenB599700Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6144 screenB599700Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06176_06208 : List CellEndpoint := [
  ⟨4001504,4254298⟩,
  ⟨4001427,4254225⟩,
  ⟨4001350,4254153⟩,
  ⟨4001274,4254080⟩,
  ⟨4001197,4254008⟩,
  ⟨4001121,4253935⟩,
  ⟨4001044,4253863⟩,
  ⟨4000967,4253791⟩,
  ⟨4000891,4253718⟩,
  ⟨4000814,4253646⟩,
  ⟨4000738,4253574⟩,
  ⟨4000661,4253501⟩,
  ⟨4000585,4253429⟩,
  ⟨4000508,4253356⟩,
  ⟨4000432,4253284⟩,
  ⟨4000355,4253212⟩,
  ⟨4000279,4253140⟩,
  ⟨4000202,4253067⟩,
  ⟨4000126,4252995⟩,
  ⟨4000049,4252923⟩,
  ⟨3999973,4252850⟩,
  ⟨3999897,4252778⟩,
  ⟨3999820,4252706⟩,
  ⟨3999744,4252634⟩,
  ⟨3999667,4252561⟩,
  ⟨3999591,4252489⟩,
  ⟨3999515,4252417⟩,
  ⟨3999438,4252345⟩,
  ⟨3999362,4252273⟩,
  ⟨3999286,4252201⟩,
  ⟨3999209,4252128⟩,
  ⟨3999133,4252056⟩
]

theorem screenB599700Block06176_06208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06176 screenB599700Boundary06208 screenB599700Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6176 screenB599700Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06208_06240 : List CellEndpoint := [
  ⟨3999057,4251984⟩,
  ⟨3998980,4251912⟩,
  ⟨3998904,4251840⟩,
  ⟨3998828,4251768⟩,
  ⟨3998752,4251696⟩,
  ⟨3998675,4251624⟩,
  ⟨3998599,4251551⟩,
  ⟨3998523,4251479⟩,
  ⟨3998447,4251407⟩,
  ⟨3998371,4251335⟩,
  ⟨3998294,4251263⟩,
  ⟨3998218,4251191⟩,
  ⟨3998142,4251119⟩,
  ⟨3998066,4251047⟩,
  ⟨3997990,4250975⟩,
  ⟨3997914,4250903⟩,
  ⟨3997837,4250831⟩,
  ⟨3997761,4250759⟩,
  ⟨3997685,4250687⟩,
  ⟨3997609,4250615⟩,
  ⟨3997533,4250544⟩,
  ⟨3997457,4250472⟩,
  ⟨3997381,4250400⟩,
  ⟨3997305,4250328⟩,
  ⟨3997229,4250256⟩,
  ⟨3997153,4250184⟩,
  ⟨3997077,4250112⟩,
  ⟨3997001,4250040⟩,
  ⟨3996925,4249969⟩,
  ⟨3996849,4249897⟩,
  ⟨3996773,4249825⟩,
  ⟨3996697,4249753⟩
]

theorem screenB599700Block06208_06240 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06208 screenB599700Boundary06240 screenB599700Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6208 screenB599700Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06240_06272 : List CellEndpoint := [
  ⟨3996621,4249681⟩,
  ⟨3996545,4249609⟩,
  ⟨3996469,4249538⟩,
  ⟨3996393,4249466⟩,
  ⟨3996317,4249394⟩,
  ⟨3996241,4249322⟩,
  ⟨3996165,4249251⟩,
  ⟨3996090,4249179⟩,
  ⟨3996014,4249107⟩,
  ⟨3995938,4249035⟩,
  ⟨3995862,4248964⟩,
  ⟨3995786,4248892⟩,
  ⟨3995710,4248820⟩,
  ⟨3995635,4248749⟩,
  ⟨3995559,4248677⟩,
  ⟨3995483,4248605⟩,
  ⟨3995407,4248534⟩,
  ⟨3995331,4248462⟩,
  ⟨3995256,4248391⟩,
  ⟨3995180,4248319⟩,
  ⟨3995104,4248247⟩,
  ⟨3995028,4248176⟩,
  ⟨3994953,4248104⟩,
  ⟨3994877,4248033⟩,
  ⟨3994801,4247961⟩,
  ⟨3994726,4247890⟩,
  ⟨3994650,4247818⟩,
  ⟨3994574,4247747⟩,
  ⟨3994499,4247675⟩,
  ⟨3994423,4247603⟩,
  ⟨3994347,4247532⟩,
  ⟨3994272,4247461⟩
]

theorem screenB599700Block06240_06272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06240 screenB599700Boundary06272 screenB599700Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6240 screenB599700Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06272_06304 : List CellEndpoint := [
  ⟨3994196,4247389⟩,
  ⟨3994121,4247318⟩,
  ⟨3994045,4247246⟩,
  ⟨3993970,4247175⟩,
  ⟨3993894,4247103⟩,
  ⟨3993818,4247032⟩,
  ⟨3993743,4246960⟩,
  ⟨3993667,4246889⟩,
  ⟨3993592,4246818⟩,
  ⟨3993516,4246746⟩,
  ⟨3993441,4246675⟩,
  ⟨3993365,4246604⟩,
  ⟨3993290,4246532⟩,
  ⟨3993214,4246461⟩,
  ⟨3993139,4246390⟩,
  ⟨3993063,4246318⟩,
  ⟨3992988,4246247⟩,
  ⟨3992913,4246176⟩,
  ⟨3992837,4246104⟩,
  ⟨3992762,4246033⟩,
  ⟨3992686,4245962⟩,
  ⟨3992611,4245891⟩,
  ⟨3992536,4245819⟩,
  ⟨3992460,4245748⟩,
  ⟨3992385,4245677⟩,
  ⟨3992310,4245606⟩,
  ⟨3992234,4245534⟩,
  ⟨3992159,4245463⟩,
  ⟨3992084,4245392⟩,
  ⟨3992008,4245321⟩,
  ⟨3991933,4245250⟩,
  ⟨3991858,4245179⟩
]

theorem screenB599700Block06272_06304 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06272 screenB599700Boundary06304 screenB599700Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6272 screenB599700Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06304_06336 : List CellEndpoint := [
  ⟨3991782,4245107⟩,
  ⟨3991707,4245036⟩,
  ⟨3991632,4244965⟩,
  ⟨3991557,4244894⟩,
  ⟨3991482,4244823⟩,
  ⟨3991406,4244752⟩,
  ⟨3991331,4244681⟩,
  ⟨3991256,4244610⟩,
  ⟨3991181,4244539⟩,
  ⟨3991106,4244468⟩,
  ⟨3991030,4244397⟩,
  ⟨3990955,4244326⟩,
  ⟨3990880,4244254⟩,
  ⟨3990805,4244183⟩,
  ⟨3990730,4244112⟩,
  ⟨3990655,4244041⟩,
  ⟨3990580,4243971⟩,
  ⟨3990505,4243900⟩,
  ⟨3990430,4243829⟩,
  ⟨3990354,4243758⟩,
  ⟨3990279,4243687⟩,
  ⟨3990204,4243616⟩,
  ⟨3990129,4243545⟩,
  ⟨3990054,4243474⟩,
  ⟨3989979,4243403⟩,
  ⟨3989904,4243332⟩,
  ⟨3989829,4243261⟩,
  ⟨3989754,4243190⟩,
  ⟨3989679,4243120⟩,
  ⟨3989604,4243049⟩,
  ⟨3989529,4242978⟩,
  ⟨3989454,4242907⟩
]

theorem screenB599700Block06304_06336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06304 screenB599700Boundary06336 screenB599700Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6304 screenB599700Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06336_06368 : List CellEndpoint := [
  ⟨3989380,4242836⟩,
  ⟨3989305,4242765⟩,
  ⟨3989230,4242695⟩,
  ⟨3989155,4242624⟩,
  ⟨3989080,4242553⟩,
  ⟨3989005,4242482⟩,
  ⟨3988930,4242412⟩,
  ⟨3988855,4242341⟩,
  ⟨3988780,4242270⟩,
  ⟨3988706,4242199⟩,
  ⟨3988631,4242129⟩,
  ⟨3988556,4242058⟩,
  ⟨3988481,4241987⟩,
  ⟨3988406,4241916⟩,
  ⟨3988332,4241846⟩,
  ⟨3988257,4241775⟩,
  ⟨3988182,4241704⟩,
  ⟨3988107,4241634⟩,
  ⟨3988033,4241563⟩,
  ⟨3987958,4241493⟩,
  ⟨3987883,4241422⟩,
  ⟨3987808,4241351⟩,
  ⟨3987734,4241281⟩,
  ⟨3987659,4241210⟩,
  ⟨3987584,4241140⟩,
  ⟨3987510,4241069⟩,
  ⟨3987435,4240998⟩,
  ⟨3987360,4240928⟩,
  ⟨3987286,4240857⟩,
  ⟨3987211,4240787⟩,
  ⟨3987137,4240716⟩,
  ⟨3987062,4240646⟩
]

theorem screenB599700Block06336_06368 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06336 screenB599700Boundary06368 screenB599700Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6336 screenB599700Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06368_06400 : List CellEndpoint := [
  ⟨3986987,4240575⟩,
  ⟨3986913,4240505⟩,
  ⟨3986838,4240434⟩,
  ⟨3986764,4240364⟩,
  ⟨3986689,4240293⟩,
  ⟨3986614,4240223⟩,
  ⟨3986540,4240153⟩,
  ⟨3986465,4240082⟩,
  ⟨3986391,4240012⟩,
  ⟨3986316,4239941⟩,
  ⟨3986242,4239871⟩,
  ⟨3986167,4239801⟩,
  ⟨3986093,4239730⟩,
  ⟨3986019,4239660⟩,
  ⟨3985944,4239589⟩,
  ⟨3985870,4239519⟩,
  ⟨3985795,4239449⟩,
  ⟨3985721,4239378⟩,
  ⟨3985646,4239308⟩,
  ⟨3985572,4239238⟩,
  ⟨3985498,4239168⟩,
  ⟨3985423,4239097⟩,
  ⟨3985349,4239027⟩,
  ⟨3985275,4238957⟩,
  ⟨3985200,4238886⟩,
  ⟨3985126,4238816⟩,
  ⟨3985052,4238746⟩,
  ⟨3984977,4238676⟩,
  ⟨3984903,4238606⟩,
  ⟨3984829,4238535⟩,
  ⟨3984754,4238465⟩,
  ⟨3984680,4238395⟩
]

theorem screenB599700Block06368_06400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06368 screenB599700Boundary06400 screenB599700Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6368 screenB599700Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06400_06432 : List CellEndpoint := [
  ⟨3984606,4238325⟩,
  ⟨3984532,4238255⟩,
  ⟨3984457,4238184⟩,
  ⟨3984383,4238114⟩,
  ⟨3984309,4238044⟩,
  ⟨3984235,4237974⟩,
  ⟨3984160,4237904⟩,
  ⟨3984086,4237834⟩,
  ⟨3984012,4237764⟩,
  ⟨3983938,4237694⟩,
  ⟨3983864,4237624⟩,
  ⟨3983790,4237553⟩,
  ⟨3983715,4237483⟩,
  ⟨3983641,4237413⟩,
  ⟨3983567,4237343⟩,
  ⟨3983493,4237273⟩,
  ⟨3983419,4237203⟩,
  ⟨3983345,4237133⟩,
  ⟨3983271,4237063⟩,
  ⟨3983197,4236993⟩,
  ⟨3983123,4236923⟩,
  ⟨3983049,4236853⟩,
  ⟨3982975,4236783⟩,
  ⟨3982901,4236713⟩,
  ⟨3982827,4236643⟩,
  ⟨3982753,4236574⟩,
  ⟨3982679,4236504⟩,
  ⟨3982605,4236434⟩,
  ⟨3982531,4236364⟩,
  ⟨3982457,4236294⟩,
  ⟨3982383,4236224⟩,
  ⟨3982309,4236154⟩
]

theorem screenB599700Block06400_06432 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06400 screenB599700Boundary06432 screenB599700Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6400 screenB599700Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06432_06464 : List CellEndpoint := [
  ⟨3982235,4236084⟩,
  ⟨3982161,4236014⟩,
  ⟨3982087,4235945⟩,
  ⟨3982013,4235875⟩,
  ⟨3981939,4235805⟩,
  ⟨3981865,4235735⟩,
  ⟨3981791,4235665⟩,
  ⟨3981717,4235596⟩,
  ⟨3981644,4235526⟩,
  ⟨3981570,4235456⟩,
  ⟨3981496,4235386⟩,
  ⟨3981422,4235316⟩,
  ⟨3981348,4235247⟩,
  ⟨3981274,4235177⟩,
  ⟨3981201,4235107⟩,
  ⟨3981127,4235038⟩,
  ⟨3981053,4234968⟩,
  ⟨3980979,4234898⟩,
  ⟨3980906,4234828⟩,
  ⟨3980832,4234759⟩,
  ⟨3980758,4234689⟩,
  ⟨3980684,4234619⟩,
  ⟨3980611,4234550⟩,
  ⟨3980537,4234480⟩,
  ⟨3980463,4234411⟩,
  ⟨3980390,4234341⟩,
  ⟨3980316,4234271⟩,
  ⟨3980242,4234202⟩,
  ⟨3980169,4234132⟩,
  ⟨3980095,4234063⟩,
  ⟨3980021,4233993⟩,
  ⟨3979948,4233923⟩
]

theorem screenB599700Block06432_06464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06432 screenB599700Boundary06464 screenB599700Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6432 screenB599700Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06464_06496 : List CellEndpoint := [
  ⟨3979874,4233854⟩,
  ⟨3979800,4233784⟩,
  ⟨3979727,4233715⟩,
  ⟨3979653,4233645⟩,
  ⟨3979580,4233576⟩,
  ⟨3979506,4233506⟩,
  ⟨3979433,4233437⟩,
  ⟨3979359,4233367⟩,
  ⟨3979285,4233298⟩,
  ⟨3979212,4233228⟩,
  ⟨3979138,4233159⟩,
  ⟨3979065,4233089⟩,
  ⟨3978991,4233020⟩,
  ⟨3978918,4232951⟩,
  ⟨3978845,4232881⟩,
  ⟨3978771,4232812⟩,
  ⟨3978698,4232742⟩,
  ⟨3978624,4232673⟩,
  ⟨3978551,4232604⟩,
  ⟨3978477,4232534⟩,
  ⟨3978404,4232465⟩,
  ⟨3978330,4232396⟩,
  ⟨3978257,4232326⟩,
  ⟨3978184,4232257⟩,
  ⟨3978110,4232188⟩,
  ⟨3978037,4232118⟩,
  ⟨3977964,4232049⟩,
  ⟨3977890,4231980⟩,
  ⟨3977817,4231910⟩,
  ⟨3977744,4231841⟩,
  ⟨3977670,4231772⟩,
  ⟨3977597,4231703⟩
]

theorem screenB599700Block06464_06496 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06464 screenB599700Boundary06496 screenB599700Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6464 screenB599700Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06496_06528 : List CellEndpoint := [
  ⟨3977524,4231633⟩,
  ⟨3977450,4231564⟩,
  ⟨3977377,4231495⟩,
  ⟨3977304,4231426⟩,
  ⟨3977231,4231356⟩,
  ⟨3977157,4231287⟩,
  ⟨3977084,4231218⟩,
  ⟨3977011,4231149⟩,
  ⟨3976938,4231080⟩,
  ⟨3976865,4231011⟩,
  ⟨3976791,4230941⟩,
  ⟨3976718,4230872⟩,
  ⟨3976645,4230803⟩,
  ⟨3976572,4230734⟩,
  ⟨3976499,4230665⟩,
  ⟨3976426,4230596⟩,
  ⟨3976352,4230527⟩,
  ⟨3976279,4230458⟩,
  ⟨3976206,4230389⟩,
  ⟨3976133,4230320⟩,
  ⟨3976060,4230251⟩,
  ⟨3975987,4230182⟩,
  ⟨3975914,4230113⟩,
  ⟨3975841,4230043⟩,
  ⟨3975768,4229974⟩,
  ⟨3975695,4229905⟩,
  ⟨3975622,4229836⟩,
  ⟨3975549,4229768⟩,
  ⟨3975476,4229699⟩,
  ⟨3975403,4229630⟩,
  ⟨3975330,4229561⟩,
  ⟨3975257,4229492⟩
]

theorem screenB599700Block06496_06528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06496 screenB599700Boundary06528 screenB599700Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6496 screenB599700Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06528_06560 : List CellEndpoint := [
  ⟨3975184,4229423⟩,
  ⟨3975111,4229354⟩,
  ⟨3975038,4229285⟩,
  ⟨3974965,4229216⟩,
  ⟨3974892,4229147⟩,
  ⟨3974819,4229078⟩,
  ⟨3974746,4229009⟩,
  ⟨3974673,4228940⟩,
  ⟨3974600,4228872⟩,
  ⟨3974527,4228803⟩,
  ⟨3974454,4228734⟩,
  ⟨3974382,4228665⟩,
  ⟨3974309,4228596⟩,
  ⟨3974236,4228527⟩,
  ⟨3974163,4228459⟩,
  ⟨3974090,4228390⟩,
  ⟨3974017,4228321⟩,
  ⟨3973945,4228252⟩,
  ⟨3973872,4228184⟩,
  ⟨3973799,4228115⟩,
  ⟨3973726,4228046⟩,
  ⟨3973653,4227977⟩,
  ⟨3973581,4227909⟩,
  ⟨3973508,4227840⟩,
  ⟨3973435,4227771⟩,
  ⟨3973363,4227702⟩,
  ⟨3973290,4227634⟩,
  ⟨3973217,4227565⟩,
  ⟨3973144,4227496⟩,
  ⟨3973072,4227428⟩,
  ⟨3972999,4227359⟩,
  ⟨3972926,4227291⟩
]

theorem screenB599700Block06528_06560 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06528 screenB599700Boundary06560 screenB599700Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6528 screenB599700Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06560_06592 : List CellEndpoint := [
  ⟨3972854,4227222⟩,
  ⟨3972781,4227153⟩,
  ⟨3972708,4227085⟩,
  ⟨3972636,4227016⟩,
  ⟨3972563,4226947⟩,
  ⟨3972491,4226879⟩,
  ⟨3972418,4226810⟩,
  ⟨3972345,4226742⟩,
  ⟨3972273,4226673⟩,
  ⟨3972200,4226605⟩,
  ⟨3972128,4226536⟩,
  ⟨3972055,4226468⟩,
  ⟨3971983,4226399⟩,
  ⟨3971910,4226331⟩,
  ⟨3971837,4226262⟩,
  ⟨3971765,4226194⟩,
  ⟨3971692,4226125⟩,
  ⟨3971620,4226057⟩,
  ⟨3971547,4225988⟩,
  ⟨3971475,4225920⟩,
  ⟨3971403,4225851⟩,
  ⟨3971330,4225783⟩,
  ⟨3971258,4225714⟩,
  ⟨3971185,4225646⟩,
  ⟨3971113,4225578⟩,
  ⟨3971040,4225509⟩,
  ⟨3970968,4225441⟩,
  ⟨3970896,4225372⟩,
  ⟨3970823,4225304⟩,
  ⟨3970751,4225236⟩,
  ⟨3970678,4225167⟩,
  ⟨3970606,4225099⟩
]

theorem screenB599700Block06560_06592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06560 screenB599700Boundary06592 screenB599700Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6560 screenB599700Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06592_06624 : List CellEndpoint := [
  ⟨3970534,4225031⟩,
  ⟨3970461,4224962⟩,
  ⟨3970389,4224894⟩,
  ⟨3970317,4224826⟩,
  ⟨3970244,4224757⟩,
  ⟨3970172,4224689⟩,
  ⟨3970100,4224621⟩,
  ⟨3970028,4224553⟩,
  ⟨3969955,4224484⟩,
  ⟨3969883,4224416⟩,
  ⟨3969811,4224348⟩,
  ⟨3969739,4224280⟩,
  ⟨3969666,4224211⟩,
  ⟨3969594,4224143⟩,
  ⟨3969522,4224075⟩,
  ⟨3969450,4224007⟩,
  ⟨3969377,4223939⟩,
  ⟨3969305,4223871⟩,
  ⟨3969233,4223802⟩,
  ⟨3969161,4223734⟩,
  ⟨3969089,4223666⟩,
  ⟨3969017,4223598⟩,
  ⟨3968945,4223530⟩,
  ⟨3968872,4223462⟩,
  ⟨3968800,4223394⟩,
  ⟨3968728,4223326⟩,
  ⟨3968656,4223257⟩,
  ⟨3968584,4223189⟩,
  ⟨3968512,4223121⟩,
  ⟨3968440,4223053⟩,
  ⟨3968368,4222985⟩,
  ⟨3968296,4222917⟩
]

theorem screenB599700Block06592_06624 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06592 screenB599700Boundary06624 screenB599700Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6592 screenB599700Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06624_06656 : List CellEndpoint := [
  ⟨3968224,4222849⟩,
  ⟨3968152,4222781⟩,
  ⟨3968080,4222713⟩,
  ⟨3968008,4222645⟩,
  ⟨3967936,4222577⟩,
  ⟨3967864,4222509⟩,
  ⟨3967792,4222441⟩,
  ⟨3967720,4222373⟩,
  ⟨3967648,4222305⟩,
  ⟨3967576,4222237⟩,
  ⟨3967504,4222169⟩,
  ⟨3967432,4222101⟩,
  ⟨3967360,4222033⟩,
  ⟨3967288,4221966⟩,
  ⟨3967216,4221898⟩,
  ⟨3967144,4221830⟩,
  ⟨3967072,4221762⟩,
  ⟨3967001,4221694⟩,
  ⟨3966929,4221626⟩,
  ⟨3966857,4221558⟩,
  ⟨3966785,4221490⟩,
  ⟨3966713,4221423⟩,
  ⟨3966641,4221355⟩,
  ⟨3966569,4221287⟩,
  ⟨3966498,4221219⟩,
  ⟨3966426,4221151⟩,
  ⟨3966354,4221084⟩,
  ⟨3966282,4221016⟩,
  ⟨3966211,4220948⟩,
  ⟨3966139,4220880⟩,
  ⟨3966067,4220812⟩,
  ⟨3965995,4220745⟩
]

theorem screenB599700Block06624_06656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06624 screenB599700Boundary06656 screenB599700Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6624 screenB599700Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06656_06688 : List CellEndpoint := [
  ⟨3965924,4220677⟩,
  ⟨3965852,4220609⟩,
  ⟨3965780,4220542⟩,
  ⟨3965708,4220474⟩,
  ⟨3965637,4220406⟩,
  ⟨3965565,4220338⟩,
  ⟨3965493,4220271⟩,
  ⟨3965422,4220203⟩,
  ⟨3965350,4220135⟩,
  ⟨3965278,4220068⟩,
  ⟨3965207,4220000⟩,
  ⟨3965135,4219933⟩,
  ⟨3965063,4219865⟩,
  ⟨3964992,4219797⟩,
  ⟨3964920,4219730⟩,
  ⟨3964849,4219662⟩,
  ⟨3964777,4219594⟩,
  ⟨3964705,4219527⟩,
  ⟨3964634,4219459⟩,
  ⟨3964562,4219392⟩,
  ⟨3964491,4219324⟩,
  ⟨3964419,4219257⟩,
  ⟨3964348,4219189⟩,
  ⟨3964276,4219122⟩,
  ⟨3964205,4219054⟩,
  ⟨3964133,4218987⟩,
  ⟨3964062,4218919⟩,
  ⟨3963990,4218852⟩,
  ⟨3963919,4218784⟩,
  ⟨3963847,4218717⟩,
  ⟨3963776,4218649⟩,
  ⟨3963704,4218582⟩
]

theorem screenB599700Block06656_06688 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06656 screenB599700Boundary06688 screenB599700Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6656 screenB599700Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06688_06720 : List CellEndpoint := [
  ⟨3963633,4218514⟩,
  ⟨3963562,4218447⟩,
  ⟨3963490,4218379⟩,
  ⟨3963419,4218312⟩,
  ⟨3963347,4218245⟩,
  ⟨3963276,4218177⟩,
  ⟨3963205,4218110⟩,
  ⟨3963133,4218042⟩,
  ⟨3963062,4217975⟩,
  ⟨3962991,4217908⟩,
  ⟨3962919,4217840⟩,
  ⟨3962848,4217773⟩,
  ⟨3962777,4217706⟩,
  ⟨3962705,4217638⟩,
  ⟨3962634,4217571⟩,
  ⟨3962563,4217504⟩,
  ⟨3962491,4217436⟩,
  ⟨3962420,4217369⟩,
  ⟨3962349,4217302⟩,
  ⟨3962278,4217235⟩,
  ⟨3962206,4217167⟩,
  ⟨3962135,4217100⟩,
  ⟨3962064,4217033⟩,
  ⟨3961993,4216966⟩,
  ⟨3961922,4216898⟩,
  ⟨3961850,4216831⟩,
  ⟨3961779,4216764⟩,
  ⟨3961708,4216697⟩,
  ⟨3961637,4216630⟩,
  ⟨3961566,4216562⟩,
  ⟨3961495,4216495⟩,
  ⟨3961423,4216428⟩
]

theorem screenB599700Block06688_06720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06688 screenB599700Boundary06720 screenB599700Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6688 screenB599700Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06720_06752 : List CellEndpoint := [
  ⟨3961352,4216361⟩,
  ⟨3961281,4216294⟩,
  ⟨3961210,4216227⟩,
  ⟨3961139,4216160⟩,
  ⟨3961068,4216092⟩,
  ⟨3960997,4216025⟩,
  ⟨3960926,4215958⟩,
  ⟨3960855,4215891⟩,
  ⟨3960784,4215824⟩,
  ⟨3960713,4215757⟩,
  ⟨3960641,4215690⟩,
  ⟨3960570,4215623⟩,
  ⟨3960499,4215556⟩,
  ⟨3960428,4215489⟩,
  ⟨3960357,4215422⟩,
  ⟨3960286,4215355⟩,
  ⟨3960215,4215288⟩,
  ⟨3960145,4215221⟩,
  ⟨3960074,4215154⟩,
  ⟨3960003,4215087⟩,
  ⟨3959932,4215020⟩,
  ⟨3959861,4214953⟩,
  ⟨3959790,4214886⟩,
  ⟨3959719,4214819⟩,
  ⟨3959648,4214752⟩,
  ⟨3959577,4214685⟩,
  ⟨3959506,4214618⟩,
  ⟨3959435,4214551⟩,
  ⟨3959364,4214484⟩,
  ⟨3959294,4214417⟩,
  ⟨3959223,4214351⟩,
  ⟨3959152,4214284⟩
]

theorem screenB599700Block06720_06752 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06720 screenB599700Boundary06752 screenB599700Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6720 screenB599700Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06752_06784 : List CellEndpoint := [
  ⟨3959081,4214217⟩,
  ⟨3959010,4214150⟩,
  ⟨3958939,4214083⟩,
  ⟨3958869,4214016⟩,
  ⟨3958798,4213949⟩,
  ⟨3958727,4213883⟩,
  ⟨3958656,4213816⟩,
  ⟨3958586,4213749⟩,
  ⟨3958515,4213682⟩,
  ⟨3958444,4213615⟩,
  ⟨3958373,4213549⟩,
  ⟨3958303,4213482⟩,
  ⟨3958232,4213415⟩,
  ⟨3958161,4213348⟩,
  ⟨3958090,4213282⟩,
  ⟨3958020,4213215⟩,
  ⟨3957949,4213148⟩,
  ⟨3957878,4213081⟩,
  ⟨3957808,4213015⟩,
  ⟨3957737,4212948⟩,
  ⟨3957666,4212881⟩,
  ⟨3957596,4212815⟩,
  ⟨3957525,4212748⟩,
  ⟨3957454,4212681⟩,
  ⟨3957384,4212615⟩,
  ⟨3957313,4212548⟩,
  ⟨3957243,4212481⟩,
  ⟨3957172,4212415⟩,
  ⟨3957101,4212348⟩,
  ⟨3957031,4212282⟩,
  ⟨3956960,4212215⟩,
  ⟨3956890,4212148⟩
]

theorem screenB599700Block06752_06784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06752 screenB599700Boundary06784 screenB599700Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6752 screenB599700Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06784_06816 : List CellEndpoint := [
  ⟨3956819,4212082⟩,
  ⟨3956749,4212015⟩,
  ⟨3956678,4211949⟩,
  ⟨3956608,4211882⟩,
  ⟨3956537,4211816⟩,
  ⟨3956467,4211749⟩,
  ⟨3956396,4211683⟩,
  ⟨3956326,4211616⟩,
  ⟨3956255,4211549⟩,
  ⟨3956185,4211483⟩,
  ⟨3956114,4211416⟩,
  ⟨3956044,4211350⟩,
  ⟨3955973,4211284⟩,
  ⟨3955903,4211217⟩,
  ⟨3955833,4211151⟩,
  ⟨3955762,4211084⟩,
  ⟨3955692,4211018⟩,
  ⟨3955621,4210951⟩,
  ⟨3955551,4210885⟩,
  ⟨3955481,4210818⟩,
  ⟨3955410,4210752⟩,
  ⟨3955340,4210686⟩,
  ⟨3955270,4210619⟩,
  ⟨3955199,4210553⟩,
  ⟨3955129,4210487⟩,
  ⟨3955059,4210420⟩,
  ⟨3954988,4210354⟩,
  ⟨3954918,4210287⟩,
  ⟨3954848,4210221⟩,
  ⟨3954778,4210155⟩,
  ⟨3954707,4210089⟩,
  ⟨3954637,4210022⟩
]

theorem screenB599700Block06784_06816 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06784 screenB599700Boundary06816 screenB599700Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6784 screenB599700Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06816_06848 : List CellEndpoint := [
  ⟨3954567,4209956⟩,
  ⟨3954497,4209890⟩,
  ⟨3954426,4209823⟩,
  ⟨3954356,4209757⟩,
  ⟨3954286,4209691⟩,
  ⟨3954216,4209625⟩,
  ⟨3954146,4209558⟩,
  ⟨3954075,4209492⟩,
  ⟨3954005,4209426⟩,
  ⟨3953935,4209360⟩,
  ⟨3953865,4209293⟩,
  ⟨3953795,4209227⟩,
  ⟨3953725,4209161⟩,
  ⟨3953654,4209095⟩,
  ⟨3953584,4209029⟩,
  ⟨3953514,4208962⟩,
  ⟨3953444,4208896⟩,
  ⟨3953374,4208830⟩,
  ⟨3953304,4208764⟩,
  ⟨3953234,4208698⟩,
  ⟨3953164,4208632⟩,
  ⟨3953094,4208566⟩,
  ⟨3953024,4208500⟩,
  ⟨3952954,4208433⟩,
  ⟨3952884,4208367⟩,
  ⟨3952814,4208301⟩,
  ⟨3952744,4208235⟩,
  ⟨3952674,4208169⟩,
  ⟨3952604,4208103⟩,
  ⟨3952534,4208037⟩,
  ⟨3952464,4207971⟩,
  ⟨3952394,4207905⟩
]

theorem screenB599700Block06816_06848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06816 screenB599700Boundary06848 screenB599700Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6816 screenB599700Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06848_06880 : List CellEndpoint := [
  ⟨3952324,4207839⟩,
  ⟨3952254,4207773⟩,
  ⟨3952184,4207707⟩,
  ⟨3952114,4207641⟩,
  ⟨3952044,4207575⟩,
  ⟨3951974,4207509⟩,
  ⟨3951904,4207443⟩,
  ⟨3951834,4207377⟩,
  ⟨3951764,4207311⟩,
  ⟨3951695,4207245⟩,
  ⟨3951625,4207179⟩,
  ⟨3951555,4207113⟩,
  ⟨3951485,4207047⟩,
  ⟨3951415,4206982⟩,
  ⟨3951345,4206916⟩,
  ⟨3951276,4206850⟩,
  ⟨3951206,4206784⟩,
  ⟨3951136,4206718⟩,
  ⟨3951066,4206652⟩,
  ⟨3950996,4206586⟩,
  ⟨3950927,4206520⟩,
  ⟨3950857,4206455⟩,
  ⟨3950787,4206389⟩,
  ⟨3950717,4206323⟩,
  ⟨3950648,4206257⟩,
  ⟨3950578,4206191⟩,
  ⟨3950508,4206126⟩,
  ⟨3950438,4206060⟩,
  ⟨3950369,4205994⟩,
  ⟨3950299,4205928⟩,
  ⟨3950229,4205862⟩,
  ⟨3950160,4205797⟩
]

theorem screenB599700Block06848_06880 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06848 screenB599700Boundary06880 screenB599700Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6848 screenB599700Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06880_06912 : List CellEndpoint := [
  ⟨3950090,4205731⟩,
  ⟨3950020,4205665⟩,
  ⟨3949951,4205599⟩,
  ⟨3949881,4205534⟩,
  ⟨3949811,4205468⟩,
  ⟨3949742,4205402⟩,
  ⟨3949672,4205337⟩,
  ⟨3949602,4205271⟩,
  ⟨3949533,4205205⟩,
  ⟨3949463,4205140⟩,
  ⟨3949394,4205074⟩,
  ⟨3949324,4205008⟩,
  ⟨3949255,4204943⟩,
  ⟨3949185,4204877⟩,
  ⟨3949115,4204811⟩,
  ⟨3949046,4204746⟩,
  ⟨3948976,4204680⟩,
  ⟨3948907,4204615⟩,
  ⟨3948837,4204549⟩,
  ⟨3948768,4204483⟩,
  ⟨3948698,4204418⟩,
  ⟨3948629,4204352⟩,
  ⟨3948559,4204287⟩,
  ⟨3948490,4204221⟩,
  ⟨3948420,4204156⟩,
  ⟨3948351,4204090⟩,
  ⟨3948282,4204025⟩,
  ⟨3948212,4203959⟩,
  ⟨3948143,4203894⟩,
  ⟨3948073,4203828⟩,
  ⟨3948004,4203763⟩,
  ⟨3947934,4203697⟩
]

theorem screenB599700Block06880_06912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06880 screenB599700Boundary06912 screenB599700Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6880 screenB599700Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06912_06944 : List CellEndpoint := [
  ⟨3947865,4203632⟩,
  ⟨3947796,4203566⟩,
  ⟨3947726,4203501⟩,
  ⟨3947657,4203435⟩,
  ⟨3947588,4203370⟩,
  ⟨3947518,4203305⟩,
  ⟨3947449,4203239⟩,
  ⟨3947380,4203174⟩,
  ⟨3947310,4203108⟩,
  ⟨3947241,4203043⟩,
  ⟨3947172,4202978⟩,
  ⟨3947102,4202912⟩,
  ⟨3947033,4202847⟩,
  ⟨3946964,4202781⟩,
  ⟨3946895,4202716⟩,
  ⟨3946825,4202651⟩,
  ⟨3946756,4202585⟩,
  ⟨3946687,4202520⟩,
  ⟨3946618,4202455⟩,
  ⟨3946548,4202389⟩,
  ⟨3946479,4202324⟩,
  ⟨3946410,4202259⟩,
  ⟨3946341,4202194⟩,
  ⟨3946272,4202128⟩,
  ⟨3946202,4202063⟩,
  ⟨3946133,4201998⟩,
  ⟨3946064,4201933⟩,
  ⟨3945995,4201867⟩,
  ⟨3945926,4201802⟩,
  ⟨3945857,4201737⟩,
  ⟨3945788,4201672⟩,
  ⟨3945718,4201606⟩
]

theorem screenB599700Block06912_06944 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06912 screenB599700Boundary06944 screenB599700Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6912 screenB599700Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06944_06976 : List CellEndpoint := [
  ⟨3945649,4201541⟩,
  ⟨3945580,4201476⟩,
  ⟨3945511,4201411⟩,
  ⟨3945442,4201346⟩,
  ⟨3945373,4201281⟩,
  ⟨3945304,4201215⟩,
  ⟨3945235,4201150⟩,
  ⟨3945166,4201085⟩,
  ⟨3945097,4201020⟩,
  ⟨3945028,4200955⟩,
  ⟨3944959,4200890⟩,
  ⟨3944890,4200825⟩,
  ⟨3944821,4200760⟩,
  ⟨3944752,4200695⟩,
  ⟨3944683,4200629⟩,
  ⟨3944614,4200564⟩,
  ⟨3944545,4200499⟩,
  ⟨3944476,4200434⟩,
  ⟨3944407,4200369⟩,
  ⟨3944338,4200304⟩,
  ⟨3944269,4200239⟩,
  ⟨3944200,4200174⟩,
  ⟨3944131,4200109⟩,
  ⟨3944062,4200044⟩,
  ⟨3943993,4199979⟩,
  ⟨3943925,4199914⟩,
  ⟨3943856,4199849⟩,
  ⟨3943787,4199784⟩,
  ⟨3943718,4199719⟩,
  ⟨3943649,4199654⟩,
  ⟨3943580,4199589⟩,
  ⟨3943511,4199524⟩
]

theorem screenB599700Block06944_06976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06944 screenB599700Boundary06976 screenB599700Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6944 screenB599700Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06976_07008 : List CellEndpoint := [
  ⟨3943443,4199460⟩,
  ⟨3943374,4199395⟩,
  ⟨3943305,4199330⟩,
  ⟨3943236,4199265⟩,
  ⟨3943167,4199200⟩,
  ⟨3943099,4199135⟩,
  ⟨3943030,4199070⟩,
  ⟨3942961,4199005⟩,
  ⟨3942892,4198940⟩,
  ⟨3942824,4198876⟩,
  ⟨3942755,4198811⟩,
  ⟨3942686,4198746⟩,
  ⟨3942617,4198681⟩,
  ⟨3942549,4198616⟩,
  ⟨3942480,4198551⟩,
  ⟨3942411,4198487⟩,
  ⟨3942343,4198422⟩,
  ⟨3942274,4198357⟩,
  ⟨3942205,4198292⟩,
  ⟨3942137,4198228⟩,
  ⟨3942068,4198163⟩,
  ⟨3941999,4198098⟩,
  ⟨3941931,4198033⟩,
  ⟨3941862,4197969⟩,
  ⟨3941793,4197904⟩,
  ⟨3941725,4197839⟩,
  ⟨3941656,4197774⟩,
  ⟨3941588,4197710⟩,
  ⟨3941519,4197645⟩,
  ⟨3941450,4197580⟩,
  ⟨3941382,4197516⟩,
  ⟨3941313,4197451⟩
]

theorem screenB599700Block06976_07008 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06976 screenB599700Boundary07008 screenB599700Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 6976 screenB599700Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07008_07040 : List CellEndpoint := [
  ⟨3941245,4197386⟩,
  ⟨3941176,4197322⟩,
  ⟨3941108,4197257⟩,
  ⟨3941039,4197192⟩,
  ⟨3940971,4197128⟩,
  ⟨3940902,4197063⟩,
  ⟨3940834,4196999⟩,
  ⟨3940765,4196934⟩,
  ⟨3940697,4196869⟩,
  ⟨3940628,4196805⟩,
  ⟨3940560,4196740⟩,
  ⟨3940491,4196676⟩,
  ⟨3940423,4196611⟩,
  ⟨3940354,4196547⟩,
  ⟨3940286,4196482⟩,
  ⟨3940217,4196417⟩,
  ⟨3940149,4196353⟩,
  ⟨3940081,4196288⟩,
  ⟨3940012,4196224⟩,
  ⟨3939944,4196159⟩,
  ⟨3939875,4196095⟩,
  ⟨3939807,4196030⟩,
  ⟨3939739,4195966⟩,
  ⟨3939670,4195901⟩,
  ⟨3939602,4195837⟩,
  ⟨3939534,4195773⟩,
  ⟨3939465,4195708⟩,
  ⟨3939397,4195644⟩,
  ⟨3939329,4195579⟩,
  ⟨3939260,4195515⟩,
  ⟨3939192,4195450⟩,
  ⟨3939124,4195386⟩
]

theorem screenB599700Block07008_07040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07008 screenB599700Boundary07040 screenB599700Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7008 screenB599700Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07040_07072 : List CellEndpoint := [
  ⟨3939056,4195322⟩,
  ⟨3938987,4195257⟩,
  ⟨3938919,4195193⟩,
  ⟨3938851,4195129⟩,
  ⟨3938782,4195064⟩,
  ⟨3938714,4195000⟩,
  ⟨3938646,4194935⟩,
  ⟨3938578,4194871⟩,
  ⟨3938510,4194807⟩,
  ⟨3938441,4194742⟩,
  ⟨3938373,4194678⟩,
  ⟨3938305,4194614⟩,
  ⟨3938237,4194550⟩,
  ⟨3938169,4194485⟩,
  ⟨3938101,4194421⟩,
  ⟨3938032,4194357⟩,
  ⟨3937964,4194292⟩,
  ⟨3937896,4194228⟩,
  ⟨3937828,4194164⟩,
  ⟨3937760,4194100⟩,
  ⟨3937692,4194036⟩,
  ⟨3937624,4193971⟩,
  ⟨3937556,4193907⟩,
  ⟨3937488,4193843⟩,
  ⟨3937419,4193779⟩,
  ⟨3937351,4193715⟩,
  ⟨3937283,4193650⟩,
  ⟨3937215,4193586⟩,
  ⟨3937147,4193522⟩,
  ⟨3937079,4193458⟩,
  ⟨3937011,4193394⟩,
  ⟨3936943,4193330⟩
]

theorem screenB599700Block07040_07072 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07040 screenB599700Boundary07072 screenB599700Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7040 screenB599700Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07072_07104 : List CellEndpoint := [
  ⟨3936875,4193265⟩,
  ⟨3936807,4193201⟩,
  ⟨3936739,4193137⟩,
  ⟨3936671,4193073⟩,
  ⟨3936603,4193009⟩,
  ⟨3936535,4192945⟩,
  ⟨3936467,4192881⟩,
  ⟨3936399,4192817⟩,
  ⟨3936331,4192753⟩,
  ⟨3936264,4192689⟩,
  ⟨3936196,4192625⟩,
  ⟨3936128,4192561⟩,
  ⟨3936060,4192497⟩,
  ⟨3935992,4192432⟩,
  ⟨3935924,4192368⟩,
  ⟨3935856,4192304⟩,
  ⟨3935788,4192240⟩,
  ⟨3935720,4192176⟩,
  ⟨3935653,4192112⟩,
  ⟨3935585,4192049⟩,
  ⟨3935517,4191985⟩,
  ⟨3935449,4191921⟩,
  ⟨3935381,4191857⟩,
  ⟨3935313,4191793⟩,
  ⟨3935246,4191729⟩,
  ⟨3935178,4191665⟩,
  ⟨3935110,4191601⟩,
  ⟨3935042,4191537⟩,
  ⟨3934975,4191473⟩,
  ⟨3934907,4191409⟩,
  ⟨3934839,4191345⟩,
  ⟨3934771,4191281⟩
]

theorem screenB599700Block07072_07104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07072 screenB599700Boundary07104 screenB599700Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7072 screenB599700Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07104_07136 : List CellEndpoint := [
  ⟨3934703,4191218⟩,
  ⟨3934636,4191154⟩,
  ⟨3934568,4191090⟩,
  ⟨3934500,4191026⟩,
  ⟨3934433,4190962⟩,
  ⟨3934365,4190898⟩,
  ⟨3934297,4190835⟩,
  ⟨3934230,4190771⟩,
  ⟨3934162,4190707⟩,
  ⟨3934094,4190643⟩,
  ⟨3934027,4190579⟩,
  ⟨3933959,4190516⟩,
  ⟨3933891,4190452⟩,
  ⟨3933824,4190388⟩,
  ⟨3933756,4190324⟩,
  ⟨3933688,4190261⟩,
  ⟨3933621,4190197⟩,
  ⟨3933553,4190133⟩,
  ⟨3933486,4190069⟩,
  ⟨3933418,4190006⟩,
  ⟨3933350,4189942⟩,
  ⟨3933283,4189878⟩,
  ⟨3933215,4189815⟩,
  ⟨3933148,4189751⟩,
  ⟨3933080,4189687⟩,
  ⟨3933013,4189623⟩,
  ⟨3932945,4189560⟩,
  ⟨3932878,4189496⟩,
  ⟨3932810,4189433⟩,
  ⟨3932743,4189369⟩,
  ⟨3932675,4189305⟩,
  ⟨3932608,4189242⟩
]

theorem screenB599700Block07104_07136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07104 screenB599700Boundary07136 screenB599700Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7104 screenB599700Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows07136_07168 : List CellEndpoint := [
  ⟨3932540,4189178⟩,
  ⟨3932473,4189114⟩,
  ⟨3932405,4189051⟩,
  ⟨3932338,4188987⟩,
  ⟨3932270,4188924⟩,
  ⟨3932203,4188860⟩,
  ⟨3932136,4188797⟩,
  ⟨3932068,4188733⟩,
  ⟨3932001,4188669⟩,
  ⟨3931933,4188606⟩,
  ⟨3931866,4188542⟩,
  ⟨3931799,4188479⟩,
  ⟨3931731,4188415⟩,
  ⟨3931664,4188352⟩,
  ⟨3931596,4188288⟩,
  ⟨3931529,4188225⟩,
  ⟨3931462,4188161⟩,
  ⟨3931394,4188098⟩,
  ⟨3931327,4188034⟩,
  ⟨3931260,4187971⟩,
  ⟨3931192,4187908⟩,
  ⟨3931125,4187844⟩,
  ⟨3931058,4187781⟩,
  ⟨3930991,4187717⟩,
  ⟨3930923,4187654⟩,
  ⟨3930856,4187590⟩,
  ⟨3930789,4187527⟩,
  ⟨3930722,4187464⟩,
  ⟨3930654,4187400⟩,
  ⟨3930587,4187337⟩,
  ⟨3930520,4187273⟩,
  ⟨3930453,4187210⟩
]

theorem screenB599700Block07136_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07136 screenB599700Boundary07168 screenB599700Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 7136 screenB599700Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows06144_06208 : List CellEndpoint := screenB599700Rows06144_06176++screenB599700Rows06176_06208
theorem screenB599700Block06144_06208 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary06208 screenB599700Rows06144_06208 :=
  screenB599700Block06144_06176.append screenB599700Block06176_06208

def screenB599700Rows06208_06272 : List CellEndpoint := screenB599700Rows06208_06240++screenB599700Rows06240_06272
theorem screenB599700Block06208_06272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06208 screenB599700Boundary06272 screenB599700Rows06208_06272 :=
  screenB599700Block06208_06240.append screenB599700Block06240_06272

def screenB599700Rows06144_06272 : List CellEndpoint := screenB599700Rows06144_06208++screenB599700Rows06208_06272
theorem screenB599700Block06144_06272 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary06272 screenB599700Rows06144_06272 :=
  screenB599700Block06144_06208.append screenB599700Block06208_06272

def screenB599700Rows06272_06336 : List CellEndpoint := screenB599700Rows06272_06304++screenB599700Rows06304_06336
theorem screenB599700Block06272_06336 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06272 screenB599700Boundary06336 screenB599700Rows06272_06336 :=
  screenB599700Block06272_06304.append screenB599700Block06304_06336

def screenB599700Rows06336_06400 : List CellEndpoint := screenB599700Rows06336_06368++screenB599700Rows06368_06400
theorem screenB599700Block06336_06400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06336 screenB599700Boundary06400 screenB599700Rows06336_06400 :=
  screenB599700Block06336_06368.append screenB599700Block06368_06400

def screenB599700Rows06272_06400 : List CellEndpoint := screenB599700Rows06272_06336++screenB599700Rows06336_06400
theorem screenB599700Block06272_06400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06272 screenB599700Boundary06400 screenB599700Rows06272_06400 :=
  screenB599700Block06272_06336.append screenB599700Block06336_06400

def screenB599700Rows06144_06400 : List CellEndpoint := screenB599700Rows06144_06272++screenB599700Rows06272_06400
theorem screenB599700Block06144_06400 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary06400 screenB599700Rows06144_06400 :=
  screenB599700Block06144_06272.append screenB599700Block06272_06400

def screenB599700Rows06400_06464 : List CellEndpoint := screenB599700Rows06400_06432++screenB599700Rows06432_06464
theorem screenB599700Block06400_06464 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06400 screenB599700Boundary06464 screenB599700Rows06400_06464 :=
  screenB599700Block06400_06432.append screenB599700Block06432_06464

def screenB599700Rows06464_06528 : List CellEndpoint := screenB599700Rows06464_06496++screenB599700Rows06496_06528
theorem screenB599700Block06464_06528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06464 screenB599700Boundary06528 screenB599700Rows06464_06528 :=
  screenB599700Block06464_06496.append screenB599700Block06496_06528

def screenB599700Rows06400_06528 : List CellEndpoint := screenB599700Rows06400_06464++screenB599700Rows06464_06528
theorem screenB599700Block06400_06528 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06400 screenB599700Boundary06528 screenB599700Rows06400_06528 :=
  screenB599700Block06400_06464.append screenB599700Block06464_06528

def screenB599700Rows06528_06592 : List CellEndpoint := screenB599700Rows06528_06560++screenB599700Rows06560_06592
theorem screenB599700Block06528_06592 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06528 screenB599700Boundary06592 screenB599700Rows06528_06592 :=
  screenB599700Block06528_06560.append screenB599700Block06560_06592

def screenB599700Rows06592_06656 : List CellEndpoint := screenB599700Rows06592_06624++screenB599700Rows06624_06656
theorem screenB599700Block06592_06656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06592 screenB599700Boundary06656 screenB599700Rows06592_06656 :=
  screenB599700Block06592_06624.append screenB599700Block06624_06656

def screenB599700Rows06528_06656 : List CellEndpoint := screenB599700Rows06528_06592++screenB599700Rows06592_06656
theorem screenB599700Block06528_06656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06528 screenB599700Boundary06656 screenB599700Rows06528_06656 :=
  screenB599700Block06528_06592.append screenB599700Block06592_06656

def screenB599700Rows06400_06656 : List CellEndpoint := screenB599700Rows06400_06528++screenB599700Rows06528_06656
theorem screenB599700Block06400_06656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06400 screenB599700Boundary06656 screenB599700Rows06400_06656 :=
  screenB599700Block06400_06528.append screenB599700Block06528_06656

def screenB599700Rows06144_06656 : List CellEndpoint := screenB599700Rows06144_06400++screenB599700Rows06400_06656
theorem screenB599700Block06144_06656 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary06656 screenB599700Rows06144_06656 :=
  screenB599700Block06144_06400.append screenB599700Block06400_06656

def screenB599700Rows06656_06720 : List CellEndpoint := screenB599700Rows06656_06688++screenB599700Rows06688_06720
theorem screenB599700Block06656_06720 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06656 screenB599700Boundary06720 screenB599700Rows06656_06720 :=
  screenB599700Block06656_06688.append screenB599700Block06688_06720

def screenB599700Rows06720_06784 : List CellEndpoint := screenB599700Rows06720_06752++screenB599700Rows06752_06784
theorem screenB599700Block06720_06784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06720 screenB599700Boundary06784 screenB599700Rows06720_06784 :=
  screenB599700Block06720_06752.append screenB599700Block06752_06784

def screenB599700Rows06656_06784 : List CellEndpoint := screenB599700Rows06656_06720++screenB599700Rows06720_06784
theorem screenB599700Block06656_06784 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06656 screenB599700Boundary06784 screenB599700Rows06656_06784 :=
  screenB599700Block06656_06720.append screenB599700Block06720_06784

def screenB599700Rows06784_06848 : List CellEndpoint := screenB599700Rows06784_06816++screenB599700Rows06816_06848
theorem screenB599700Block06784_06848 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06784 screenB599700Boundary06848 screenB599700Rows06784_06848 :=
  screenB599700Block06784_06816.append screenB599700Block06816_06848

def screenB599700Rows06848_06912 : List CellEndpoint := screenB599700Rows06848_06880++screenB599700Rows06880_06912
theorem screenB599700Block06848_06912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06848 screenB599700Boundary06912 screenB599700Rows06848_06912 :=
  screenB599700Block06848_06880.append screenB599700Block06880_06912

def screenB599700Rows06784_06912 : List CellEndpoint := screenB599700Rows06784_06848++screenB599700Rows06848_06912
theorem screenB599700Block06784_06912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06784 screenB599700Boundary06912 screenB599700Rows06784_06912 :=
  screenB599700Block06784_06848.append screenB599700Block06848_06912

def screenB599700Rows06656_06912 : List CellEndpoint := screenB599700Rows06656_06784++screenB599700Rows06784_06912
theorem screenB599700Block06656_06912 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06656 screenB599700Boundary06912 screenB599700Rows06656_06912 :=
  screenB599700Block06656_06784.append screenB599700Block06784_06912

def screenB599700Rows06912_06976 : List CellEndpoint := screenB599700Rows06912_06944++screenB599700Rows06944_06976
theorem screenB599700Block06912_06976 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06912 screenB599700Boundary06976 screenB599700Rows06912_06976 :=
  screenB599700Block06912_06944.append screenB599700Block06944_06976

def screenB599700Rows06976_07040 : List CellEndpoint := screenB599700Rows06976_07008++screenB599700Rows07008_07040
theorem screenB599700Block06976_07040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06976 screenB599700Boundary07040 screenB599700Rows06976_07040 :=
  screenB599700Block06976_07008.append screenB599700Block07008_07040

def screenB599700Rows06912_07040 : List CellEndpoint := screenB599700Rows06912_06976++screenB599700Rows06976_07040
theorem screenB599700Block06912_07040 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06912 screenB599700Boundary07040 screenB599700Rows06912_07040 :=
  screenB599700Block06912_06976.append screenB599700Block06976_07040

def screenB599700Rows07040_07104 : List CellEndpoint := screenB599700Rows07040_07072++screenB599700Rows07072_07104
theorem screenB599700Block07040_07104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07040 screenB599700Boundary07104 screenB599700Rows07040_07104 :=
  screenB599700Block07040_07072.append screenB599700Block07072_07104

def screenB599700Rows07104_07168 : List CellEndpoint := screenB599700Rows07104_07136++screenB599700Rows07136_07168
theorem screenB599700Block07104_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07104 screenB599700Boundary07168 screenB599700Rows07104_07168 :=
  screenB599700Block07104_07136.append screenB599700Block07136_07168

def screenB599700Rows07040_07168 : List CellEndpoint := screenB599700Rows07040_07104++screenB599700Rows07104_07168
theorem screenB599700Block07040_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary07040 screenB599700Boundary07168 screenB599700Rows07040_07168 :=
  screenB599700Block07040_07104.append screenB599700Block07104_07168

def screenB599700Rows06912_07168 : List CellEndpoint := screenB599700Rows06912_07040++screenB599700Rows07040_07168
theorem screenB599700Block06912_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06912 screenB599700Boundary07168 screenB599700Rows06912_07168 :=
  screenB599700Block06912_07040.append screenB599700Block07040_07168

def screenB599700Rows06656_07168 : List CellEndpoint := screenB599700Rows06656_06912++screenB599700Rows06912_07168
theorem screenB599700Block06656_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06656 screenB599700Boundary07168 screenB599700Rows06656_07168 :=
  screenB599700Block06656_06912.append screenB599700Block06912_07168

def screenB599700Rows06144_07168 : List CellEndpoint := screenB599700Rows06144_06656++screenB599700Rows06656_07168
theorem screenB599700Block06144_07168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary06144 screenB599700Boundary07168 screenB599700Rows06144_07168 :=
  screenB599700Block06144_06656.append screenB599700Block06656_07168

end V8.RealModel.ScreenGrid
