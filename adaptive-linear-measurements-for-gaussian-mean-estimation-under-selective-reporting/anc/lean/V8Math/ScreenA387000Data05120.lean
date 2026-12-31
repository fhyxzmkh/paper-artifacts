import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows05120_05152 : List CellEndpoint := [
  ⟨3981387,4235273⟩,
  ⟨3981294,4235185⟩,
  ⟨3981201,4235098⟩,
  ⟨3981108,4235010⟩,
  ⟨3981016,4234922⟩,
  ⟨3980923,4234835⟩,
  ⟨3980830,4234747⟩,
  ⟨3980737,4234659⟩,
  ⟨3980645,4234572⟩,
  ⟨3980552,4234484⟩,
  ⟨3980459,4234396⟩,
  ⟨3980367,4234309⟩,
  ⟨3980274,4234221⟩,
  ⟨3980181,4234133⟩,
  ⟨3980089,4234046⟩,
  ⟨3979996,4233958⟩,
  ⟨3979903,4233871⟩,
  ⟨3979811,4233783⟩,
  ⟨3979718,4233696⟩,
  ⟨3979626,4233608⟩,
  ⟨3979533,4233521⟩,
  ⟨3979441,4233433⟩,
  ⟨3979348,4233346⟩,
  ⟨3979256,4233259⟩,
  ⟨3979163,4233171⟩,
  ⟨3979071,4233084⟩,
  ⟨3978978,4232996⟩,
  ⟨3978886,4232909⟩,
  ⟨3978794,4232822⟩,
  ⟨3978701,4232734⟩,
  ⟨3978609,4232647⟩,
  ⟨3978516,4232560⟩
]

theorem screenA387000Block05120_05152 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary05152 screenA387000Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5120 screenA387000Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05152_05184 : List CellEndpoint := [
  ⟨3978424,4232472⟩,
  ⟨3978332,4232385⟩,
  ⟨3978240,4232298⟩,
  ⟨3978147,4232211⟩,
  ⟨3978055,4232123⟩,
  ⟨3977963,4232036⟩,
  ⟨3977870,4231949⟩,
  ⟨3977778,4231862⟩,
  ⟨3977686,4231775⟩,
  ⟨3977594,4231687⟩,
  ⟨3977502,4231600⟩,
  ⟨3977410,4231513⟩,
  ⟨3977317,4231426⟩,
  ⟨3977225,4231339⟩,
  ⟨3977133,4231252⟩,
  ⟨3977041,4231165⟩,
  ⟨3976949,4231078⟩,
  ⟨3976857,4230991⟩,
  ⟨3976765,4230904⟩,
  ⟨3976673,4230817⟩,
  ⟨3976581,4230730⟩,
  ⟨3976489,4230643⟩,
  ⟨3976397,4230556⟩,
  ⟨3976305,4230469⟩,
  ⟨3976213,4230382⟩,
  ⟨3976121,4230295⟩,
  ⟨3976029,4230208⟩,
  ⟨3975937,4230121⟩,
  ⟨3975845,4230034⟩,
  ⟨3975753,4229948⟩,
  ⟨3975662,4229861⟩,
  ⟨3975570,4229774⟩
]

theorem screenA387000Block05152_05184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05152 screenA387000Boundary05184 screenA387000Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5152 screenA387000Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05184_05216 : List CellEndpoint := [
  ⟨3975478,4229687⟩,
  ⟨3975386,4229600⟩,
  ⟨3975294,4229514⟩,
  ⟨3975202,4229427⟩,
  ⟨3975111,4229340⟩,
  ⟨3975019,4229253⟩,
  ⟨3974927,4229167⟩,
  ⟨3974836,4229080⟩,
  ⟨3974744,4228993⟩,
  ⟨3974652,4228907⟩,
  ⟨3974560,4228820⟩,
  ⟨3974469,4228733⟩,
  ⟨3974377,4228647⟩,
  ⟨3974286,4228560⟩,
  ⟨3974194,4228474⟩,
  ⟨3974102,4228387⟩,
  ⟨3974011,4228300⟩,
  ⟨3973919,4228214⟩,
  ⟨3973828,4228127⟩,
  ⟨3973736,4228041⟩,
  ⟨3973645,4227954⟩,
  ⟨3973553,4227868⟩,
  ⟨3973462,4227781⟩,
  ⟨3973370,4227695⟩,
  ⟨3973279,4227608⟩,
  ⟨3973187,4227522⟩,
  ⟨3973096,4227436⟩,
  ⟨3973004,4227349⟩,
  ⟨3972913,4227263⟩,
  ⟨3972822,4227177⟩,
  ⟨3972730,4227090⟩,
  ⟨3972639,4227004⟩
]

theorem screenA387000Block05184_05216 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05184 screenA387000Boundary05216 screenA387000Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5184 screenA387000Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05216_05248 : List CellEndpoint := [
  ⟨3972548,4226917⟩,
  ⟨3972456,4226831⟩,
  ⟨3972365,4226745⟩,
  ⟨3972274,4226659⟩,
  ⟨3972183,4226572⟩,
  ⟨3972091,4226486⟩,
  ⟨3972000,4226400⟩,
  ⟨3971909,4226314⟩,
  ⟨3971818,4226227⟩,
  ⟨3971726,4226141⟩,
  ⟨3971635,4226055⟩,
  ⟨3971544,4225969⟩,
  ⟨3971453,4225883⟩,
  ⟨3971362,4225797⟩,
  ⟨3971271,4225711⟩,
  ⟨3971180,4225624⟩,
  ⟨3971089,4225538⟩,
  ⟨3970998,4225452⟩,
  ⟨3970907,4225366⟩,
  ⟨3970815,4225280⟩,
  ⟨3970724,4225194⟩,
  ⟨3970633,4225108⟩,
  ⟨3970542,4225022⟩,
  ⟨3970451,4224936⟩,
  ⟨3970361,4224850⟩,
  ⟨3970270,4224764⟩,
  ⟨3970179,4224678⟩,
  ⟨3970088,4224592⟩,
  ⟨3969997,4224507⟩,
  ⟨3969906,4224421⟩,
  ⟨3969815,4224335⟩,
  ⟨3969724,4224249⟩
]

theorem screenA387000Block05216_05248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05216 screenA387000Boundary05248 screenA387000Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5216 screenA387000Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05248_05280 : List CellEndpoint := [
  ⟨3969633,4224163⟩,
  ⟨3969543,4224077⟩,
  ⟨3969452,4223991⟩,
  ⟨3969361,4223906⟩,
  ⟨3969270,4223820⟩,
  ⟨3969180,4223734⟩,
  ⟨3969089,4223648⟩,
  ⟨3968998,4223563⟩,
  ⟨3968907,4223477⟩,
  ⟨3968817,4223391⟩,
  ⟨3968726,4223305⟩,
  ⟨3968635,4223220⟩,
  ⟨3968545,4223134⟩,
  ⟨3968454,4223048⟩,
  ⟨3968363,4222963⟩,
  ⟨3968273,4222877⟩,
  ⟨3968182,4222792⟩,
  ⟨3968092,4222706⟩,
  ⟨3968001,4222620⟩,
  ⟨3967911,4222535⟩,
  ⟨3967820,4222449⟩,
  ⟨3967730,4222364⟩,
  ⟨3967639,4222278⟩,
  ⟨3967549,4222193⟩,
  ⟨3967458,4222107⟩,
  ⟨3967368,4222022⟩,
  ⟨3967277,4221936⟩,
  ⟨3967187,4221851⟩,
  ⟨3967096,4221765⟩,
  ⟨3967006,4221680⟩,
  ⟨3966916,4221595⟩,
  ⟨3966825,4221509⟩
]

theorem screenA387000Block05248_05280 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05248 screenA387000Boundary05280 screenA387000Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5248 screenA387000Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05280_05312 : List CellEndpoint := [
  ⟨3966735,4221424⟩,
  ⟨3966645,4221338⟩,
  ⟨3966554,4221253⟩,
  ⟨3966464,4221168⟩,
  ⟨3966374,4221082⟩,
  ⟨3966283,4220997⟩,
  ⟨3966193,4220912⟩,
  ⟨3966103,4220827⟩,
  ⟨3966013,4220741⟩,
  ⟨3965923,4220656⟩,
  ⟨3965832,4220571⟩,
  ⟨3965742,4220486⟩,
  ⟨3965652,4220400⟩,
  ⟨3965562,4220315⟩,
  ⟨3965472,4220230⟩,
  ⟨3965382,4220145⟩,
  ⟨3965292,4220060⟩,
  ⟨3965201,4219975⟩,
  ⟨3965111,4219890⟩,
  ⟨3965021,4219804⟩,
  ⟨3964931,4219719⟩,
  ⟨3964841,4219634⟩,
  ⟨3964751,4219549⟩,
  ⟨3964661,4219464⟩,
  ⟨3964571,4219379⟩,
  ⟨3964481,4219294⟩,
  ⟨3964391,4219209⟩,
  ⟨3964301,4219124⟩,
  ⟨3964212,4219039⟩,
  ⟨3964122,4218954⟩,
  ⟨3964032,4218869⟩,
  ⟨3963942,4218784⟩
]

theorem screenA387000Block05280_05312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05280 screenA387000Boundary05312 screenA387000Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5280 screenA387000Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05312_05344 : List CellEndpoint := [
  ⟨3963852,4218699⟩,
  ⟨3963762,4218615⟩,
  ⟨3963672,4218530⟩,
  ⟨3963583,4218445⟩,
  ⟨3963493,4218360⟩,
  ⟨3963403,4218275⟩,
  ⟨3963313,4218190⟩,
  ⟨3963223,4218106⟩,
  ⟨3963134,4218021⟩,
  ⟨3963044,4217936⟩,
  ⟨3962954,4217851⟩,
  ⟨3962865,4217766⟩,
  ⟨3962775,4217682⟩,
  ⟨3962685,4217597⟩,
  ⟨3962596,4217512⟩,
  ⟨3962506,4217428⟩,
  ⟨3962416,4217343⟩,
  ⟨3962327,4217258⟩,
  ⟨3962237,4217174⟩,
  ⟨3962148,4217089⟩,
  ⟨3962058,4217004⟩,
  ⟨3961969,4216920⟩,
  ⟨3961879,4216835⟩,
  ⟨3961789,4216751⟩,
  ⟨3961700,4216666⟩,
  ⟨3961611,4216581⟩,
  ⟨3961521,4216497⟩,
  ⟨3961432,4216412⟩,
  ⟨3961342,4216328⟩,
  ⟨3961253,4216243⟩,
  ⟨3961163,4216159⟩,
  ⟨3961074,4216074⟩
]

theorem screenA387000Block05312_05344 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05312 screenA387000Boundary05344 screenA387000Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5312 screenA387000Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05344_05376 : List CellEndpoint := [
  ⟨3960985,4215990⟩,
  ⟨3960895,4215905⟩,
  ⟨3960806,4215821⟩,
  ⟨3960716,4215737⟩,
  ⟨3960627,4215652⟩,
  ⟨3960538,4215568⟩,
  ⟨3960449,4215484⟩,
  ⟨3960359,4215399⟩,
  ⟨3960270,4215315⟩,
  ⟨3960181,4215230⟩,
  ⟨3960092,4215146⟩,
  ⟨3960002,4215062⟩,
  ⟨3959913,4214978⟩,
  ⟨3959824,4214893⟩,
  ⟨3959735,4214809⟩,
  ⟨3959646,4214725⟩,
  ⟨3959556,4214641⟩,
  ⟨3959467,4214556⟩,
  ⟨3959378,4214472⟩,
  ⟨3959289,4214388⟩,
  ⟨3959200,4214304⟩,
  ⟨3959111,4214220⟩,
  ⟨3959022,4214136⟩,
  ⟨3958933,4214051⟩,
  ⟨3958844,4213967⟩,
  ⟨3958755,4213883⟩,
  ⟨3958666,4213799⟩,
  ⟨3958577,4213715⟩,
  ⟨3958488,4213631⟩,
  ⟨3958399,4213547⟩,
  ⟨3958310,4213463⟩,
  ⟨3958221,4213379⟩
]

theorem screenA387000Block05344_05376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05344 screenA387000Boundary05376 screenA387000Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5344 screenA387000Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05376_05408 : List CellEndpoint := [
  ⟨3958132,4213295⟩,
  ⟨3958043,4213211⟩,
  ⟨3957954,4213127⟩,
  ⟨3957866,4213043⟩,
  ⟨3957777,4212959⟩,
  ⟨3957688,4212875⟩,
  ⟨3957599,4212791⟩,
  ⟨3957510,4212707⟩,
  ⟨3957421,4212623⟩,
  ⟨3957333,4212540⟩,
  ⟨3957244,4212456⟩,
  ⟨3957155,4212372⟩,
  ⟨3957066,4212288⟩,
  ⟨3956978,4212204⟩,
  ⟨3956889,4212120⟩,
  ⟨3956800,4212037⟩,
  ⟨3956712,4211953⟩,
  ⟨3956623,4211869⟩,
  ⟨3956534,4211785⟩,
  ⟨3956446,4211702⟩,
  ⟨3956357,4211618⟩,
  ⟨3956269,4211534⟩,
  ⟨3956180,4211451⟩,
  ⟨3956091,4211367⟩,
  ⟨3956003,4211283⟩,
  ⟨3955914,4211200⟩,
  ⟨3955826,4211116⟩,
  ⟨3955737,4211032⟩,
  ⟨3955649,4210949⟩,
  ⟨3955560,4210865⟩,
  ⟨3955472,4210782⟩,
  ⟨3955383,4210698⟩
]

theorem screenA387000Block05376_05408 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05376 screenA387000Boundary05408 screenA387000Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5376 screenA387000Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05408_05440 : List CellEndpoint := [
  ⟨3955295,4210614⟩,
  ⟨3955206,4210531⟩,
  ⟨3955118,4210447⟩,
  ⟨3955030,4210364⟩,
  ⟨3954941,4210280⟩,
  ⟨3954853,4210197⟩,
  ⟨3954765,4210113⟩,
  ⟨3954676,4210030⟩,
  ⟨3954588,4209947⟩,
  ⟨3954500,4209863⟩,
  ⟨3954411,4209780⟩,
  ⟨3954323,4209696⟩,
  ⟨3954235,4209613⟩,
  ⟨3954147,4209530⟩,
  ⟨3954058,4209446⟩,
  ⟨3953970,4209363⟩,
  ⟨3953882,4209280⟩,
  ⟨3953794,4209196⟩,
  ⟨3953706,4209113⟩,
  ⟨3953617,4209030⟩,
  ⟨3953529,4208946⟩,
  ⟨3953441,4208863⟩,
  ⟨3953353,4208780⟩,
  ⟨3953265,4208697⟩,
  ⟨3953177,4208613⟩,
  ⟨3953089,4208530⟩,
  ⟨3953001,4208447⟩,
  ⟨3952913,4208364⟩,
  ⟨3952825,4208281⟩,
  ⟨3952737,4208198⟩,
  ⟨3952648,4208114⟩,
  ⟨3952561,4208031⟩
]

theorem screenA387000Block05408_05440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05408 screenA387000Boundary05440 screenA387000Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5408 screenA387000Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05440_05472 : List CellEndpoint := [
  ⟨3952473,4207948⟩,
  ⟨3952385,4207865⟩,
  ⟨3952297,4207782⟩,
  ⟨3952209,4207699⟩,
  ⟨3952121,4207616⟩,
  ⟨3952033,4207533⟩,
  ⟨3951945,4207450⟩,
  ⟨3951857,4207367⟩,
  ⟨3951769,4207284⟩,
  ⟨3951681,4207201⟩,
  ⟨3951594,4207118⟩,
  ⟨3951506,4207035⟩,
  ⟨3951418,4206952⟩,
  ⟨3951330,4206869⟩,
  ⟨3951242,4206786⟩,
  ⟨3951155,4206703⟩,
  ⟨3951067,4206620⟩,
  ⟨3950979,4206538⟩,
  ⟨3950891,4206455⟩,
  ⟨3950804,4206372⟩,
  ⟨3950716,4206289⟩,
  ⟨3950628,4206206⟩,
  ⟨3950541,4206123⟩,
  ⟨3950453,4206041⟩,
  ⟨3950365,4205958⟩,
  ⟨3950278,4205875⟩,
  ⟨3950190,4205792⟩,
  ⟨3950103,4205710⟩,
  ⟨3950015,4205627⟩,
  ⟨3949927,4205544⟩,
  ⟨3949840,4205461⟩,
  ⟨3949752,4205379⟩
]

theorem screenA387000Block05440_05472 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05440 screenA387000Boundary05472 screenA387000Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5440 screenA387000Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05472_05504 : List CellEndpoint := [
  ⟨3949665,4205296⟩,
  ⟨3949577,4205213⟩,
  ⟨3949490,4205131⟩,
  ⟨3949402,4205048⟩,
  ⟨3949315,4204966⟩,
  ⟨3949227,4204883⟩,
  ⟨3949140,4204800⟩,
  ⟨3949053,4204718⟩,
  ⟨3948965,4204635⟩,
  ⟨3948878,4204553⟩,
  ⟨3948790,4204470⟩,
  ⟨3948703,4204388⟩,
  ⟨3948616,4204305⟩,
  ⟨3948528,4204223⟩,
  ⟨3948441,4204140⟩,
  ⟨3948354,4204058⟩,
  ⟨3948266,4203975⟩,
  ⟨3948179,4203893⟩,
  ⟨3948092,4203810⟩,
  ⟨3948005,4203728⟩,
  ⟨3947917,4203646⟩,
  ⟨3947830,4203563⟩,
  ⟨3947743,4203481⟩,
  ⟨3947656,4203398⟩,
  ⟨3947568,4203316⟩,
  ⟨3947481,4203234⟩,
  ⟨3947394,4203152⟩,
  ⟨3947307,4203069⟩,
  ⟨3947220,4202987⟩,
  ⟨3947133,4202905⟩,
  ⟨3947046,4202822⟩,
  ⟨3946959,4202740⟩
]

theorem screenA387000Block05472_05504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05472 screenA387000Boundary05504 screenA387000Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5472 screenA387000Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05504_05536 : List CellEndpoint := [
  ⟨3946872,4202658⟩,
  ⟨3946784,4202576⟩,
  ⟨3946697,4202493⟩,
  ⟨3946610,4202411⟩,
  ⟨3946523,4202329⟩,
  ⟨3946436,4202247⟩,
  ⟨3946349,4202165⟩,
  ⟨3946262,4202083⟩,
  ⟨3946175,4202001⟩,
  ⟨3946089,4201918⟩,
  ⟨3946002,4201836⟩,
  ⟨3945915,4201754⟩,
  ⟨3945828,4201672⟩,
  ⟨3945741,4201590⟩,
  ⟨3945654,4201508⟩,
  ⟨3945567,4201426⟩,
  ⟨3945480,4201344⟩,
  ⟨3945394,4201262⟩,
  ⟨3945307,4201180⟩,
  ⟨3945220,4201098⟩,
  ⟨3945133,4201016⟩,
  ⟨3945046,4200934⟩,
  ⟨3944960,4200852⟩,
  ⟨3944873,4200770⟩,
  ⟨3944786,4200688⟩,
  ⟨3944699,4200606⟩,
  ⟨3944613,4200525⟩,
  ⟨3944526,4200443⟩,
  ⟨3944439,4200361⟩,
  ⟨3944353,4200279⟩,
  ⟨3944266,4200197⟩,
  ⟨3944179,4200115⟩
]

theorem screenA387000Block05504_05536 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05504 screenA387000Boundary05536 screenA387000Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5504 screenA387000Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05536_05568 : List CellEndpoint := [
  ⟨3944093,4200034⟩,
  ⟨3944006,4199952⟩,
  ⟨3943920,4199870⟩,
  ⟨3943833,4199788⟩,
  ⟨3943746,4199706⟩,
  ⟨3943660,4199625⟩,
  ⟨3943573,4199543⟩,
  ⟨3943487,4199461⟩,
  ⟨3943400,4199380⟩,
  ⟨3943314,4199298⟩,
  ⟨3943227,4199216⟩,
  ⟨3943141,4199135⟩,
  ⟨3943054,4199053⟩,
  ⟨3942968,4198971⟩,
  ⟨3942881,4198890⟩,
  ⟨3942795,4198808⟩,
  ⟨3942709,4198726⟩,
  ⟨3942622,4198645⟩,
  ⟨3942536,4198563⟩,
  ⟨3942450,4198482⟩,
  ⟨3942363,4198400⟩,
  ⟨3942277,4198319⟩,
  ⟨3942191,4198237⟩,
  ⟨3942104,4198156⟩,
  ⟨3942018,4198074⟩,
  ⟨3941932,4197993⟩,
  ⟨3941845,4197911⟩,
  ⟨3941759,4197830⟩,
  ⟨3941673,4197748⟩,
  ⟨3941587,4197667⟩,
  ⟨3941500,4197586⟩,
  ⟨3941414,4197504⟩
]

theorem screenA387000Block05536_05568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05536 screenA387000Boundary05568 screenA387000Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5536 screenA387000Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05568_05600 : List CellEndpoint := [
  ⟨3941328,4197423⟩,
  ⟨3941242,4197341⟩,
  ⟨3941156,4197260⟩,
  ⟨3941070,4197179⟩,
  ⟨3940984,4197097⟩,
  ⟨3940897,4197016⟩,
  ⟨3940811,4196935⟩,
  ⟨3940725,4196854⟩,
  ⟨3940639,4196772⟩,
  ⟨3940553,4196691⟩,
  ⟨3940467,4196610⟩,
  ⟨3940381,4196528⟩,
  ⟨3940295,4196447⟩,
  ⟨3940209,4196366⟩,
  ⟨3940123,4196285⟩,
  ⟨3940037,4196204⟩,
  ⟨3939951,4196123⟩,
  ⟨3939865,4196041⟩,
  ⟨3939779,4195960⟩,
  ⟨3939693,4195879⟩,
  ⟨3939607,4195798⟩,
  ⟨3939521,4195717⟩,
  ⟨3939436,4195636⟩,
  ⟨3939350,4195555⟩,
  ⟨3939264,4195474⟩,
  ⟨3939178,4195393⟩,
  ⟨3939092,4195312⟩,
  ⟨3939006,4195231⟩,
  ⟨3938921,4195149⟩,
  ⟨3938835,4195068⟩,
  ⟨3938749,4194988⟩,
  ⟨3938663,4194907⟩
]

theorem screenA387000Block05568_05600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05568 screenA387000Boundary05600 screenA387000Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5568 screenA387000Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05600_05632 : List CellEndpoint := [
  ⟨3938577,4194826⟩,
  ⟨3938492,4194745⟩,
  ⟨3938406,4194664⟩,
  ⟨3938320,4194583⟩,
  ⟨3938235,4194502⟩,
  ⟨3938149,4194421⟩,
  ⟨3938063,4194340⟩,
  ⟨3937978,4194259⟩,
  ⟨3937892,4194178⟩,
  ⟨3937806,4194098⟩,
  ⟨3937721,4194017⟩,
  ⟨3937635,4193936⟩,
  ⟨3937550,4193855⟩,
  ⟨3937464,4193774⟩,
  ⟨3937378,4193693⟩,
  ⟨3937293,4193613⟩,
  ⟨3937207,4193532⟩,
  ⟨3937122,4193451⟩,
  ⟨3937036,4193371⟩,
  ⟨3936951,4193290⟩,
  ⟨3936865,4193209⟩,
  ⟨3936780,4193128⟩,
  ⟨3936694,4193048⟩,
  ⟨3936609,4192967⟩,
  ⟨3936524,4192886⟩,
  ⟨3936438,4192806⟩,
  ⟨3936353,4192725⟩,
  ⟨3936267,4192645⟩,
  ⟨3936182,4192564⟩,
  ⟨3936097,4192483⟩,
  ⟨3936011,4192403⟩,
  ⟨3935926,4192322⟩
]

theorem screenA387000Block05600_05632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05600 screenA387000Boundary05632 screenA387000Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5600 screenA387000Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05120_05184 : List CellEndpoint := screenA387000Rows05120_05152++screenA387000Rows05152_05184
theorem screenA387000Block05120_05184 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary05184 screenA387000Rows05120_05184 :=
  screenA387000Block05120_05152.append screenA387000Block05152_05184

def screenA387000Rows05184_05248 : List CellEndpoint := screenA387000Rows05184_05216++screenA387000Rows05216_05248
theorem screenA387000Block05184_05248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05184 screenA387000Boundary05248 screenA387000Rows05184_05248 :=
  screenA387000Block05184_05216.append screenA387000Block05216_05248

def screenA387000Rows05120_05248 : List CellEndpoint := screenA387000Rows05120_05184++screenA387000Rows05184_05248
theorem screenA387000Block05120_05248 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary05248 screenA387000Rows05120_05248 :=
  screenA387000Block05120_05184.append screenA387000Block05184_05248

def screenA387000Rows05248_05312 : List CellEndpoint := screenA387000Rows05248_05280++screenA387000Rows05280_05312
theorem screenA387000Block05248_05312 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05248 screenA387000Boundary05312 screenA387000Rows05248_05312 :=
  screenA387000Block05248_05280.append screenA387000Block05280_05312

def screenA387000Rows05312_05376 : List CellEndpoint := screenA387000Rows05312_05344++screenA387000Rows05344_05376
theorem screenA387000Block05312_05376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05312 screenA387000Boundary05376 screenA387000Rows05312_05376 :=
  screenA387000Block05312_05344.append screenA387000Block05344_05376

def screenA387000Rows05248_05376 : List CellEndpoint := screenA387000Rows05248_05312++screenA387000Rows05312_05376
theorem screenA387000Block05248_05376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05248 screenA387000Boundary05376 screenA387000Rows05248_05376 :=
  screenA387000Block05248_05312.append screenA387000Block05312_05376

def screenA387000Rows05120_05376 : List CellEndpoint := screenA387000Rows05120_05248++screenA387000Rows05248_05376
theorem screenA387000Block05120_05376 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary05376 screenA387000Rows05120_05376 :=
  screenA387000Block05120_05248.append screenA387000Block05248_05376

def screenA387000Rows05376_05440 : List CellEndpoint := screenA387000Rows05376_05408++screenA387000Rows05408_05440
theorem screenA387000Block05376_05440 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05376 screenA387000Boundary05440 screenA387000Rows05376_05440 :=
  screenA387000Block05376_05408.append screenA387000Block05408_05440

def screenA387000Rows05440_05504 : List CellEndpoint := screenA387000Rows05440_05472++screenA387000Rows05472_05504
theorem screenA387000Block05440_05504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05440 screenA387000Boundary05504 screenA387000Rows05440_05504 :=
  screenA387000Block05440_05472.append screenA387000Block05472_05504

def screenA387000Rows05376_05504 : List CellEndpoint := screenA387000Rows05376_05440++screenA387000Rows05440_05504
theorem screenA387000Block05376_05504 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05376 screenA387000Boundary05504 screenA387000Rows05376_05504 :=
  screenA387000Block05376_05440.append screenA387000Block05440_05504

def screenA387000Rows05504_05568 : List CellEndpoint := screenA387000Rows05504_05536++screenA387000Rows05536_05568
theorem screenA387000Block05504_05568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05504 screenA387000Boundary05568 screenA387000Rows05504_05568 :=
  screenA387000Block05504_05536.append screenA387000Block05536_05568

def screenA387000Rows05568_05632 : List CellEndpoint := screenA387000Rows05568_05600++screenA387000Rows05600_05632
theorem screenA387000Block05568_05632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05568 screenA387000Boundary05632 screenA387000Rows05568_05632 :=
  screenA387000Block05568_05600.append screenA387000Block05600_05632

def screenA387000Rows05504_05632 : List CellEndpoint := screenA387000Rows05504_05568++screenA387000Rows05568_05632
theorem screenA387000Block05504_05632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05504 screenA387000Boundary05632 screenA387000Rows05504_05632 :=
  screenA387000Block05504_05568.append screenA387000Block05568_05632

def screenA387000Rows05376_05632 : List CellEndpoint := screenA387000Rows05376_05504++screenA387000Rows05504_05632
theorem screenA387000Block05376_05632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05376 screenA387000Boundary05632 screenA387000Rows05376_05632 :=
  screenA387000Block05376_05504.append screenA387000Block05504_05632

def screenA387000Rows05120_05632 : List CellEndpoint := screenA387000Rows05120_05376++screenA387000Rows05376_05632
theorem screenA387000Block05120_05632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05120 screenA387000Boundary05632 screenA387000Rows05120_05632 :=
  screenA387000Block05120_05376.append screenA387000Block05376_05632

end V8.RealModel.ScreenGrid
