import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows05120_05152 : List CellEndpoint := [
  ⟨3867292,4127544⟩,
  ⟨3867196,4127455⟩,
  ⟨3867101,4127365⟩,
  ⟨3867006,4127275⟩,
  ⟨3866911,4127185⟩,
  ⟨3866815,4127095⟩,
  ⟨3866720,4127006⟩,
  ⟨3866625,4126916⟩,
  ⟨3866530,4126826⟩,
  ⟨3866435,4126736⟩,
  ⟨3866339,4126647⟩,
  ⟨3866244,4126557⟩,
  ⟨3866149,4126467⟩,
  ⟨3866054,4126378⟩,
  ⟨3865959,4126288⟩,
  ⟨3865864,4126198⟩,
  ⟨3865769,4126109⟩,
  ⟨3865674,4126019⟩,
  ⟨3865579,4125930⟩,
  ⟨3865484,4125840⟩,
  ⟨3865389,4125750⟩,
  ⟨3865294,4125661⟩,
  ⟨3865199,4125571⟩,
  ⟨3865104,4125482⟩,
  ⟨3865009,4125392⟩,
  ⟨3864914,4125303⟩,
  ⟨3864819,4125213⟩,
  ⟨3864724,4125124⟩,
  ⟨3864629,4125035⟩,
  ⟨3864535,4124945⟩,
  ⟨3864440,4124856⟩,
  ⟨3864345,4124766⟩
]

theorem screenA247400Block05120_05152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary05152 screenA247400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5120 screenA247400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05152_05184 : List CellEndpoint := [
  ⟨3864250,4124677⟩,
  ⟨3864155,4124588⟩,
  ⟨3864061,4124498⟩,
  ⟨3863966,4124409⟩,
  ⟨3863871,4124320⟩,
  ⟨3863776,4124231⟩,
  ⟨3863682,4124141⟩,
  ⟨3863587,4124052⟩,
  ⟨3863492,4123963⟩,
  ⟨3863398,4123874⟩,
  ⟨3863303,4123784⟩,
  ⟨3863209,4123695⟩,
  ⟨3863114,4123606⟩,
  ⟨3863019,4123517⟩,
  ⟨3862925,4123428⟩,
  ⟨3862830,4123339⟩,
  ⟨3862736,4123249⟩,
  ⟨3862641,4123160⟩,
  ⟨3862547,4123071⟩,
  ⟨3862452,4122982⟩,
  ⟨3862358,4122893⟩,
  ⟨3862263,4122804⟩,
  ⟨3862169,4122715⟩,
  ⟨3862074,4122626⟩,
  ⟨3861980,4122537⟩,
  ⟨3861886,4122448⟩,
  ⟨3861791,4122359⟩,
  ⟨3861697,4122270⟩,
  ⟨3861603,4122181⟩,
  ⟨3861508,4122092⟩,
  ⟨3861414,4122004⟩,
  ⟨3861320,4121915⟩
]

theorem screenA247400Block05152_05184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05152 screenA247400Boundary05184 screenA247400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5152 screenA247400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05184_05216 : List CellEndpoint := [
  ⟨3861225,4121826⟩,
  ⟨3861131,4121737⟩,
  ⟨3861037,4121648⟩,
  ⟨3860943,4121559⟩,
  ⟨3860849,4121470⟩,
  ⟨3860754,4121382⟩,
  ⟨3860660,4121293⟩,
  ⟨3860566,4121204⟩,
  ⟨3860472,4121115⟩,
  ⟨3860378,4121027⟩,
  ⟨3860284,4120938⟩,
  ⟨3860189,4120849⟩,
  ⟨3860095,4120761⟩,
  ⟨3860001,4120672⟩,
  ⟨3859907,4120583⟩,
  ⟨3859813,4120495⟩,
  ⟨3859719,4120406⟩,
  ⟨3859625,4120317⟩,
  ⟨3859531,4120229⟩,
  ⟨3859437,4120140⟩,
  ⟨3859343,4120052⟩,
  ⟨3859249,4119963⟩,
  ⟨3859155,4119875⟩,
  ⟨3859062,4119786⟩,
  ⟨3858968,4119698⟩,
  ⟨3858874,4119609⟩,
  ⟨3858780,4119521⟩,
  ⟨3858686,4119432⟩,
  ⟨3858592,4119344⟩,
  ⟨3858498,4119255⟩,
  ⟨3858405,4119167⟩,
  ⟨3858311,4119079⟩
]

theorem screenA247400Block05184_05216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05184 screenA247400Boundary05216 screenA247400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5184 screenA247400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05216_05248 : List CellEndpoint := [
  ⟨3858217,4118990⟩,
  ⟨3858123,4118902⟩,
  ⟨3858030,4118814⟩,
  ⟨3857936,4118725⟩,
  ⟨3857842,4118637⟩,
  ⟨3857748,4118549⟩,
  ⟨3857655,4118460⟩,
  ⟨3857561,4118372⟩,
  ⟨3857468,4118284⟩,
  ⟨3857374,4118196⟩,
  ⟨3857280,4118107⟩,
  ⟨3857187,4118019⟩,
  ⟨3857093,4117931⟩,
  ⟨3857000,4117843⟩,
  ⟨3856906,4117755⟩,
  ⟨3856813,4117666⟩,
  ⟨3856719,4117578⟩,
  ⟨3856626,4117490⟩,
  ⟨3856532,4117402⟩,
  ⟨3856439,4117314⟩,
  ⟨3856345,4117226⟩,
  ⟨3856252,4117138⟩,
  ⟨3856158,4117050⟩,
  ⟨3856065,4116962⟩,
  ⟨3855972,4116874⟩,
  ⟨3855878,4116786⟩,
  ⟨3855785,4116698⟩,
  ⟨3855691,4116610⟩,
  ⟨3855598,4116522⟩,
  ⟨3855505,4116434⟩,
  ⟨3855412,4116346⟩,
  ⟨3855318,4116258⟩
]

theorem screenA247400Block05216_05248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05216 screenA247400Boundary05248 screenA247400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5216 screenA247400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05248_05280 : List CellEndpoint := [
  ⟨3855225,4116170⟩,
  ⟨3855132,4116082⟩,
  ⟨3855039,4115995⟩,
  ⟨3854945,4115907⟩,
  ⟨3854852,4115819⟩,
  ⟨3854759,4115731⟩,
  ⟨3854666,4115643⟩,
  ⟨3854573,4115555⟩,
  ⟨3854480,4115468⟩,
  ⟨3854386,4115380⟩,
  ⟨3854293,4115292⟩,
  ⟨3854200,4115204⟩,
  ⟨3854107,4115117⟩,
  ⟨3854014,4115029⟩,
  ⟨3853921,4114941⟩,
  ⟨3853828,4114854⟩,
  ⟨3853735,4114766⟩,
  ⟨3853642,4114678⟩,
  ⟨3853549,4114591⟩,
  ⟨3853456,4114503⟩,
  ⟨3853363,4114416⟩,
  ⟨3853270,4114328⟩,
  ⟨3853177,4114241⟩,
  ⟨3853084,4114153⟩,
  ⟨3852992,4114065⟩,
  ⟨3852899,4113978⟩,
  ⟨3852806,4113890⟩,
  ⟨3852713,4113803⟩,
  ⟨3852620,4113715⟩,
  ⟨3852527,4113628⟩,
  ⟨3852435,4113541⟩,
  ⟨3852342,4113453⟩
]

theorem screenA247400Block05248_05280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05248 screenA247400Boundary05280 screenA247400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5248 screenA247400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05280_05312 : List CellEndpoint := [
  ⟨3852249,4113366⟩,
  ⟨3852156,4113278⟩,
  ⟨3852064,4113191⟩,
  ⟨3851971,4113104⟩,
  ⟨3851878,4113016⟩,
  ⟨3851785,4112929⟩,
  ⟨3851693,4112842⟩,
  ⟨3851600,4112754⟩,
  ⟨3851507,4112667⟩,
  ⟨3851415,4112580⟩,
  ⟨3851322,4112492⟩,
  ⟨3851230,4112405⟩,
  ⟨3851137,4112318⟩,
  ⟨3851045,4112231⟩,
  ⟨3850952,4112144⟩,
  ⟨3850859,4112056⟩,
  ⟨3850767,4111969⟩,
  ⟨3850674,4111882⟩,
  ⟨3850582,4111795⟩,
  ⟨3850490,4111708⟩,
  ⟨3850397,4111621⟩,
  ⟨3850305,4111534⟩,
  ⟨3850212,4111446⟩,
  ⟨3850120,4111359⟩,
  ⟨3850027,4111272⟩,
  ⟨3849935,4111185⟩,
  ⟨3849843,4111098⟩,
  ⟨3849750,4111011⟩,
  ⟨3849658,4110924⟩,
  ⟨3849566,4110837⟩,
  ⟨3849473,4110750⟩,
  ⟨3849381,4110663⟩
]

theorem screenA247400Block05280_05312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05280 screenA247400Boundary05312 screenA247400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5280 screenA247400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05312_05344 : List CellEndpoint := [
  ⟨3849289,4110576⟩,
  ⟨3849197,4110489⟩,
  ⟨3849104,4110403⟩,
  ⟨3849012,4110316⟩,
  ⟨3848920,4110229⟩,
  ⟨3848828,4110142⟩,
  ⟨3848736,4110055⟩,
  ⟨3848643,4109968⟩,
  ⟨3848551,4109881⟩,
  ⟨3848459,4109795⟩,
  ⟨3848367,4109708⟩,
  ⟨3848275,4109621⟩,
  ⟨3848183,4109534⟩,
  ⟨3848091,4109448⟩,
  ⟨3847999,4109361⟩,
  ⟨3847907,4109274⟩,
  ⟨3847815,4109187⟩,
  ⟨3847723,4109101⟩,
  ⟨3847631,4109014⟩,
  ⟨3847539,4108927⟩,
  ⟨3847447,4108841⟩,
  ⟨3847355,4108754⟩,
  ⟨3847263,4108667⟩,
  ⟨3847171,4108581⟩,
  ⟨3847079,4108494⟩,
  ⟨3846987,4108408⟩,
  ⟨3846895,4108321⟩,
  ⟨3846803,4108235⟩,
  ⟨3846712,4108148⟩,
  ⟨3846620,4108062⟩,
  ⟨3846528,4107975⟩,
  ⟨3846436,4107889⟩
]

theorem screenA247400Block05312_05344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05312 screenA247400Boundary05344 screenA247400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5312 screenA247400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05344_05376 : List CellEndpoint := [
  ⟨3846344,4107802⟩,
  ⟨3846253,4107716⟩,
  ⟨3846161,4107629⟩,
  ⟨3846069,4107543⟩,
  ⟨3845977,4107456⟩,
  ⟨3845886,4107370⟩,
  ⟨3845794,4107284⟩,
  ⟨3845702,4107197⟩,
  ⟨3845611,4107111⟩,
  ⟨3845519,4107025⟩,
  ⟨3845427,4106938⟩,
  ⟨3845336,4106852⟩,
  ⟨3845244,4106766⟩,
  ⟨3845153,4106679⟩,
  ⟨3845061,4106593⟩,
  ⟨3844969,4106507⟩,
  ⟨3844878,4106421⟩,
  ⟨3844786,4106334⟩,
  ⟨3844695,4106248⟩,
  ⟨3844603,4106162⟩,
  ⟨3844512,4106076⟩,
  ⟨3844420,4105990⟩,
  ⟨3844329,4105903⟩,
  ⟨3844238,4105817⟩,
  ⟨3844146,4105731⟩,
  ⟨3844055,4105645⟩,
  ⟨3843963,4105559⟩,
  ⟨3843872,4105473⟩,
  ⟨3843781,4105387⟩,
  ⟨3843689,4105301⟩,
  ⟨3843598,4105215⟩,
  ⟨3843507,4105129⟩
]

theorem screenA247400Block05344_05376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05344 screenA247400Boundary05376 screenA247400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5344 screenA247400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05376_05408 : List CellEndpoint := [
  ⟨3843415,4105043⟩,
  ⟨3843324,4104957⟩,
  ⟨3843233,4104871⟩,
  ⟨3843142,4104785⟩,
  ⟨3843050,4104699⟩,
  ⟨3842959,4104613⟩,
  ⟨3842868,4104527⟩,
  ⟨3842777,4104441⟩,
  ⟨3842686,4104355⟩,
  ⟨3842594,4104269⟩,
  ⟨3842503,4104183⟩,
  ⟨3842412,4104098⟩,
  ⟨3842321,4104012⟩,
  ⟨3842230,4103926⟩,
  ⟨3842139,4103840⟩,
  ⟨3842048,4103754⟩,
  ⟨3841957,4103669⟩,
  ⟨3841866,4103583⟩,
  ⟨3841775,4103497⟩,
  ⟨3841684,4103411⟩,
  ⟨3841593,4103326⟩,
  ⟨3841502,4103240⟩,
  ⟨3841411,4103154⟩,
  ⟨3841320,4103069⟩,
  ⟨3841229,4102983⟩,
  ⟨3841138,4102897⟩,
  ⟨3841047,4102812⟩,
  ⟨3840956,4102726⟩,
  ⟨3840865,4102640⟩,
  ⟨3840774,4102555⟩,
  ⟨3840683,4102469⟩,
  ⟨3840593,4102384⟩
]

theorem screenA247400Block05376_05408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05376 screenA247400Boundary05408 screenA247400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5376 screenA247400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05408_05440 : List CellEndpoint := [
  ⟨3840502,4102298⟩,
  ⟨3840411,4102213⟩,
  ⟨3840320,4102127⟩,
  ⟨3840229,4102041⟩,
  ⟨3840139,4101956⟩,
  ⟨3840048,4101871⟩,
  ⟨3839957,4101785⟩,
  ⟨3839866,4101700⟩,
  ⟨3839776,4101614⟩,
  ⟨3839685,4101529⟩,
  ⟨3839594,4101443⟩,
  ⟨3839504,4101358⟩,
  ⟨3839413,4101273⟩,
  ⟨3839322,4101187⟩,
  ⟨3839232,4101102⟩,
  ⟨3839141,4101017⟩,
  ⟨3839051,4100931⟩,
  ⟨3838960,4100846⟩,
  ⟨3838869,4100761⟩,
  ⟨3838779,4100675⟩,
  ⟨3838688,4100590⟩,
  ⟨3838598,4100505⟩,
  ⟨3838507,4100420⟩,
  ⟨3838417,4100334⟩,
  ⟨3838326,4100249⟩,
  ⟨3838236,4100164⟩,
  ⟨3838146,4100079⟩,
  ⟨3838055,4099994⟩,
  ⟨3837965,4099908⟩,
  ⟨3837874,4099823⟩,
  ⟨3837784,4099738⟩,
  ⟨3837694,4099653⟩
]

theorem screenA247400Block05408_05440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05408 screenA247400Boundary05440 screenA247400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5408 screenA247400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05440_05472 : List CellEndpoint := [
  ⟨3837603,4099568⟩,
  ⟨3837513,4099483⟩,
  ⟨3837423,4099398⟩,
  ⟨3837332,4099313⟩,
  ⟨3837242,4099228⟩,
  ⟨3837152,4099143⟩,
  ⟨3837061,4099058⟩,
  ⟨3836971,4098973⟩,
  ⟨3836881,4098888⟩,
  ⟨3836791,4098803⟩,
  ⟨3836701,4098718⟩,
  ⟨3836610,4098633⟩,
  ⟨3836520,4098548⟩,
  ⟨3836430,4098463⟩,
  ⟨3836340,4098378⟩,
  ⟨3836250,4098293⟩,
  ⟨3836160,4098208⟩,
  ⟨3836070,4098123⟩,
  ⟨3835979,4098039⟩,
  ⟨3835889,4097954⟩,
  ⟨3835799,4097869⟩,
  ⟨3835709,4097784⟩,
  ⟨3835619,4097699⟩,
  ⟨3835529,4097615⟩,
  ⟨3835439,4097530⟩,
  ⟨3835349,4097445⟩,
  ⟨3835259,4097360⟩,
  ⟨3835169,4097276⟩,
  ⟨3835079,4097191⟩,
  ⟨3834989,4097106⟩,
  ⟨3834900,4097021⟩,
  ⟨3834810,4096937⟩
]

theorem screenA247400Block05440_05472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05440 screenA247400Boundary05472 screenA247400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5440 screenA247400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05472_05504 : List CellEndpoint := [
  ⟨3834720,4096852⟩,
  ⟨3834630,4096768⟩,
  ⟨3834540,4096683⟩,
  ⟨3834450,4096598⟩,
  ⟨3834360,4096514⟩,
  ⟨3834271,4096429⟩,
  ⟨3834181,4096345⟩,
  ⟨3834091,4096260⟩,
  ⟨3834001,4096175⟩,
  ⟨3833911,4096091⟩,
  ⟨3833822,4096006⟩,
  ⟨3833732,4095922⟩,
  ⟨3833642,4095837⟩,
  ⟨3833553,4095753⟩,
  ⟨3833463,4095668⟩,
  ⟨3833373,4095584⟩,
  ⟨3833284,4095500⟩,
  ⟨3833194,4095415⟩,
  ⟨3833104,4095331⟩,
  ⟨3833015,4095246⟩,
  ⟨3832925,4095162⟩,
  ⟨3832836,4095078⟩,
  ⟨3832746,4094993⟩,
  ⟨3832656,4094909⟩,
  ⟨3832567,4094825⟩,
  ⟨3832477,4094740⟩,
  ⟨3832388,4094656⟩,
  ⟨3832298,4094572⟩,
  ⟨3832209,4094488⟩,
  ⟨3832119,4094403⟩,
  ⟨3832030,4094319⟩,
  ⟨3831940,4094235⟩
]

theorem screenA247400Block05472_05504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05472 screenA247400Boundary05504 screenA247400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5472 screenA247400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05504_05536 : List CellEndpoint := [
  ⟨3831851,4094151⟩,
  ⟨3831762,4094066⟩,
  ⟨3831672,4093982⟩,
  ⟨3831583,4093898⟩,
  ⟨3831493,4093814⟩,
  ⟨3831404,4093730⟩,
  ⟨3831315,4093646⟩,
  ⟨3831225,4093562⟩,
  ⟨3831136,4093477⟩,
  ⟨3831047,4093393⟩,
  ⟨3830958,4093309⟩,
  ⟨3830868,4093225⟩,
  ⟨3830779,4093141⟩,
  ⟨3830690,4093057⟩,
  ⟨3830601,4092973⟩,
  ⟨3830511,4092889⟩,
  ⟨3830422,4092805⟩,
  ⟨3830333,4092721⟩,
  ⟨3830244,4092637⟩,
  ⟨3830155,4092553⟩,
  ⟨3830066,4092469⟩,
  ⟨3829976,4092385⟩,
  ⟨3829887,4092301⟩,
  ⟨3829798,4092218⟩,
  ⟨3829709,4092134⟩,
  ⟨3829620,4092050⟩,
  ⟨3829531,4091966⟩,
  ⟨3829442,4091882⟩,
  ⟨3829353,4091798⟩,
  ⟨3829264,4091714⟩,
  ⟨3829175,4091631⟩,
  ⟨3829086,4091547⟩
]

theorem screenA247400Block05504_05536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05504 screenA247400Boundary05536 screenA247400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5504 screenA247400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05536_05568 : List CellEndpoint := [
  ⟨3828997,4091463⟩,
  ⟨3828908,4091379⟩,
  ⟨3828819,4091296⟩,
  ⟨3828730,4091212⟩,
  ⟨3828641,4091128⟩,
  ⟨3828552,4091044⟩,
  ⟨3828463,4090961⟩,
  ⟨3828375,4090877⟩,
  ⟨3828286,4090793⟩,
  ⟨3828197,4090710⟩,
  ⟨3828108,4090626⟩,
  ⟨3828019,4090543⟩,
  ⟨3827930,4090459⟩,
  ⟨3827842,4090375⟩,
  ⟨3827753,4090292⟩,
  ⟨3827664,4090208⟩,
  ⟨3827575,4090125⟩,
  ⟨3827487,4090041⟩,
  ⟨3827398,4089958⟩,
  ⟨3827309,4089874⟩,
  ⟨3827220,4089791⟩,
  ⟨3827132,4089707⟩,
  ⟨3827043,4089624⟩,
  ⟨3826955,4089540⟩,
  ⟨3826866,4089457⟩,
  ⟨3826777,4089373⟩,
  ⟨3826689,4089290⟩,
  ⟨3826600,4089206⟩,
  ⟨3826512,4089123⟩,
  ⟨3826423,4089040⟩,
  ⟨3826334,4088956⟩,
  ⟨3826246,4088873⟩
]

theorem screenA247400Block05536_05568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05536 screenA247400Boundary05568 screenA247400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5536 screenA247400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05568_05600 : List CellEndpoint := [
  ⟨3826157,4088790⟩,
  ⟨3826069,4088706⟩,
  ⟨3825980,4088623⟩,
  ⟨3825892,4088540⟩,
  ⟨3825803,4088456⟩,
  ⟨3825715,4088373⟩,
  ⟨3825627,4088290⟩,
  ⟨3825538,4088207⟩,
  ⟨3825450,4088123⟩,
  ⟨3825361,4088040⟩,
  ⟨3825273,4087957⟩,
  ⟨3825185,4087874⟩,
  ⟨3825096,4087791⟩,
  ⟨3825008,4087707⟩,
  ⟨3824920,4087624⟩,
  ⟨3824831,4087541⟩,
  ⟨3824743,4087458⟩,
  ⟨3824655,4087375⟩,
  ⟨3824566,4087292⟩,
  ⟨3824478,4087209⟩,
  ⟨3824390,4087126⟩,
  ⟨3824302,4087042⟩,
  ⟨3824213,4086959⟩,
  ⟨3824125,4086876⟩,
  ⟨3824037,4086793⟩,
  ⟨3823949,4086710⟩,
  ⟨3823861,4086627⟩,
  ⟨3823773,4086544⟩,
  ⟨3823684,4086461⟩,
  ⟨3823596,4086378⟩,
  ⟨3823508,4086296⟩,
  ⟨3823420,4086213⟩
]

theorem screenA247400Block05568_05600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05568 screenA247400Boundary05600 screenA247400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5568 screenA247400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05600_05632 : List CellEndpoint := [
  ⟨3823332,4086130⟩,
  ⟨3823244,4086047⟩,
  ⟨3823156,4085964⟩,
  ⟨3823068,4085881⟩,
  ⟨3822980,4085798⟩,
  ⟨3822892,4085715⟩,
  ⟨3822804,4085633⟩,
  ⟨3822716,4085550⟩,
  ⟨3822628,4085467⟩,
  ⟨3822540,4085384⟩,
  ⟨3822452,4085301⟩,
  ⟨3822364,4085219⟩,
  ⟨3822276,4085136⟩,
  ⟨3822188,4085053⟩,
  ⟨3822100,4084970⟩,
  ⟨3822013,4084888⟩,
  ⟨3821925,4084805⟩,
  ⟨3821837,4084722⟩,
  ⟨3821749,4084640⟩,
  ⟨3821661,4084557⟩,
  ⟨3821573,4084474⟩,
  ⟨3821486,4084392⟩,
  ⟨3821398,4084309⟩,
  ⟨3821310,4084226⟩,
  ⟨3821222,4084144⟩,
  ⟨3821135,4084061⟩,
  ⟨3821047,4083979⟩,
  ⟨3820959,4083896⟩,
  ⟨3820872,4083814⟩,
  ⟨3820784,4083731⟩,
  ⟨3820696,4083648⟩,
  ⟨3820609,4083566⟩
]

theorem screenA247400Block05600_05632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05600 screenA247400Boundary05632 screenA247400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 5600 screenA247400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows05120_05184 : List CellEndpoint := screenA247400Rows05120_05152++screenA247400Rows05152_05184
theorem screenA247400Block05120_05184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary05184 screenA247400Rows05120_05184 :=
  screenA247400Block05120_05152.append screenA247400Block05152_05184

def screenA247400Rows05184_05248 : List CellEndpoint := screenA247400Rows05184_05216++screenA247400Rows05216_05248
theorem screenA247400Block05184_05248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05184 screenA247400Boundary05248 screenA247400Rows05184_05248 :=
  screenA247400Block05184_05216.append screenA247400Block05216_05248

def screenA247400Rows05120_05248 : List CellEndpoint := screenA247400Rows05120_05184++screenA247400Rows05184_05248
theorem screenA247400Block05120_05248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary05248 screenA247400Rows05120_05248 :=
  screenA247400Block05120_05184.append screenA247400Block05184_05248

def screenA247400Rows05248_05312 : List CellEndpoint := screenA247400Rows05248_05280++screenA247400Rows05280_05312
theorem screenA247400Block05248_05312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05248 screenA247400Boundary05312 screenA247400Rows05248_05312 :=
  screenA247400Block05248_05280.append screenA247400Block05280_05312

def screenA247400Rows05312_05376 : List CellEndpoint := screenA247400Rows05312_05344++screenA247400Rows05344_05376
theorem screenA247400Block05312_05376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05312 screenA247400Boundary05376 screenA247400Rows05312_05376 :=
  screenA247400Block05312_05344.append screenA247400Block05344_05376

def screenA247400Rows05248_05376 : List CellEndpoint := screenA247400Rows05248_05312++screenA247400Rows05312_05376
theorem screenA247400Block05248_05376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05248 screenA247400Boundary05376 screenA247400Rows05248_05376 :=
  screenA247400Block05248_05312.append screenA247400Block05312_05376

def screenA247400Rows05120_05376 : List CellEndpoint := screenA247400Rows05120_05248++screenA247400Rows05248_05376
theorem screenA247400Block05120_05376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary05376 screenA247400Rows05120_05376 :=
  screenA247400Block05120_05248.append screenA247400Block05248_05376

def screenA247400Rows05376_05440 : List CellEndpoint := screenA247400Rows05376_05408++screenA247400Rows05408_05440
theorem screenA247400Block05376_05440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05376 screenA247400Boundary05440 screenA247400Rows05376_05440 :=
  screenA247400Block05376_05408.append screenA247400Block05408_05440

def screenA247400Rows05440_05504 : List CellEndpoint := screenA247400Rows05440_05472++screenA247400Rows05472_05504
theorem screenA247400Block05440_05504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05440 screenA247400Boundary05504 screenA247400Rows05440_05504 :=
  screenA247400Block05440_05472.append screenA247400Block05472_05504

def screenA247400Rows05376_05504 : List CellEndpoint := screenA247400Rows05376_05440++screenA247400Rows05440_05504
theorem screenA247400Block05376_05504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05376 screenA247400Boundary05504 screenA247400Rows05376_05504 :=
  screenA247400Block05376_05440.append screenA247400Block05440_05504

def screenA247400Rows05504_05568 : List CellEndpoint := screenA247400Rows05504_05536++screenA247400Rows05536_05568
theorem screenA247400Block05504_05568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05504 screenA247400Boundary05568 screenA247400Rows05504_05568 :=
  screenA247400Block05504_05536.append screenA247400Block05536_05568

def screenA247400Rows05568_05632 : List CellEndpoint := screenA247400Rows05568_05600++screenA247400Rows05600_05632
theorem screenA247400Block05568_05632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05568 screenA247400Boundary05632 screenA247400Rows05568_05632 :=
  screenA247400Block05568_05600.append screenA247400Block05600_05632

def screenA247400Rows05504_05632 : List CellEndpoint := screenA247400Rows05504_05568++screenA247400Rows05568_05632
theorem screenA247400Block05504_05632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05504 screenA247400Boundary05632 screenA247400Rows05504_05632 :=
  screenA247400Block05504_05568.append screenA247400Block05568_05632

def screenA247400Rows05376_05632 : List CellEndpoint := screenA247400Rows05376_05504++screenA247400Rows05504_05632
theorem screenA247400Block05376_05632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05376 screenA247400Boundary05632 screenA247400Rows05376_05632 :=
  screenA247400Block05376_05504.append screenA247400Block05504_05632

def screenA247400Rows05120_05632 : List CellEndpoint := screenA247400Rows05120_05376++screenA247400Rows05376_05632
theorem screenA247400Block05120_05632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary05120 screenA247400Boundary05632 screenA247400Rows05120_05632 :=
  screenA247400Block05120_05376.append screenA247400Block05376_05632

end V8.RealModel.ScreenGrid
