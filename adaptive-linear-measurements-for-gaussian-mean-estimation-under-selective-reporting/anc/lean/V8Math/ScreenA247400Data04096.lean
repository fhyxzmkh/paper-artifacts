import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows04096_04128 : List CellEndpoint := [
  ⟨3974813,4229068⟩,
  ⟨3974697,4228959⟩,
  ⟨3974581,4228849⟩,
  ⟨3974465,4228739⟩,
  ⟨3974349,4228629⟩,
  ⟨3974233,4228519⟩,
  ⟨3974117,4228410⟩,
  ⟨3974000,4228300⟩,
  ⟨3973884,4228190⟩,
  ⟨3973769,4228081⟩,
  ⟨3973653,4227971⟩,
  ⟨3973537,4227861⟩,
  ⟨3973421,4227752⟩,
  ⟨3973305,4227642⟩,
  ⟨3973189,4227533⟩,
  ⟨3973073,4227423⟩,
  ⟨3972957,4227314⟩,
  ⟨3972842,4227204⟩,
  ⟨3972726,4227095⟩,
  ⟨3972610,4226985⟩,
  ⟨3972494,4226876⟩,
  ⟨3972379,4226767⟩,
  ⟨3972263,4226657⟩,
  ⟨3972147,4226548⟩,
  ⟨3972032,4226439⟩,
  ⟨3971916,4226329⟩,
  ⟨3971801,4226220⟩,
  ⟨3971685,4226111⟩,
  ⟨3971570,4226002⟩,
  ⟨3971454,4225893⟩,
  ⟨3971339,4225783⟩,
  ⟨3971223,4225674⟩
]

theorem screenA247400Block04096_04128 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary04128 screenA247400Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4096 screenA247400Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04128_04160 : List CellEndpoint := [
  ⟨3971108,4225565⟩,
  ⟨3970993,4225456⟩,
  ⟨3970877,4225347⟩,
  ⟨3970762,4225238⟩,
  ⟨3970647,4225129⟩,
  ⟨3970531,4225020⟩,
  ⟨3970416,4224911⟩,
  ⟨3970301,4224802⟩,
  ⟨3970186,4224693⟩,
  ⟨3970071,4224584⟩,
  ⟨3969955,4224475⟩,
  ⟨3969840,4224367⟩,
  ⟨3969725,4224258⟩,
  ⟨3969610,4224149⟩,
  ⟨3969495,4224040⟩,
  ⟨3969380,4223931⟩,
  ⟨3969265,4223823⟩,
  ⟨3969150,4223714⟩,
  ⟨3969035,4223605⟩,
  ⟨3968920,4223497⟩,
  ⟨3968805,4223388⟩,
  ⟨3968690,4223279⟩,
  ⟨3968575,4223171⟩,
  ⟨3968461,4223062⟩,
  ⟨3968346,4222954⟩,
  ⟨3968231,4222845⟩,
  ⟨3968116,4222737⟩,
  ⟨3968002,4222628⟩,
  ⟨3967887,4222520⟩,
  ⟨3967772,4222411⟩,
  ⟨3967658,4222303⟩,
  ⟨3967543,4222195⟩
]

theorem screenA247400Block04128_04160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04128 screenA247400Boundary04160 screenA247400Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4128 screenA247400Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04160_04192 : List CellEndpoint := [
  ⟨3967428,4222086⟩,
  ⟨3967314,4221978⟩,
  ⟨3967199,4221870⟩,
  ⟨3967085,4221761⟩,
  ⟨3966970,4221653⟩,
  ⟨3966856,4221545⟩,
  ⟨3966741,4221437⟩,
  ⟨3966627,4221329⟩,
  ⟨3966512,4221220⟩,
  ⟨3966398,4221112⟩,
  ⟨3966284,4221004⟩,
  ⟨3966169,4220896⟩,
  ⟨3966055,4220788⟩,
  ⟨3965941,4220680⟩,
  ⟨3965826,4220572⟩,
  ⟨3965712,4220464⟩,
  ⟨3965598,4220356⟩,
  ⟨3965484,4220248⟩,
  ⟨3965370,4220140⟩,
  ⟨3965255,4220032⟩,
  ⟨3965141,4219924⟩,
  ⟨3965027,4219816⟩,
  ⟨3964913,4219709⟩,
  ⟨3964799,4219601⟩,
  ⟨3964685,4219493⟩,
  ⟨3964571,4219385⟩,
  ⟨3964457,4219278⟩,
  ⟨3964343,4219170⟩,
  ⟨3964229,4219062⟩,
  ⟨3964115,4218954⟩,
  ⟨3964001,4218847⟩,
  ⟨3963888,4218739⟩
]

theorem screenA247400Block04160_04192 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04160 screenA247400Boundary04192 screenA247400Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4160 screenA247400Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04192_04224 : List CellEndpoint := [
  ⟨3963774,4218632⟩,
  ⟨3963660,4218524⟩,
  ⟨3963546,4218416⟩,
  ⟨3963432,4218309⟩,
  ⟨3963319,4218201⟩,
  ⟨3963205,4218094⟩,
  ⟨3963091,4217986⟩,
  ⟨3962978,4217879⟩,
  ⟨3962864,4217772⟩,
  ⟨3962750,4217664⟩,
  ⟨3962637,4217557⟩,
  ⟨3962523,4217449⟩,
  ⟨3962410,4217342⟩,
  ⟨3962296,4217235⟩,
  ⟨3962183,4217128⟩,
  ⟨3962069,4217020⟩,
  ⟨3961956,4216913⟩,
  ⟨3961842,4216806⟩,
  ⟨3961729,4216699⟩,
  ⟨3961616,4216592⟩,
  ⟨3961502,4216484⟩,
  ⟨3961389,4216377⟩,
  ⟨3961276,4216270⟩,
  ⟨3961162,4216163⟩,
  ⟨3961049,4216056⟩,
  ⟨3960936,4215949⟩,
  ⟨3960823,4215842⟩,
  ⟨3960709,4215735⟩,
  ⟨3960596,4215628⟩,
  ⟨3960483,4215521⟩,
  ⟨3960370,4215414⟩,
  ⟨3960257,4215307⟩
]

theorem screenA247400Block04192_04224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04192 screenA247400Boundary04224 screenA247400Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4192 screenA247400Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04224_04256 : List CellEndpoint := [
  ⟨3960144,4215201⟩,
  ⟨3960031,4215094⟩,
  ⟨3959918,4214987⟩,
  ⟨3959805,4214880⟩,
  ⟨3959692,4214773⟩,
  ⟨3959579,4214667⟩,
  ⟨3959466,4214560⟩,
  ⟨3959353,4214453⟩,
  ⟨3959240,4214346⟩,
  ⟨3959127,4214240⟩,
  ⟨3959015,4214133⟩,
  ⟨3958902,4214026⟩,
  ⟨3958789,4213920⟩,
  ⟨3958676,4213813⟩,
  ⟨3958564,4213707⟩,
  ⟨3958451,4213600⟩,
  ⟨3958338,4213494⟩,
  ⟨3958226,4213387⟩,
  ⟨3958113,4213281⟩,
  ⟨3958000,4213174⟩,
  ⟨3957888,4213068⟩,
  ⟨3957775,4212962⟩,
  ⟨3957663,4212855⟩,
  ⟨3957550,4212749⟩,
  ⟨3957438,4212643⟩,
  ⟨3957325,4212536⟩,
  ⟨3957213,4212430⟩,
  ⟨3957100,4212324⟩,
  ⟨3956988,4212218⟩,
  ⟨3956876,4212111⟩,
  ⟨3956763,4212005⟩,
  ⟨3956651,4211899⟩
]

theorem screenA247400Block04224_04256 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04224 screenA247400Boundary04256 screenA247400Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4224 screenA247400Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04256_04288 : List CellEndpoint := [
  ⟨3956539,4211793⟩,
  ⟨3956426,4211687⟩,
  ⟨3956314,4211581⟩,
  ⟨3956202,4211475⟩,
  ⟨3956090,4211368⟩,
  ⟨3955977,4211262⟩,
  ⟨3955865,4211156⟩,
  ⟨3955753,4211050⟩,
  ⟨3955641,4210945⟩,
  ⟨3955529,4210839⟩,
  ⟨3955417,4210733⟩,
  ⟨3955305,4210627⟩,
  ⟨3955193,4210521⟩,
  ⟨3955081,4210415⟩,
  ⟨3954969,4210309⟩,
  ⟨3954857,4210203⟩,
  ⟨3954745,4210098⟩,
  ⟨3954633,4209992⟩,
  ⟨3954521,4209886⟩,
  ⟨3954409,4209780⟩,
  ⟨3954297,4209675⟩,
  ⟨3954186,4209569⟩,
  ⟨3954074,4209463⟩,
  ⟨3953962,4209358⟩,
  ⟨3953850,4209252⟩,
  ⟨3953739,4209147⟩,
  ⟨3953627,4209041⟩,
  ⟨3953515,4208936⟩,
  ⟨3953404,4208830⟩,
  ⟨3953292,4208725⟩,
  ⟨3953180,4208619⟩,
  ⟨3953069,4208514⟩
]

theorem screenA247400Block04256_04288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04256 screenA247400Boundary04288 screenA247400Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4256 screenA247400Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04288_04320 : List CellEndpoint := [
  ⟨3952957,4208408⟩,
  ⟨3952846,4208303⟩,
  ⟨3952734,4208197⟩,
  ⟨3952623,4208092⟩,
  ⟨3952511,4207987⟩,
  ⟨3952400,4207881⟩,
  ⟨3952288,4207776⟩,
  ⟨3952177,4207671⟩,
  ⟨3952066,4207566⟩,
  ⟨3951954,4207460⟩,
  ⟨3951843,4207355⟩,
  ⟨3951732,4207250⟩,
  ⟨3951620,4207145⟩,
  ⟨3951509,4207040⟩,
  ⟨3951398,4206935⟩,
  ⟨3951287,4206829⟩,
  ⟨3951175,4206724⟩,
  ⟨3951064,4206619⟩,
  ⟨3950953,4206514⟩,
  ⟨3950842,4206409⟩,
  ⟨3950731,4206304⟩,
  ⟨3950620,4206199⟩,
  ⟨3950509,4206094⟩,
  ⟨3950398,4205990⟩,
  ⟨3950287,4205885⟩,
  ⟨3950176,4205780⟩,
  ⟨3950065,4205675⟩,
  ⟨3949954,4205570⟩,
  ⟨3949843,4205465⟩,
  ⟨3949732,4205360⟩,
  ⟨3949621,4205256⟩,
  ⟨3949510,4205151⟩
]

theorem screenA247400Block04288_04320 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04288 screenA247400Boundary04320 screenA247400Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4288 screenA247400Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04320_04352 : List CellEndpoint := [
  ⟨3949400,4205046⟩,
  ⟨3949289,4204942⟩,
  ⟨3949178,4204837⟩,
  ⟨3949067,4204732⟩,
  ⟨3948957,4204628⟩,
  ⟨3948846,4204523⟩,
  ⟨3948735,4204418⟩,
  ⟨3948624,4204314⟩,
  ⟨3948514,4204209⟩,
  ⟨3948403,4204105⟩,
  ⟨3948293,4204000⟩,
  ⟨3948182,4203896⟩,
  ⟨3948072,4203791⟩,
  ⟨3947961,4203687⟩,
  ⟨3947850,4203582⟩,
  ⟨3947740,4203478⟩,
  ⟨3947630,4203374⟩,
  ⟨3947519,4203269⟩,
  ⟨3947409,4203165⟩,
  ⟨3947298,4203061⟩,
  ⟨3947188,4202956⟩,
  ⟨3947078,4202852⟩,
  ⟨3946967,4202748⟩,
  ⟨3946857,4202644⟩,
  ⟨3946747,4202540⟩,
  ⟨3946636,4202435⟩,
  ⟨3946526,4202331⟩,
  ⟨3946416,4202227⟩,
  ⟨3946306,4202123⟩,
  ⟨3946196,4202019⟩,
  ⟨3946086,4201915⟩,
  ⟨3945975,4201811⟩
]

theorem screenA247400Block04320_04352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04320 screenA247400Boundary04352 screenA247400Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4320 screenA247400Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04352_04384 : List CellEndpoint := [
  ⟨3945865,4201707⟩,
  ⟨3945755,4201603⟩,
  ⟨3945645,4201499⟩,
  ⟨3945535,4201395⟩,
  ⟨3945425,4201291⟩,
  ⟨3945315,4201187⟩,
  ⟨3945205,4201083⟩,
  ⟨3945095,4200979⟩,
  ⟨3944985,4200875⟩,
  ⟨3944875,4200771⟩,
  ⟨3944766,4200668⟩,
  ⟨3944656,4200564⟩,
  ⟨3944546,4200460⟩,
  ⟨3944436,4200356⟩,
  ⟨3944326,4200253⟩,
  ⟨3944217,4200149⟩,
  ⟨3944107,4200045⟩,
  ⟨3943997,4199942⟩,
  ⟨3943887,4199838⟩,
  ⟨3943778,4199734⟩,
  ⟨3943668,4199631⟩,
  ⟨3943559,4199527⟩,
  ⟨3943449,4199424⟩,
  ⟨3943339,4199320⟩,
  ⟨3943230,4199217⟩,
  ⟨3943120,4199113⟩,
  ⟨3943011,4199010⟩,
  ⟨3942901,4198906⟩,
  ⟨3942792,4198803⟩,
  ⟨3942682,4198699⟩,
  ⟨3942573,4198596⟩,
  ⟨3942464,4198493⟩
]

theorem screenA247400Block04352_04384 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04352 screenA247400Boundary04384 screenA247400Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4352 screenA247400Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04384_04416 : List CellEndpoint := [
  ⟨3942354,4198389⟩,
  ⟨3942245,4198286⟩,
  ⟨3942135,4198183⟩,
  ⟨3942026,4198079⟩,
  ⟨3941917,4197976⟩,
  ⟨3941808,4197873⟩,
  ⟨3941698,4197770⟩,
  ⟨3941589,4197667⟩,
  ⟨3941480,4197563⟩,
  ⟨3941371,4197460⟩,
  ⟨3941262,4197357⟩,
  ⟨3941152,4197254⟩,
  ⟨3941043,4197151⟩,
  ⟨3940934,4197048⟩,
  ⟨3940825,4196945⟩,
  ⟨3940716,4196842⟩,
  ⟨3940607,4196739⟩,
  ⟨3940498,4196636⟩,
  ⟨3940389,4196533⟩,
  ⟨3940280,4196430⟩,
  ⟨3940171,4196327⟩,
  ⟨3940062,4196224⟩,
  ⟨3939953,4196121⟩,
  ⟨3939844,4196018⟩,
  ⟨3939736,4195915⟩,
  ⟨3939627,4195813⟩,
  ⟨3939518,4195710⟩,
  ⟨3939409,4195607⟩,
  ⟨3939300,4195504⟩,
  ⟨3939192,4195402⟩,
  ⟨3939083,4195299⟩,
  ⟨3938974,4195196⟩
]

theorem screenA247400Block04384_04416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04384 screenA247400Boundary04416 screenA247400Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4384 screenA247400Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04416_04448 : List CellEndpoint := [
  ⟨3938866,4195094⟩,
  ⟨3938757,4194991⟩,
  ⟨3938648,4194888⟩,
  ⟨3938540,4194786⟩,
  ⟨3938431,4194683⟩,
  ⟨3938323,4194581⟩,
  ⟨3938214,4194478⟩,
  ⟨3938106,4194376⟩,
  ⟨3937997,4194273⟩,
  ⟨3937889,4194171⟩,
  ⟨3937780,4194068⟩,
  ⟨3937672,4193966⟩,
  ⟨3937563,4193863⟩,
  ⟨3937455,4193761⟩,
  ⟨3937346,4193659⟩,
  ⟨3937238,4193556⟩,
  ⟨3937130,4193454⟩,
  ⟨3937022,4193352⟩,
  ⟨3936913,4193249⟩,
  ⟨3936805,4193147⟩,
  ⟨3936697,4193045⟩,
  ⟨3936589,4192942⟩,
  ⟨3936480,4192840⟩,
  ⟨3936372,4192738⟩,
  ⟨3936264,4192636⟩,
  ⟨3936156,4192534⟩,
  ⟨3936048,4192432⟩,
  ⟨3935940,4192330⟩,
  ⟨3935832,4192227⟩,
  ⟨3935724,4192125⟩,
  ⟨3935616,4192023⟩,
  ⟨3935508,4191921⟩
]

theorem screenA247400Block04416_04448 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04416 screenA247400Boundary04448 screenA247400Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4416 screenA247400Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04448_04480 : List CellEndpoint := [
  ⟨3935400,4191819⟩,
  ⟨3935292,4191717⟩,
  ⟨3935184,4191615⟩,
  ⟨3935076,4191514⟩,
  ⟨3934968,4191412⟩,
  ⟨3934860,4191310⟩,
  ⟨3934752,4191208⟩,
  ⟨3934644,4191106⟩,
  ⟨3934537,4191004⟩,
  ⟨3934429,4190902⟩,
  ⟨3934321,4190801⟩,
  ⟨3934213,4190699⟩,
  ⟨3934105,4190597⟩,
  ⟨3933998,4190495⟩,
  ⟨3933890,4190394⟩,
  ⟨3933782,4190292⟩,
  ⟨3933675,4190190⟩,
  ⟨3933567,4190089⟩,
  ⟨3933460,4189987⟩,
  ⟨3933352,4189885⟩,
  ⟨3933245,4189784⟩,
  ⟨3933137,4189682⟩,
  ⟨3933029,4189581⟩,
  ⟨3932922,4189479⟩,
  ⟨3932815,4189378⟩,
  ⟨3932707,4189276⟩,
  ⟨3932600,4189175⟩,
  ⟨3932492,4189073⟩,
  ⟨3932385,4188972⟩,
  ⟨3932278,4188870⟩,
  ⟨3932170,4188769⟩,
  ⟨3932063,4188668⟩
]

theorem screenA247400Block04448_04480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04448 screenA247400Boundary04480 screenA247400Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4448 screenA247400Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04480_04512 : List CellEndpoint := [
  ⟨3931956,4188566⟩,
  ⟨3931848,4188465⟩,
  ⟨3931741,4188364⟩,
  ⟨3931634,4188262⟩,
  ⟨3931527,4188161⟩,
  ⟨3931419,4188060⟩,
  ⟨3931312,4187959⟩,
  ⟨3931205,4187858⟩,
  ⟨3931098,4187756⟩,
  ⟨3930991,4187655⟩,
  ⟨3930884,4187554⟩,
  ⟨3930777,4187453⟩,
  ⟨3930670,4187352⟩,
  ⟨3930563,4187251⟩,
  ⟨3930456,4187150⟩,
  ⟨3930349,4187049⟩,
  ⟨3930242,4186948⟩,
  ⟨3930135,4186847⟩,
  ⟨3930028,4186746⟩,
  ⟨3929921,4186645⟩,
  ⟨3929814,4186544⟩,
  ⟨3929707,4186443⟩,
  ⟨3929601,4186342⟩,
  ⟨3929494,4186241⟩,
  ⟨3929387,4186140⟩,
  ⟨3929280,4186039⟩,
  ⟨3929173,4185939⟩,
  ⟨3929067,4185838⟩,
  ⟨3928960,4185737⟩,
  ⟨3928853,4185636⟩,
  ⟨3928747,4185536⟩,
  ⟨3928640,4185435⟩
]

theorem screenA247400Block04480_04512 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04480 screenA247400Boundary04512 screenA247400Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4480 screenA247400Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04512_04544 : List CellEndpoint := [
  ⟨3928533,4185334⟩,
  ⟨3928427,4185233⟩,
  ⟨3928320,4185133⟩,
  ⟨3928214,4185032⟩,
  ⟨3928107,4184932⟩,
  ⟨3928001,4184831⟩,
  ⟨3927894,4184730⟩,
  ⟨3927788,4184630⟩,
  ⟨3927681,4184529⟩,
  ⟨3927575,4184429⟩,
  ⟨3927468,4184328⟩,
  ⟨3927362,4184228⟩,
  ⟨3927256,4184127⟩,
  ⟨3927149,4184027⟩,
  ⟨3927043,4183927⟩,
  ⟨3926937,4183826⟩,
  ⟨3926830,4183726⟩,
  ⟨3926724,4183625⟩,
  ⟨3926618,4183525⟩,
  ⟨3926512,4183425⟩,
  ⟨3926405,4183325⟩,
  ⟨3926299,4183224⟩,
  ⟨3926193,4183124⟩,
  ⟨3926087,4183024⟩,
  ⟨3925981,4182924⟩,
  ⟨3925875,4182823⟩,
  ⟨3925769,4182723⟩,
  ⟨3925663,4182623⟩,
  ⟨3925557,4182523⟩,
  ⟨3925451,4182423⟩,
  ⟨3925345,4182323⟩,
  ⟨3925239,4182223⟩
]

theorem screenA247400Block04512_04544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04512 screenA247400Boundary04544 screenA247400Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4512 screenA247400Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04544_04576 : List CellEndpoint := [
  ⟨3925133,4182123⟩,
  ⟨3925027,4182023⟩,
  ⟨3924921,4181923⟩,
  ⟨3924815,4181823⟩,
  ⟨3924709,4181723⟩,
  ⟨3924603,4181623⟩,
  ⟨3924497,4181523⟩,
  ⟨3924392,4181423⟩,
  ⟨3924286,4181323⟩,
  ⟨3924180,4181223⟩,
  ⟨3924074,4181123⟩,
  ⟨3923969,4181023⟩,
  ⟨3923863,4180923⟩,
  ⟨3923757,4180824⟩,
  ⟨3923652,4180724⟩,
  ⟨3923546,4180624⟩,
  ⟨3923440,4180524⟩,
  ⟨3923335,4180425⟩,
  ⟨3923229,4180325⟩,
  ⟨3923124,4180225⟩,
  ⟨3923018,4180126⟩,
  ⟨3922913,4180026⟩,
  ⟨3922807,4179926⟩,
  ⟨3922702,4179827⟩,
  ⟨3922596,4179727⟩,
  ⟨3922491,4179628⟩,
  ⟨3922385,4179528⟩,
  ⟨3922280,4179429⟩,
  ⟨3922175,4179329⟩,
  ⟨3922069,4179230⟩,
  ⟨3921964,4179130⟩,
  ⟨3921859,4179031⟩
]

theorem screenA247400Block04544_04576 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04544 screenA247400Boundary04576 screenA247400Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4544 screenA247400Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04576_04608 : List CellEndpoint := [
  ⟨3921753,4178931⟩,
  ⟨3921648,4178832⟩,
  ⟨3921543,4178733⟩,
  ⟨3921438,4178633⟩,
  ⟨3921332,4178534⟩,
  ⟨3921227,4178434⟩,
  ⟨3921122,4178335⟩,
  ⟨3921017,4178236⟩,
  ⟨3920912,4178137⟩,
  ⟨3920807,4178037⟩,
  ⟨3920701,4177938⟩,
  ⟨3920596,4177839⟩,
  ⟨3920491,4177740⟩,
  ⟨3920386,4177641⟩,
  ⟨3920281,4177541⟩,
  ⟨3920176,4177442⟩,
  ⟨3920071,4177343⟩,
  ⟨3919966,4177244⟩,
  ⟨3919861,4177145⟩,
  ⟨3919757,4177046⟩,
  ⟨3919652,4176947⟩,
  ⟨3919547,4176848⟩,
  ⟨3919442,4176749⟩,
  ⟨3919337,4176650⟩,
  ⟨3919232,4176551⟩,
  ⟨3919128,4176452⟩,
  ⟨3919023,4176353⟩,
  ⟨3918918,4176254⟩,
  ⟨3918813,4176155⟩,
  ⟨3918709,4176057⟩,
  ⟨3918604,4175958⟩,
  ⟨3918499,4175859⟩
]

theorem screenA247400Block04576_04608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04576 screenA247400Boundary04608 screenA247400Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4576 screenA247400Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04096_04160 : List CellEndpoint := screenA247400Rows04096_04128++screenA247400Rows04128_04160
theorem screenA247400Block04096_04160 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary04160 screenA247400Rows04096_04160 :=
  screenA247400Block04096_04128.append screenA247400Block04128_04160

def screenA247400Rows04160_04224 : List CellEndpoint := screenA247400Rows04160_04192++screenA247400Rows04192_04224
theorem screenA247400Block04160_04224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04160 screenA247400Boundary04224 screenA247400Rows04160_04224 :=
  screenA247400Block04160_04192.append screenA247400Block04192_04224

def screenA247400Rows04096_04224 : List CellEndpoint := screenA247400Rows04096_04160++screenA247400Rows04160_04224
theorem screenA247400Block04096_04224 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary04224 screenA247400Rows04096_04224 :=
  screenA247400Block04096_04160.append screenA247400Block04160_04224

def screenA247400Rows04224_04288 : List CellEndpoint := screenA247400Rows04224_04256++screenA247400Rows04256_04288
theorem screenA247400Block04224_04288 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04224 screenA247400Boundary04288 screenA247400Rows04224_04288 :=
  screenA247400Block04224_04256.append screenA247400Block04256_04288

def screenA247400Rows04288_04352 : List CellEndpoint := screenA247400Rows04288_04320++screenA247400Rows04320_04352
theorem screenA247400Block04288_04352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04288 screenA247400Boundary04352 screenA247400Rows04288_04352 :=
  screenA247400Block04288_04320.append screenA247400Block04320_04352

def screenA247400Rows04224_04352 : List CellEndpoint := screenA247400Rows04224_04288++screenA247400Rows04288_04352
theorem screenA247400Block04224_04352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04224 screenA247400Boundary04352 screenA247400Rows04224_04352 :=
  screenA247400Block04224_04288.append screenA247400Block04288_04352

def screenA247400Rows04096_04352 : List CellEndpoint := screenA247400Rows04096_04224++screenA247400Rows04224_04352
theorem screenA247400Block04096_04352 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary04352 screenA247400Rows04096_04352 :=
  screenA247400Block04096_04224.append screenA247400Block04224_04352

def screenA247400Rows04352_04416 : List CellEndpoint := screenA247400Rows04352_04384++screenA247400Rows04384_04416
theorem screenA247400Block04352_04416 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04352 screenA247400Boundary04416 screenA247400Rows04352_04416 :=
  screenA247400Block04352_04384.append screenA247400Block04384_04416

def screenA247400Rows04416_04480 : List CellEndpoint := screenA247400Rows04416_04448++screenA247400Rows04448_04480
theorem screenA247400Block04416_04480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04416 screenA247400Boundary04480 screenA247400Rows04416_04480 :=
  screenA247400Block04416_04448.append screenA247400Block04448_04480

def screenA247400Rows04352_04480 : List CellEndpoint := screenA247400Rows04352_04416++screenA247400Rows04416_04480
theorem screenA247400Block04352_04480 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04352 screenA247400Boundary04480 screenA247400Rows04352_04480 :=
  screenA247400Block04352_04416.append screenA247400Block04416_04480

def screenA247400Rows04480_04544 : List CellEndpoint := screenA247400Rows04480_04512++screenA247400Rows04512_04544
theorem screenA247400Block04480_04544 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04480 screenA247400Boundary04544 screenA247400Rows04480_04544 :=
  screenA247400Block04480_04512.append screenA247400Block04512_04544

def screenA247400Rows04544_04608 : List CellEndpoint := screenA247400Rows04544_04576++screenA247400Rows04576_04608
theorem screenA247400Block04544_04608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04544 screenA247400Boundary04608 screenA247400Rows04544_04608 :=
  screenA247400Block04544_04576.append screenA247400Block04576_04608

def screenA247400Rows04480_04608 : List CellEndpoint := screenA247400Rows04480_04544++screenA247400Rows04544_04608
theorem screenA247400Block04480_04608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04480 screenA247400Boundary04608 screenA247400Rows04480_04608 :=
  screenA247400Block04480_04544.append screenA247400Block04544_04608

def screenA247400Rows04352_04608 : List CellEndpoint := screenA247400Rows04352_04480++screenA247400Rows04480_04608
theorem screenA247400Block04352_04608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04352 screenA247400Boundary04608 screenA247400Rows04352_04608 :=
  screenA247400Block04352_04480.append screenA247400Block04480_04608

def screenA247400Rows04096_04608 : List CellEndpoint := screenA247400Rows04096_04352++screenA247400Rows04352_04608
theorem screenA247400Block04096_04608 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04096 screenA247400Boundary04608 screenA247400Rows04096_04608 :=
  screenA247400Block04096_04352.append screenA247400Block04352_04608

end V8.RealModel.ScreenGrid
