import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows03072_03104 : List CellEndpoint := [
  ⟨4149976,4395020⟩,
  ⟨4149827,4394879⟩,
  ⟨4149678,4394737⟩,
  ⟨4149530,4394596⟩,
  ⟨4149381,4394455⟩,
  ⟨4149232,4394314⟩,
  ⟨4149083,4394172⟩,
  ⟨4148935,4394031⟩,
  ⟨4148786,4393890⟩,
  ⟨4148637,4393749⟩,
  ⟨4148489,4393608⟩,
  ⟨4148340,4393467⟩,
  ⟨4148192,4393326⟩,
  ⟨4148043,4393185⟩,
  ⟨4147895,4393044⟩,
  ⟨4147747,4392904⟩,
  ⟨4147598,4392763⟩,
  ⟨4147450,4392622⟩,
  ⟨4147302,4392481⟩,
  ⟨4147154,4392341⟩,
  ⟨4147005,4392200⟩,
  ⟨4146857,4392059⟩,
  ⟨4146709,4391919⟩,
  ⟨4146561,4391778⟩,
  ⟨4146413,4391638⟩,
  ⟨4146266,4391498⟩,
  ⟨4146118,4391357⟩,
  ⟨4145970,4391217⟩,
  ⟨4145822,4391077⟩,
  ⟨4145674,4390936⟩,
  ⟨4145527,4390796⟩,
  ⟨4145379,4390656⟩
]

theorem screenA294200Block03072_03104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary03104 screenA294200Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3072 screenA294200Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03104_03136 : List CellEndpoint := [
  ⟨4145231,4390516⟩,
  ⟨4145084,4390376⟩,
  ⟨4144936,4390236⟩,
  ⟨4144789,4390096⟩,
  ⟨4144641,4389956⟩,
  ⟨4144494,4389816⟩,
  ⟨4144347,4389676⟩,
  ⟨4144199,4389536⟩,
  ⟨4144052,4389396⟩,
  ⟨4143905,4389257⟩,
  ⟨4143758,4389117⟩,
  ⟨4143610,4388977⟩,
  ⟨4143463,4388838⟩,
  ⟨4143316,4388698⟩,
  ⟨4143169,4388559⟩,
  ⟨4143022,4388419⟩,
  ⟨4142875,4388280⟩,
  ⟨4142728,4388140⟩,
  ⟨4142582,4388001⟩,
  ⟨4142435,4387861⟩,
  ⟨4142288,4387722⟩,
  ⟨4142141,4387583⟩,
  ⟨4141995,4387444⟩,
  ⟨4141848,4387304⟩,
  ⟨4141701,4387165⟩,
  ⟨4141555,4387026⟩,
  ⟨4141408,4386887⟩,
  ⟨4141262,4386748⟩,
  ⟨4141115,4386609⟩,
  ⟨4140969,4386470⟩,
  ⟨4140823,4386331⟩,
  ⟨4140676,4386192⟩
]

theorem screenA294200Block03104_03136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03104 screenA294200Boundary03136 screenA294200Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3104 screenA294200Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03136_03168 : List CellEndpoint := [
  ⟨4140530,4386054⟩,
  ⟨4140384,4385915⟩,
  ⟨4140238,4385776⟩,
  ⟨4140092,4385637⟩,
  ⟨4139946,4385499⟩,
  ⟨4139800,4385360⟩,
  ⟨4139653,4385222⟩,
  ⟨4139508,4385083⟩,
  ⟨4139362,4384945⟩,
  ⟨4139216,4384806⟩,
  ⟨4139070,4384668⟩,
  ⟨4138924,4384529⟩,
  ⟨4138778,4384391⟩,
  ⟨4138633,4384253⟩,
  ⟨4138487,4384114⟩,
  ⟨4138341,4383976⟩,
  ⟨4138196,4383838⟩,
  ⟨4138050,4383700⟩,
  ⟨4137905,4383562⟩,
  ⟨4137759,4383424⟩,
  ⟨4137614,4383286⟩,
  ⟨4137468,4383148⟩,
  ⟨4137323,4383010⟩,
  ⟨4137178,4382872⟩,
  ⟨4137033,4382734⟩,
  ⟨4136887,4382596⟩,
  ⟨4136742,4382458⟩,
  ⟨4136597,4382321⟩,
  ⟨4136452,4382183⟩,
  ⟨4136307,4382045⟩,
  ⟨4136162,4381908⟩,
  ⟨4136017,4381770⟩
]

theorem screenA294200Block03136_03168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03136 screenA294200Boundary03168 screenA294200Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3136 screenA294200Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03168_03200 : List CellEndpoint := [
  ⟨4135872,4381633⟩,
  ⟨4135727,4381495⟩,
  ⟨4135582,4381358⟩,
  ⟨4135437,4381220⟩,
  ⟨4135293,4381083⟩,
  ⟨4135148,4380946⟩,
  ⟨4135003,4380808⟩,
  ⟨4134859,4380671⟩,
  ⟨4134714,4380534⟩,
  ⟨4134569,4380397⟩,
  ⟨4134425,4380259⟩,
  ⟨4134280,4380122⟩,
  ⟨4134136,4379985⟩,
  ⟨4133992,4379848⟩,
  ⟨4133847,4379711⟩,
  ⟨4133703,4379574⟩,
  ⟨4133559,4379437⟩,
  ⟨4133414,4379300⟩,
  ⟨4133270,4379164⟩,
  ⟨4133126,4379027⟩,
  ⟨4132982,4378890⟩,
  ⟨4132838,4378753⟩,
  ⟨4132694,4378617⟩,
  ⟨4132550,4378480⟩,
  ⟨4132406,4378343⟩,
  ⟨4132262,4378207⟩,
  ⟨4132118,4378070⟩,
  ⟨4131974,4377934⟩,
  ⟨4131831,4377797⟩,
  ⟨4131687,4377661⟩,
  ⟨4131543,4377525⟩,
  ⟨4131399,4377388⟩
]

theorem screenA294200Block03168_03200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03168 screenA294200Boundary03200 screenA294200Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3168 screenA294200Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03200_03232 : List CellEndpoint := [
  ⟨4131256,4377252⟩,
  ⟨4131112,4377116⟩,
  ⟨4130969,4376980⟩,
  ⟨4130825,4376843⟩,
  ⟨4130682,4376707⟩,
  ⟨4130538,4376571⟩,
  ⟨4130395,4376435⟩,
  ⟨4130252,4376299⟩,
  ⟨4130108,4376163⟩,
  ⟨4129965,4376027⟩,
  ⟨4129822,4375891⟩,
  ⟨4129679,4375755⟩,
  ⟨4129535,4375620⟩,
  ⟨4129392,4375484⟩,
  ⟨4129249,4375348⟩,
  ⟨4129106,4375212⟩,
  ⟨4128963,4375077⟩,
  ⟨4128820,4374941⟩,
  ⟨4128677,4374805⟩,
  ⟨4128535,4374670⟩,
  ⟨4128392,4374534⟩,
  ⟨4128249,4374399⟩,
  ⟨4128106,4374263⟩,
  ⟨4127964,4374128⟩,
  ⟨4127821,4373993⟩,
  ⟨4127678,4373857⟩,
  ⟨4127536,4373722⟩,
  ⟨4127393,4373587⟩,
  ⟨4127251,4373452⟩,
  ⟨4127108,4373316⟩,
  ⟨4126966,4373181⟩,
  ⟨4126823,4373046⟩
]

theorem screenA294200Block03200_03232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03200 screenA294200Boundary03232 screenA294200Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3200 screenA294200Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03232_03264 : List CellEndpoint := [
  ⟨4126681,4372911⟩,
  ⟨4126539,4372776⟩,
  ⟨4126396,4372641⟩,
  ⟨4126254,4372506⟩,
  ⟨4126112,4372371⟩,
  ⟨4125970,4372236⟩,
  ⟨4125828,4372101⟩,
  ⟨4125686,4371967⟩,
  ⟨4125544,4371832⟩,
  ⟨4125402,4371697⟩,
  ⟨4125260,4371562⟩,
  ⟨4125118,4371428⟩,
  ⟨4124976,4371293⟩,
  ⟨4124834,4371159⟩,
  ⟨4124692,4371024⟩,
  ⟨4124551,4370890⟩,
  ⟨4124409,4370755⟩,
  ⟨4124267,4370621⟩,
  ⟨4124126,4370486⟩,
  ⟨4123984,4370352⟩,
  ⟨4123842,4370218⟩,
  ⟨4123701,4370083⟩,
  ⟨4123559,4369949⟩,
  ⟨4123418,4369815⟩,
  ⟨4123277,4369681⟩,
  ⟨4123135,4369547⟩,
  ⟨4122994,4369413⟩,
  ⟨4122853,4369279⟩,
  ⟨4122711,4369145⟩,
  ⟨4122570,4369011⟩,
  ⟨4122429,4368877⟩,
  ⟨4122288,4368743⟩
]

theorem screenA294200Block03232_03264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03232 screenA294200Boundary03264 screenA294200Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3232 screenA294200Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03264_03296 : List CellEndpoint := [
  ⟨4122147,4368609⟩,
  ⟨4122006,4368475⟩,
  ⟨4121865,4368341⟩,
  ⟨4121724,4368208⟩,
  ⟨4121583,4368074⟩,
  ⟨4121442,4367940⟩,
  ⟨4121301,4367807⟩,
  ⟨4121160,4367673⟩,
  ⟨4121019,4367539⟩,
  ⟨4120879,4367406⟩,
  ⟨4120738,4367272⟩,
  ⟨4120597,4367139⟩,
  ⟨4120457,4367006⟩,
  ⟨4120316,4366872⟩,
  ⟨4120176,4366739⟩,
  ⟨4120035,4366605⟩,
  ⟨4119895,4366472⟩,
  ⟨4119754,4366339⟩,
  ⟨4119614,4366206⟩,
  ⟨4119473,4366073⟩,
  ⟨4119333,4365940⟩,
  ⟨4119193,4365806⟩,
  ⟨4119053,4365673⟩,
  ⟨4118912,4365540⟩,
  ⟨4118772,4365407⟩,
  ⟨4118632,4365274⟩,
  ⟨4118492,4365142⟩,
  ⟨4118352,4365009⟩,
  ⟨4118212,4364876⟩,
  ⟨4118072,4364743⟩,
  ⟨4117932,4364610⟩,
  ⟨4117792,4364478⟩
]

theorem screenA294200Block03264_03296 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03264 screenA294200Boundary03296 screenA294200Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3264 screenA294200Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03296_03328 : List CellEndpoint := [
  ⟨4117652,4364345⟩,
  ⟨4117512,4364212⟩,
  ⟨4117373,4364080⟩,
  ⟨4117233,4363947⟩,
  ⟨4117093,4363815⟩,
  ⟨4116953,4363682⟩,
  ⟨4116814,4363550⟩,
  ⟨4116674,4363417⟩,
  ⟨4116535,4363285⟩,
  ⟨4116395,4363152⟩,
  ⟨4116256,4363020⟩,
  ⟨4116116,4362888⟩,
  ⟨4115977,4362756⟩,
  ⟨4115837,4362623⟩,
  ⟨4115698,4362491⟩,
  ⟨4115559,4362359⟩,
  ⟨4115420,4362227⟩,
  ⟨4115280,4362095⟩,
  ⟨4115141,4361963⟩,
  ⟨4115002,4361831⟩,
  ⟨4114863,4361699⟩,
  ⟨4114724,4361567⟩,
  ⟨4114585,4361435⟩,
  ⟨4114446,4361303⟩,
  ⟨4114307,4361172⟩,
  ⟨4114168,4361040⟩,
  ⟨4114029,4360908⟩,
  ⟨4113890,4360776⟩,
  ⟨4113752,4360645⟩,
  ⟨4113613,4360513⟩,
  ⟨4113474,4360382⟩,
  ⟨4113335,4360250⟩
]

theorem screenA294200Block03296_03328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03296 screenA294200Boundary03328 screenA294200Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3296 screenA294200Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03328_03360 : List CellEndpoint := [
  ⟨4113197,4360118⟩,
  ⟨4113058,4359987⟩,
  ⟨4112919,4359856⟩,
  ⟨4112781,4359724⟩,
  ⟨4112642,4359593⟩,
  ⟨4112504,4359461⟩,
  ⟨4112366,4359330⟩,
  ⟨4112227,4359199⟩,
  ⟨4112089,4359068⟩,
  ⟨4111951,4358936⟩,
  ⟨4111812,4358805⟩,
  ⟨4111674,4358674⟩,
  ⟨4111536,4358543⟩,
  ⟨4111398,4358412⟩,
  ⟨4111259,4358281⟩,
  ⟨4111121,4358150⟩,
  ⟨4110983,4358019⟩,
  ⟨4110845,4357888⟩,
  ⟨4110707,4357757⟩,
  ⟨4110569,4357626⟩,
  ⟨4110431,4357496⟩,
  ⟨4110294,4357365⟩,
  ⟨4110156,4357234⟩,
  ⟨4110018,4357103⟩,
  ⟨4109880,4356973⟩,
  ⟨4109743,4356842⟩,
  ⟨4109605,4356711⟩,
  ⟨4109467,4356581⟩,
  ⟨4109330,4356450⟩,
  ⟨4109192,4356320⟩,
  ⟨4109054,4356189⟩,
  ⟨4108917,4356059⟩
]

theorem screenA294200Block03328_03360 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03328 screenA294200Boundary03360 screenA294200Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3328 screenA294200Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03360_03392 : List CellEndpoint := [
  ⟨4108779,4355929⟩,
  ⟨4108642,4355798⟩,
  ⟨4108505,4355668⟩,
  ⟨4108367,4355538⟩,
  ⟨4108230,4355407⟩,
  ⟨4108093,4355277⟩,
  ⟨4107955,4355147⟩,
  ⟨4107818,4355017⟩,
  ⟨4107681,4354887⟩,
  ⟨4107544,4354757⟩,
  ⟨4107407,4354627⟩,
  ⟨4107270,4354497⟩,
  ⟨4107133,4354367⟩,
  ⟨4106996,4354237⟩,
  ⟨4106859,4354107⟩,
  ⟨4106722,4353977⟩,
  ⟨4106585,4353847⟩,
  ⟨4106448,4353718⟩,
  ⟨4106311,4353588⟩,
  ⟨4106175,4353458⟩,
  ⟨4106038,4353328⟩,
  ⟨4105901,4353199⟩,
  ⟨4105765,4353069⟩,
  ⟨4105628,4352940⟩,
  ⟨4105491,4352810⟩,
  ⟨4105355,4352681⟩,
  ⟨4105218,4352551⟩,
  ⟨4105082,4352422⟩,
  ⟨4104945,4352292⟩,
  ⟨4104809,4352163⟩,
  ⟨4104673,4352034⟩,
  ⟨4104536,4351904⟩
]

theorem screenA294200Block03360_03392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03360 screenA294200Boundary03392 screenA294200Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3360 screenA294200Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03392_03424 : List CellEndpoint := [
  ⟨4104400,4351775⟩,
  ⟨4104264,4351646⟩,
  ⟨4104127,4351517⟩,
  ⟨4103991,4351387⟩,
  ⟨4103855,4351258⟩,
  ⟨4103719,4351129⟩,
  ⟨4103583,4351000⟩,
  ⟨4103447,4350871⟩,
  ⟨4103311,4350742⟩,
  ⟨4103175,4350613⟩,
  ⟨4103039,4350484⟩,
  ⟨4102903,4350355⟩,
  ⟨4102767,4350226⟩,
  ⟨4102631,4350098⟩,
  ⟨4102495,4349969⟩,
  ⟨4102360,4349840⟩,
  ⟨4102224,4349711⟩,
  ⟨4102088,4349583⟩,
  ⟨4101953,4349454⟩,
  ⟨4101817,4349325⟩,
  ⟨4101681,4349197⟩,
  ⟨4101546,4349068⟩,
  ⟨4101410,4348940⟩,
  ⟨4101275,4348811⟩,
  ⟨4101139,4348683⟩,
  ⟨4101004,4348555⟩,
  ⟨4100869,4348426⟩,
  ⟨4100733,4348298⟩,
  ⟨4100598,4348170⟩,
  ⟨4100463,4348041⟩,
  ⟨4100328,4347913⟩,
  ⟨4100192,4347785⟩
]

theorem screenA294200Block03392_03424 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03392 screenA294200Boundary03424 screenA294200Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3392 screenA294200Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03424_03456 : List CellEndpoint := [
  ⟨4100057,4347657⟩,
  ⟨4099922,4347529⟩,
  ⟨4099787,4347400⟩,
  ⟨4099652,4347272⟩,
  ⟨4099517,4347144⟩,
  ⟨4099382,4347016⟩,
  ⟨4099247,4346888⟩,
  ⟨4099112,4346760⟩,
  ⟨4098977,4346633⟩,
  ⟨4098842,4346505⟩,
  ⟨4098708,4346377⟩,
  ⟨4098573,4346249⟩,
  ⟨4098438,4346121⟩,
  ⟨4098303,4345994⟩,
  ⟨4098169,4345866⟩,
  ⟨4098034,4345738⟩,
  ⟨4097900,4345611⟩,
  ⟨4097765,4345483⟩,
  ⟨4097630,4345355⟩,
  ⟨4097496,4345228⟩,
  ⟨4097362,4345100⟩,
  ⟨4097227,4344973⟩,
  ⟨4097093,4344846⟩,
  ⟨4096958,4344718⟩,
  ⟨4096824,4344591⟩,
  ⟨4096690,4344463⟩,
  ⟨4096556,4344336⟩,
  ⟨4096421,4344209⟩,
  ⟨4096287,4344082⟩,
  ⟨4096153,4343955⟩,
  ⟨4096019,4343827⟩,
  ⟨4095885,4343700⟩
]

theorem screenA294200Block03424_03456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03424 screenA294200Boundary03456 screenA294200Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3424 screenA294200Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03456_03488 : List CellEndpoint := [
  ⟨4095751,4343573⟩,
  ⟨4095617,4343446⟩,
  ⟨4095483,4343319⟩,
  ⟨4095349,4343192⟩,
  ⟨4095215,4343065⟩,
  ⟨4095081,4342938⟩,
  ⟨4094947,4342811⟩,
  ⟨4094814,4342684⟩,
  ⟨4094680,4342558⟩,
  ⟨4094546,4342431⟩,
  ⟨4094412,4342304⟩,
  ⟨4094279,4342177⟩,
  ⟨4094145,4342051⟩,
  ⟨4094012,4341924⟩,
  ⟨4093878,4341797⟩,
  ⟨4093745,4341671⟩,
  ⟨4093611,4341544⟩,
  ⟨4093478,4341418⟩,
  ⟨4093344,4341291⟩,
  ⟨4093211,4341165⟩,
  ⟨4093077,4341038⟩,
  ⟨4092944,4340912⟩,
  ⟨4092811,4340786⟩,
  ⟨4092678,4340659⟩,
  ⟨4092544,4340533⟩,
  ⟨4092411,4340407⟩,
  ⟨4092278,4340281⟩,
  ⟨4092145,4340154⟩,
  ⟨4092012,4340028⟩,
  ⟨4091879,4339902⟩,
  ⟨4091746,4339776⟩,
  ⟨4091613,4339650⟩
]

theorem screenA294200Block03456_03488 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03456 screenA294200Boundary03488 screenA294200Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3456 screenA294200Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03488_03520 : List CellEndpoint := [
  ⟨4091480,4339524⟩,
  ⟨4091347,4339398⟩,
  ⟨4091214,4339272⟩,
  ⟨4091081,4339146⟩,
  ⟨4090949,4339020⟩,
  ⟨4090816,4338894⟩,
  ⟨4090683,4338768⟩,
  ⟨4090551,4338643⟩,
  ⟨4090418,4338517⟩,
  ⟨4090285,4338391⟩,
  ⟨4090153,4338265⟩,
  ⟨4090020,4338140⟩,
  ⟨4089888,4338014⟩,
  ⟨4089755,4337888⟩,
  ⟨4089623,4337763⟩,
  ⟨4089490,4337637⟩,
  ⟨4089358,4337512⟩,
  ⟨4089225,4337386⟩,
  ⟨4089093,4337261⟩,
  ⟨4088961,4337135⟩,
  ⟨4088829,4337010⟩,
  ⟨4088696,4336885⟩,
  ⟨4088564,4336759⟩,
  ⟨4088432,4336634⟩,
  ⟨4088300,4336509⟩,
  ⟨4088168,4336384⟩,
  ⟨4088036,4336259⟩,
  ⟨4087904,4336133⟩,
  ⟨4087772,4336008⟩,
  ⟨4087640,4335883⟩,
  ⟨4087508,4335758⟩,
  ⟨4087376,4335633⟩
]

theorem screenA294200Block03488_03520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03488 screenA294200Boundary03520 screenA294200Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3488 screenA294200Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03520_03552 : List CellEndpoint := [
  ⟨4087244,4335508⟩,
  ⟨4087112,4335383⟩,
  ⟨4086981,4335258⟩,
  ⟨4086849,4335133⟩,
  ⟨4086717,4335008⟩,
  ⟨4086586,4334884⟩,
  ⟨4086454,4334759⟩,
  ⟨4086322,4334634⟩,
  ⟨4086191,4334509⟩,
  ⟨4086059,4334385⟩,
  ⟨4085928,4334260⟩,
  ⟨4085796,4334135⟩,
  ⟨4085665,4334011⟩,
  ⟨4085533,4333886⟩,
  ⟨4085402,4333762⟩,
  ⟨4085271,4333637⟩,
  ⟨4085139,4333513⟩,
  ⟨4085008,4333388⟩,
  ⟨4084877,4333264⟩,
  ⟨4084746,4333139⟩,
  ⟨4084614,4333015⟩,
  ⟨4084483,4332891⟩,
  ⟨4084352,4332766⟩,
  ⟨4084221,4332642⟩,
  ⟨4084090,4332518⟩,
  ⟨4083959,4332394⟩,
  ⟨4083828,4332270⟩,
  ⟨4083697,4332145⟩,
  ⟨4083566,4332021⟩,
  ⟨4083435,4331897⟩,
  ⟨4083305,4331773⟩,
  ⟨4083174,4331649⟩
]

theorem screenA294200Block03520_03552 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03520 screenA294200Boundary03552 screenA294200Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3520 screenA294200Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03552_03584 : List CellEndpoint := [
  ⟨4083043,4331525⟩,
  ⟨4082912,4331401⟩,
  ⟨4082781,4331277⟩,
  ⟨4082651,4331154⟩,
  ⟨4082520,4331030⟩,
  ⟨4082390,4330906⟩,
  ⟨4082259,4330782⟩,
  ⟨4082128,4330658⟩,
  ⟨4081998,4330535⟩,
  ⟨4081867,4330411⟩,
  ⟨4081737,4330287⟩,
  ⟨4081607,4330164⟩,
  ⟨4081476,4330040⟩,
  ⟨4081346,4329917⟩,
  ⟨4081215,4329793⟩,
  ⟨4081085,4329670⟩,
  ⟨4080955,4329546⟩,
  ⟨4080825,4329423⟩,
  ⟨4080695,4329299⟩,
  ⟨4080564,4329176⟩,
  ⟨4080434,4329053⟩,
  ⟨4080304,4328929⟩,
  ⟨4080174,4328806⟩,
  ⟨4080044,4328683⟩,
  ⟨4079914,4328560⟩,
  ⟨4079784,4328436⟩,
  ⟨4079654,4328313⟩,
  ⟨4079524,4328190⟩,
  ⟨4079394,4328067⟩,
  ⟨4079265,4327944⟩,
  ⟨4079135,4327821⟩,
  ⟨4079005,4327698⟩
]

theorem screenA294200Block03552_03584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03552 screenA294200Boundary03584 screenA294200Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3552 screenA294200Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03072_03136 : List CellEndpoint := screenA294200Rows03072_03104++screenA294200Rows03104_03136
theorem screenA294200Block03072_03136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary03136 screenA294200Rows03072_03136 :=
  screenA294200Block03072_03104.append screenA294200Block03104_03136

def screenA294200Rows03136_03200 : List CellEndpoint := screenA294200Rows03136_03168++screenA294200Rows03168_03200
theorem screenA294200Block03136_03200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03136 screenA294200Boundary03200 screenA294200Rows03136_03200 :=
  screenA294200Block03136_03168.append screenA294200Block03168_03200

def screenA294200Rows03072_03200 : List CellEndpoint := screenA294200Rows03072_03136++screenA294200Rows03136_03200
theorem screenA294200Block03072_03200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary03200 screenA294200Rows03072_03200 :=
  screenA294200Block03072_03136.append screenA294200Block03136_03200

def screenA294200Rows03200_03264 : List CellEndpoint := screenA294200Rows03200_03232++screenA294200Rows03232_03264
theorem screenA294200Block03200_03264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03200 screenA294200Boundary03264 screenA294200Rows03200_03264 :=
  screenA294200Block03200_03232.append screenA294200Block03232_03264

def screenA294200Rows03264_03328 : List CellEndpoint := screenA294200Rows03264_03296++screenA294200Rows03296_03328
theorem screenA294200Block03264_03328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03264 screenA294200Boundary03328 screenA294200Rows03264_03328 :=
  screenA294200Block03264_03296.append screenA294200Block03296_03328

def screenA294200Rows03200_03328 : List CellEndpoint := screenA294200Rows03200_03264++screenA294200Rows03264_03328
theorem screenA294200Block03200_03328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03200 screenA294200Boundary03328 screenA294200Rows03200_03328 :=
  screenA294200Block03200_03264.append screenA294200Block03264_03328

def screenA294200Rows03072_03328 : List CellEndpoint := screenA294200Rows03072_03200++screenA294200Rows03200_03328
theorem screenA294200Block03072_03328 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary03328 screenA294200Rows03072_03328 :=
  screenA294200Block03072_03200.append screenA294200Block03200_03328

def screenA294200Rows03328_03392 : List CellEndpoint := screenA294200Rows03328_03360++screenA294200Rows03360_03392
theorem screenA294200Block03328_03392 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03328 screenA294200Boundary03392 screenA294200Rows03328_03392 :=
  screenA294200Block03328_03360.append screenA294200Block03360_03392

def screenA294200Rows03392_03456 : List CellEndpoint := screenA294200Rows03392_03424++screenA294200Rows03424_03456
theorem screenA294200Block03392_03456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03392 screenA294200Boundary03456 screenA294200Rows03392_03456 :=
  screenA294200Block03392_03424.append screenA294200Block03424_03456

def screenA294200Rows03328_03456 : List CellEndpoint := screenA294200Rows03328_03392++screenA294200Rows03392_03456
theorem screenA294200Block03328_03456 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03328 screenA294200Boundary03456 screenA294200Rows03328_03456 :=
  screenA294200Block03328_03392.append screenA294200Block03392_03456

def screenA294200Rows03456_03520 : List CellEndpoint := screenA294200Rows03456_03488++screenA294200Rows03488_03520
theorem screenA294200Block03456_03520 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03456 screenA294200Boundary03520 screenA294200Rows03456_03520 :=
  screenA294200Block03456_03488.append screenA294200Block03488_03520

def screenA294200Rows03520_03584 : List CellEndpoint := screenA294200Rows03520_03552++screenA294200Rows03552_03584
theorem screenA294200Block03520_03584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03520 screenA294200Boundary03584 screenA294200Rows03520_03584 :=
  screenA294200Block03520_03552.append screenA294200Block03552_03584

def screenA294200Rows03456_03584 : List CellEndpoint := screenA294200Rows03456_03520++screenA294200Rows03520_03584
theorem screenA294200Block03456_03584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03456 screenA294200Boundary03584 screenA294200Rows03456_03584 :=
  screenA294200Block03456_03520.append screenA294200Block03520_03584

def screenA294200Rows03328_03584 : List CellEndpoint := screenA294200Rows03328_03456++screenA294200Rows03456_03584
theorem screenA294200Block03328_03584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03328 screenA294200Boundary03584 screenA294200Rows03328_03584 :=
  screenA294200Block03328_03456.append screenA294200Block03456_03584

def screenA294200Rows03072_03584 : List CellEndpoint := screenA294200Rows03072_03328++screenA294200Rows03328_03584
theorem screenA294200Block03072_03584 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03072 screenA294200Boundary03584 screenA294200Rows03072_03584 :=
  screenA294200Block03072_03328.append screenA294200Block03328_03584

end V8.RealModel.ScreenGrid
