import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows03584_03616 : List CellEndpoint := [
  ⟨4147752,4392889⟩,
  ⟨4147624,4392768⟩,
  ⟨4147496,4392647⟩,
  ⟨4147368,4392525⟩,
  ⟨4147241,4392404⟩,
  ⟨4147113,4392283⟩,
  ⟨4146986,4392162⟩,
  ⟨4146858,4392041⟩,
  ⟨4146730,4391920⟩,
  ⟨4146603,4391799⟩,
  ⟨4146476,4391678⟩,
  ⟨4146348,4391557⟩,
  ⟨4146221,4391436⟩,
  ⟨4146093,4391315⟩,
  ⟨4145966,4391194⟩,
  ⟨4145839,4391073⟩,
  ⟨4145711,4390953⟩,
  ⟨4145584,4390832⟩,
  ⟨4145457,4390711⟩,
  ⟨4145330,4390590⟩,
  ⟨4145203,4390470⟩,
  ⟨4145076,4390349⟩,
  ⟨4144949,4390228⟩,
  ⟨4144821,4390108⟩,
  ⟨4144694,4389987⟩,
  ⟨4144567,4389867⟩,
  ⟨4144441,4389746⟩,
  ⟨4144314,4389626⟩,
  ⟨4144187,4389505⟩,
  ⟨4144060,4389385⟩,
  ⟨4143933,4389265⟩,
  ⟨4143806,4389144⟩
]

theorem screenA387000Block03584_03616 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03584 screenA387000Boundary03616 screenA387000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3584 screenA387000Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03616_03648 : List CellEndpoint := [
  ⟨4143679,4389024⟩,
  ⟨4143553,4388904⟩,
  ⟨4143426,4388783⟩,
  ⟨4143299,4388663⟩,
  ⟨4143173,4388543⟩,
  ⟨4143046,4388423⟩,
  ⟨4142920,4388303⟩,
  ⟨4142793,4388183⟩,
  ⟨4142667,4388063⟩,
  ⟨4142540,4387943⟩,
  ⟨4142414,4387822⟩,
  ⟨4142287,4387703⟩,
  ⟨4142161,4387583⟩,
  ⟨4142034,4387463⟩,
  ⟨4141908,4387343⟩,
  ⟨4141782,4387223⟩,
  ⟨4141656,4387103⟩,
  ⟨4141529,4386983⟩,
  ⟨4141403,4386863⟩,
  ⟨4141277,4386744⟩,
  ⟨4141151,4386624⟩,
  ⟨4141025,4386504⟩,
  ⟨4140899,4386385⟩,
  ⟨4140773,4386265⟩,
  ⟨4140647,4386145⟩,
  ⟨4140521,4386026⟩,
  ⟨4140395,4385906⟩,
  ⟨4140269,4385787⟩,
  ⟨4140143,4385667⟩,
  ⟨4140017,4385548⟩,
  ⟨4139891,4385429⟩,
  ⟨4139766,4385309⟩
]

theorem screenA387000Block03616_03648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03616 screenA387000Boundary03648 screenA387000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3616 screenA387000Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03648_03680 : List CellEndpoint := [
  ⟨4139640,4385190⟩,
  ⟨4139514,4385071⟩,
  ⟨4139388,4384951⟩,
  ⟨4139263,4384832⟩,
  ⟨4139137,4384713⟩,
  ⟨4139011,4384594⟩,
  ⟨4138886,4384474⟩,
  ⟨4138760,4384355⟩,
  ⟨4138635,4384236⟩,
  ⟨4138509,4384117⟩,
  ⟨4138384,4383998⟩,
  ⟨4138258,4383879⟩,
  ⟨4138133,4383760⟩,
  ⟨4138008,4383641⟩,
  ⟨4137882,4383522⟩,
  ⟨4137757,4383403⟩,
  ⟨4137632,4383284⟩,
  ⟨4137507,4383165⟩,
  ⟨4137381,4383047⟩,
  ⟨4137256,4382928⟩,
  ⟨4137131,4382809⟩,
  ⟨4137006,4382690⟩,
  ⟨4136881,4382572⟩,
  ⟨4136756,4382453⟩,
  ⟨4136631,4382334⟩,
  ⟨4136506,4382216⟩,
  ⟨4136381,4382097⟩,
  ⟨4136256,4381978⟩,
  ⟨4136131,4381860⟩,
  ⟨4136006,4381741⟩,
  ⟨4135881,4381623⟩,
  ⟨4135757,4381505⟩
]

theorem screenA387000Block03648_03680 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03648 screenA387000Boundary03680 screenA387000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3648 screenA387000Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03680_03712 : List CellEndpoint := [
  ⟨4135632,4381386⟩,
  ⟨4135507,4381268⟩,
  ⟨4135382,4381149⟩,
  ⟨4135258,4381031⟩,
  ⟨4135133,4380913⟩,
  ⟨4135008,4380795⟩,
  ⟨4134884,4380676⟩,
  ⟨4134759,4380558⟩,
  ⟨4134635,4380440⟩,
  ⟨4134510,4380322⟩,
  ⟨4134386,4380204⟩,
  ⟨4134261,4380086⟩,
  ⟨4134137,4379968⟩,
  ⟨4134012,4379849⟩,
  ⟨4133888,4379731⟩,
  ⟨4133764,4379614⟩,
  ⟨4133639,4379496⟩,
  ⟨4133515,4379378⟩,
  ⟨4133391,4379260⟩,
  ⟨4133267,4379142⟩,
  ⟨4133143,4379024⟩,
  ⟨4133018,4378906⟩,
  ⟨4132894,4378789⟩,
  ⟨4132770,4378671⟩,
  ⟨4132646,4378553⟩,
  ⟨4132522,4378435⟩,
  ⟨4132398,4378318⟩,
  ⟨4132274,4378200⟩,
  ⟨4132150,4378083⟩,
  ⟨4132026,4377965⟩,
  ⟨4131903,4377847⟩,
  ⟨4131779,4377730⟩
]

theorem screenA387000Block03680_03712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03680 screenA387000Boundary03712 screenA387000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3680 screenA387000Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03712_03744 : List CellEndpoint := [
  ⟨4131655,4377612⟩,
  ⟨4131531,4377495⟩,
  ⟨4131407,4377378⟩,
  ⟨4131284,4377260⟩,
  ⟨4131160,4377143⟩,
  ⟨4131036,4377025⟩,
  ⟨4130913,4376908⟩,
  ⟨4130789,4376791⟩,
  ⟨4130666,4376674⟩,
  ⟨4130542,4376556⟩,
  ⟨4130419,4376439⟩,
  ⟨4130295,4376322⟩,
  ⟨4130172,4376205⟩,
  ⟨4130048,4376088⟩,
  ⟨4129925,4375971⟩,
  ⟨4129801,4375854⟩,
  ⟨4129678,4375737⟩,
  ⟨4129555,4375620⟩,
  ⟨4129432,4375503⟩,
  ⟨4129308,4375386⟩,
  ⟨4129185,4375269⟩,
  ⟨4129062,4375152⟩,
  ⟨4128939,4375035⟩,
  ⟨4128816,4374918⟩,
  ⟨4128693,4374801⟩,
  ⟨4128569,4374685⟩,
  ⟨4128446,4374568⟩,
  ⟨4128323,4374451⟩,
  ⟨4128200,4374335⟩,
  ⟨4128078,4374218⟩,
  ⟨4127955,4374101⟩,
  ⟨4127832,4373985⟩
]

theorem screenA387000Block03712_03744 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03712 screenA387000Boundary03744 screenA387000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3712 screenA387000Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03744_03776 : List CellEndpoint := [
  ⟨4127709,4373868⟩,
  ⟨4127586,4373752⟩,
  ⟨4127463,4373635⟩,
  ⟨4127340,4373519⟩,
  ⟨4127218,4373402⟩,
  ⟨4127095,4373286⟩,
  ⟨4126972,4373169⟩,
  ⟨4126850,4373053⟩,
  ⟨4126727,4372937⟩,
  ⟨4126604,4372820⟩,
  ⟨4126482,4372704⟩,
  ⟨4126359,4372588⟩,
  ⟨4126237,4372472⟩,
  ⟨4126114,4372355⟩,
  ⟨4125992,4372239⟩,
  ⟨4125870,4372123⟩,
  ⟨4125747,4372007⟩,
  ⟨4125625,4371891⟩,
  ⟨4125502,4371775⟩,
  ⟨4125380,4371659⟩,
  ⟨4125258,4371543⟩,
  ⟨4125136,4371427⟩,
  ⟨4125013,4371311⟩,
  ⟨4124891,4371195⟩,
  ⟨4124769,4371079⟩,
  ⟨4124647,4370963⟩,
  ⟨4124525,4370847⟩,
  ⟨4124403,4370731⟩,
  ⟨4124281,4370616⟩,
  ⟨4124159,4370500⟩,
  ⟨4124037,4370384⟩,
  ⟨4123915,4370269⟩
]

theorem screenA387000Block03744_03776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03744 screenA387000Boundary03776 screenA387000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3744 screenA387000Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03776_03808 : List CellEndpoint := [
  ⟨4123793,4370153⟩,
  ⟨4123671,4370037⟩,
  ⟨4123549,4369922⟩,
  ⟨4123427,4369806⟩,
  ⟨4123306,4369690⟩,
  ⟨4123184,4369575⟩,
  ⟨4123062,4369459⟩,
  ⟨4122940,4369344⟩,
  ⟨4122819,4369228⟩,
  ⟨4122697,4369113⟩,
  ⟨4122575,4368998⟩,
  ⟨4122454,4368882⟩,
  ⟨4122332,4368767⟩,
  ⟨4122211,4368652⟩,
  ⟨4122089,4368536⟩,
  ⟨4121968,4368421⟩,
  ⟨4121846,4368306⟩,
  ⟨4121725,4368191⟩,
  ⟨4121603,4368076⟩,
  ⟨4121482,4367960⟩,
  ⟨4121361,4367845⟩,
  ⟨4121239,4367730⟩,
  ⟨4121118,4367615⟩,
  ⟨4120997,4367500⟩,
  ⟨4120876,4367385⟩,
  ⟨4120754,4367270⟩,
  ⟨4120633,4367155⟩,
  ⟨4120512,4367040⟩,
  ⟨4120391,4366925⟩,
  ⟨4120270,4366810⟩,
  ⟨4120149,4366696⟩,
  ⟨4120028,4366581⟩
]

theorem screenA387000Block03776_03808 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03776 screenA387000Boundary03808 screenA387000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3776 screenA387000Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03808_03840 : List CellEndpoint := [
  ⟨4119907,4366466⟩,
  ⟨4119786,4366351⟩,
  ⟨4119665,4366237⟩,
  ⟨4119544,4366122⟩,
  ⟨4119423,4366007⟩,
  ⟨4119302,4365892⟩,
  ⟨4119181,4365778⟩,
  ⟨4119061,4365663⟩,
  ⟨4118940,4365549⟩,
  ⟨4118819,4365434⟩,
  ⟨4118698,4365320⟩,
  ⟨4118578,4365205⟩,
  ⟨4118457,4365091⟩,
  ⟨4118336,4364976⟩,
  ⟨4118216,4364862⟩,
  ⟨4118095,4364747⟩,
  ⟨4117975,4364633⟩,
  ⟨4117854,4364519⟩,
  ⟨4117734,4364405⟩,
  ⟨4117613,4364290⟩,
  ⟨4117493,4364176⟩,
  ⟨4117372,4364062⟩,
  ⟨4117252,4363948⟩,
  ⟨4117132,4363833⟩,
  ⟨4117011,4363719⟩,
  ⟨4116891,4363605⟩,
  ⟨4116771,4363491⟩,
  ⟨4116650,4363377⟩,
  ⟨4116530,4363263⟩,
  ⟨4116410,4363149⟩,
  ⟨4116290,4363035⟩,
  ⟨4116170,4362921⟩
]

theorem screenA387000Block03808_03840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03808 screenA387000Boundary03840 screenA387000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3808 screenA387000Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03840_03872 : List CellEndpoint := [
  ⟨4116050,4362807⟩,
  ⟨4115930,4362693⟩,
  ⟨4115810,4362579⟩,
  ⟨4115690,4362466⟩,
  ⟨4115570,4362352⟩,
  ⟨4115450,4362238⟩,
  ⟨4115330,4362124⟩,
  ⟨4115210,4362011⟩,
  ⟨4115090,4361897⟩,
  ⟨4114970,4361783⟩,
  ⟨4114850,4361670⟩,
  ⟨4114731,4361556⟩,
  ⟨4114611,4361442⟩,
  ⟨4114491,4361329⟩,
  ⟨4114371,4361215⟩,
  ⟨4114252,4361102⟩,
  ⟨4114132,4360988⟩,
  ⟨4114012,4360875⟩,
  ⟨4113893,4360761⟩,
  ⟨4113773,4360648⟩,
  ⟨4113654,4360535⟩,
  ⟨4113534,4360421⟩,
  ⟨4113415,4360308⟩,
  ⟨4113295,4360195⟩,
  ⟨4113176,4360081⟩,
  ⟨4113056,4359968⟩,
  ⟨4112937,4359855⟩,
  ⟨4112818,4359742⟩,
  ⟨4112698,4359628⟩,
  ⟨4112579,4359515⟩,
  ⟨4112460,4359402⟩,
  ⟨4112341,4359289⟩
]

theorem screenA387000Block03840_03872 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03840 screenA387000Boundary03872 screenA387000Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3840 screenA387000Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03872_03904 : List CellEndpoint := [
  ⟨4112221,4359176⟩,
  ⟨4112102,4359063⟩,
  ⟨4111983,4358950⟩,
  ⟨4111864,4358837⟩,
  ⟨4111745,4358724⟩,
  ⟨4111626,4358611⟩,
  ⟨4111507,4358498⟩,
  ⟨4111388,4358385⟩,
  ⟨4111269,4358273⟩,
  ⟨4111150,4358160⟩,
  ⟨4111031,4358047⟩,
  ⟨4110912,4357934⟩,
  ⟨4110793,4357821⟩,
  ⟨4110674,4357709⟩,
  ⟨4110556,4357596⟩,
  ⟨4110437,4357483⟩,
  ⟨4110318,4357371⟩,
  ⟨4110199,4357258⟩,
  ⟨4110081,4357145⟩,
  ⟨4109962,4357033⟩,
  ⟨4109843,4356920⟩,
  ⟨4109725,4356808⟩,
  ⟨4109606,4356695⟩,
  ⟨4109487,4356583⟩,
  ⟨4109369,4356470⟩,
  ⟨4109250,4356358⟩,
  ⟨4109132,4356246⟩,
  ⟨4109013,4356133⟩,
  ⟨4108895,4356021⟩,
  ⟨4108777,4355909⟩,
  ⟨4108658,4355796⟩,
  ⟨4108540,4355684⟩
]

theorem screenA387000Block03872_03904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03872 screenA387000Boundary03904 screenA387000Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3872 screenA387000Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03904_03936 : List CellEndpoint := [
  ⟨4108422,4355572⟩,
  ⟨4108303,4355460⟩,
  ⟨4108185,4355348⟩,
  ⟨4108067,4355235⟩,
  ⟨4107949,4355123⟩,
  ⟨4107830,4355011⟩,
  ⟨4107712,4354899⟩,
  ⟨4107594,4354787⟩,
  ⟨4107476,4354675⟩,
  ⟨4107358,4354563⟩,
  ⟨4107240,4354451⟩,
  ⟨4107122,4354339⟩,
  ⟨4107004,4354227⟩,
  ⟨4106886,4354116⟩,
  ⟨4106768,4354004⟩,
  ⟨4106650,4353892⟩,
  ⟨4106532,4353780⟩,
  ⟨4106414,4353668⟩,
  ⟨4106296,4353556⟩,
  ⟨4106179,4353445⟩,
  ⟨4106061,4353333⟩,
  ⟨4105943,4353221⟩,
  ⟨4105825,4353110⟩,
  ⟨4105708,4352998⟩,
  ⟨4105590,4352887⟩,
  ⟨4105472,4352775⟩,
  ⟨4105355,4352663⟩,
  ⟨4105237,4352552⟩,
  ⟨4105119,4352440⟩,
  ⟨4105002,4352329⟩,
  ⟨4104884,4352217⟩,
  ⟨4104767,4352106⟩
]

theorem screenA387000Block03904_03936 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03904 screenA387000Boundary03936 screenA387000Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3904 screenA387000Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03936_03968 : List CellEndpoint := [
  ⟨4104649,4351995⟩,
  ⟨4104532,4351883⟩,
  ⟨4104415,4351772⟩,
  ⟨4104297,4351661⟩,
  ⟨4104180,4351549⟩,
  ⟨4104063,4351438⟩,
  ⟨4103945,4351327⟩,
  ⟨4103828,4351216⟩,
  ⟨4103711,4351104⟩,
  ⟨4103594,4350993⟩,
  ⟨4103476,4350882⟩,
  ⟨4103359,4350771⟩,
  ⟨4103242,4350660⟩,
  ⟨4103125,4350549⟩,
  ⟨4103008,4350438⟩,
  ⟨4102891,4350327⟩,
  ⟨4102774,4350216⟩,
  ⟨4102657,4350105⟩,
  ⟨4102540,4349994⟩,
  ⟨4102423,4349883⟩,
  ⟨4102306,4349772⟩,
  ⟨4102189,4349661⟩,
  ⟨4102072,4349551⟩,
  ⟨4101955,4349440⟩,
  ⟨4101838,4349329⟩,
  ⟨4101722,4349218⟩,
  ⟨4101605,4349108⟩,
  ⟨4101488,4348997⟩,
  ⟨4101371,4348886⟩,
  ⟨4101255,4348775⟩,
  ⟨4101138,4348665⟩,
  ⟨4101021,4348554⟩
]

theorem screenA387000Block03936_03968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03936 screenA387000Boundary03968 screenA387000Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3936 screenA387000Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03968_04000 : List CellEndpoint := [
  ⟨4100905,4348444⟩,
  ⟨4100788,4348333⟩,
  ⟨4100672,4348223⟩,
  ⟨4100555,4348112⟩,
  ⟨4100439,4348002⟩,
  ⟨4100322,4347891⟩,
  ⟨4100206,4347781⟩,
  ⟨4100089,4347670⟩,
  ⟨4099973,4347560⟩,
  ⟨4099856,4347450⟩,
  ⟨4099740,4347339⟩,
  ⟨4099624,4347229⟩,
  ⟨4099508,4347119⟩,
  ⟨4099391,4347008⟩,
  ⟨4099275,4346898⟩,
  ⟨4099159,4346788⟩,
  ⟨4099043,4346678⟩,
  ⟨4098926,4346568⟩,
  ⟨4098810,4346458⟩,
  ⟨4098694,4346348⟩,
  ⟨4098578,4346237⟩,
  ⟨4098462,4346127⟩,
  ⟨4098346,4346017⟩,
  ⟨4098230,4345907⟩,
  ⟨4098114,4345797⟩,
  ⟨4097998,4345687⟩,
  ⟨4097882,4345578⟩,
  ⟨4097766,4345468⟩,
  ⟨4097650,4345358⟩,
  ⟨4097534,4345248⟩,
  ⟨4097419,4345138⟩,
  ⟨4097303,4345028⟩
]

theorem screenA387000Block03968_04000 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03968 screenA387000Boundary04000 screenA387000Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 3968 screenA387000Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04000_04032 : List CellEndpoint := [
  ⟨4097187,4344919⟩,
  ⟨4097071,4344809⟩,
  ⟨4096956,4344699⟩,
  ⟨4096840,4344589⟩,
  ⟨4096724,4344480⟩,
  ⟨4096609,4344370⟩,
  ⟨4096493,4344260⟩,
  ⟨4096377,4344151⟩,
  ⟨4096262,4344041⟩,
  ⟨4096146,4343932⟩,
  ⟨4096031,4343822⟩,
  ⟨4095915,4343713⟩,
  ⟨4095800,4343603⟩,
  ⟨4095684,4343494⟩,
  ⟨4095569,4343384⟩,
  ⟨4095454,4343275⟩,
  ⟨4095338,4343166⟩,
  ⟨4095223,4343056⟩,
  ⟨4095108,4342947⟩,
  ⟨4094992,4342838⟩,
  ⟨4094877,4342728⟩,
  ⟨4094762,4342619⟩,
  ⟨4094647,4342510⟩,
  ⟨4094531,4342401⟩,
  ⟨4094416,4342291⟩,
  ⟨4094301,4342182⟩,
  ⟨4094186,4342073⟩,
  ⟨4094071,4341964⟩,
  ⟨4093956,4341855⟩,
  ⟨4093841,4341746⟩,
  ⟨4093726,4341637⟩,
  ⟨4093611,4341528⟩
]

theorem screenA387000Block04000_04032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04000 screenA387000Boundary04032 screenA387000Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4000 screenA387000Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04032_04064 : List CellEndpoint := [
  ⟨4093496,4341419⟩,
  ⟨4093381,4341310⟩,
  ⟨4093266,4341201⟩,
  ⟨4093151,4341092⟩,
  ⟨4093036,4340983⟩,
  ⟨4092922,4340874⟩,
  ⟨4092807,4340766⟩,
  ⟨4092692,4340657⟩,
  ⟨4092577,4340548⟩,
  ⟨4092463,4340439⟩,
  ⟨4092348,4340330⟩,
  ⟨4092233,4340222⟩,
  ⟨4092119,4340113⟩,
  ⟨4092004,4340004⟩,
  ⟨4091889,4339896⟩,
  ⟨4091775,4339787⟩,
  ⟨4091660,4339679⟩,
  ⟨4091546,4339570⟩,
  ⟨4091431,4339461⟩,
  ⟨4091317,4339353⟩,
  ⟨4091202,4339244⟩,
  ⟨4091088,4339136⟩,
  ⟨4090974,4339028⟩,
  ⟨4090859,4338919⟩,
  ⟨4090745,4338811⟩,
  ⟨4090631,4338702⟩,
  ⟨4090516,4338594⟩,
  ⟨4090402,4338486⟩,
  ⟨4090288,4338377⟩,
  ⟨4090174,4338269⟩,
  ⟨4090059,4338161⟩,
  ⟨4089945,4338053⟩
]

theorem screenA387000Block04032_04064 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04032 screenA387000Boundary04064 screenA387000Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4032 screenA387000Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows04064_04096 : List CellEndpoint := [
  ⟨4089831,4337944⟩,
  ⟨4089717,4337836⟩,
  ⟨4089603,4337728⟩,
  ⟨4089489,4337620⟩,
  ⟨4089375,4337512⟩,
  ⟨4089261,4337404⟩,
  ⟨4089147,4337296⟩,
  ⟨4089033,4337188⟩,
  ⟨4088919,4337080⟩,
  ⟨4088805,4336972⟩,
  ⟨4088691,4336864⟩,
  ⟨4088577,4336756⟩,
  ⟨4088463,4336648⟩,
  ⟨4088350,4336540⟩,
  ⟨4088236,4336432⟩,
  ⟨4088122,4336324⟩,
  ⟨4088008,4336217⟩,
  ⟨4087895,4336109⟩,
  ⟨4087781,4336001⟩,
  ⟨4087667,4335893⟩,
  ⟨4087554,4335785⟩,
  ⟨4087440,4335678⟩,
  ⟨4087326,4335570⟩,
  ⟨4087213,4335462⟩,
  ⟨4087099,4335355⟩,
  ⟨4086986,4335247⟩,
  ⟨4086872,4335140⟩,
  ⟨4086759,4335032⟩,
  ⟨4086645,4334925⟩,
  ⟨4086532,4334817⟩,
  ⟨4086419,4334710⟩,
  ⟨4086305,4334602⟩
]

theorem screenA387000Block04064_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04064 screenA387000Boundary04096 screenA387000Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 4064 screenA387000Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows03584_03648 : List CellEndpoint := screenA387000Rows03584_03616++screenA387000Rows03616_03648
theorem screenA387000Block03584_03648 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03584 screenA387000Boundary03648 screenA387000Rows03584_03648 :=
  screenA387000Block03584_03616.append screenA387000Block03616_03648

def screenA387000Rows03648_03712 : List CellEndpoint := screenA387000Rows03648_03680++screenA387000Rows03680_03712
theorem screenA387000Block03648_03712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03648 screenA387000Boundary03712 screenA387000Rows03648_03712 :=
  screenA387000Block03648_03680.append screenA387000Block03680_03712

def screenA387000Rows03584_03712 : List CellEndpoint := screenA387000Rows03584_03648++screenA387000Rows03648_03712
theorem screenA387000Block03584_03712 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03584 screenA387000Boundary03712 screenA387000Rows03584_03712 :=
  screenA387000Block03584_03648.append screenA387000Block03648_03712

def screenA387000Rows03712_03776 : List CellEndpoint := screenA387000Rows03712_03744++screenA387000Rows03744_03776
theorem screenA387000Block03712_03776 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03712 screenA387000Boundary03776 screenA387000Rows03712_03776 :=
  screenA387000Block03712_03744.append screenA387000Block03744_03776

def screenA387000Rows03776_03840 : List CellEndpoint := screenA387000Rows03776_03808++screenA387000Rows03808_03840
theorem screenA387000Block03776_03840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03776 screenA387000Boundary03840 screenA387000Rows03776_03840 :=
  screenA387000Block03776_03808.append screenA387000Block03808_03840

def screenA387000Rows03712_03840 : List CellEndpoint := screenA387000Rows03712_03776++screenA387000Rows03776_03840
theorem screenA387000Block03712_03840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03712 screenA387000Boundary03840 screenA387000Rows03712_03840 :=
  screenA387000Block03712_03776.append screenA387000Block03776_03840

def screenA387000Rows03584_03840 : List CellEndpoint := screenA387000Rows03584_03712++screenA387000Rows03712_03840
theorem screenA387000Block03584_03840 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03584 screenA387000Boundary03840 screenA387000Rows03584_03840 :=
  screenA387000Block03584_03712.append screenA387000Block03712_03840

def screenA387000Rows03840_03904 : List CellEndpoint := screenA387000Rows03840_03872++screenA387000Rows03872_03904
theorem screenA387000Block03840_03904 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03840 screenA387000Boundary03904 screenA387000Rows03840_03904 :=
  screenA387000Block03840_03872.append screenA387000Block03872_03904

def screenA387000Rows03904_03968 : List CellEndpoint := screenA387000Rows03904_03936++screenA387000Rows03936_03968
theorem screenA387000Block03904_03968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03904 screenA387000Boundary03968 screenA387000Rows03904_03968 :=
  screenA387000Block03904_03936.append screenA387000Block03936_03968

def screenA387000Rows03840_03968 : List CellEndpoint := screenA387000Rows03840_03904++screenA387000Rows03904_03968
theorem screenA387000Block03840_03968 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03840 screenA387000Boundary03968 screenA387000Rows03840_03968 :=
  screenA387000Block03840_03904.append screenA387000Block03904_03968

def screenA387000Rows03968_04032 : List CellEndpoint := screenA387000Rows03968_04000++screenA387000Rows04000_04032
theorem screenA387000Block03968_04032 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03968 screenA387000Boundary04032 screenA387000Rows03968_04032 :=
  screenA387000Block03968_04000.append screenA387000Block04000_04032

def screenA387000Rows04032_04096 : List CellEndpoint := screenA387000Rows04032_04064++screenA387000Rows04064_04096
theorem screenA387000Block04032_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary04032 screenA387000Boundary04096 screenA387000Rows04032_04096 :=
  screenA387000Block04032_04064.append screenA387000Block04064_04096

def screenA387000Rows03968_04096 : List CellEndpoint := screenA387000Rows03968_04032++screenA387000Rows04032_04096
theorem screenA387000Block03968_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03968 screenA387000Boundary04096 screenA387000Rows03968_04096 :=
  screenA387000Block03968_04032.append screenA387000Block04032_04096

def screenA387000Rows03840_04096 : List CellEndpoint := screenA387000Rows03840_03968++screenA387000Rows03968_04096
theorem screenA387000Block03840_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03840 screenA387000Boundary04096 screenA387000Rows03840_04096 :=
  screenA387000Block03840_03968.append screenA387000Block03968_04096

def screenA387000Rows03584_04096 : List CellEndpoint := screenA387000Rows03584_03840++screenA387000Rows03840_04096
theorem screenA387000Block03584_04096 : GridCertificateBlock screenA387000Parameters screenA387000Boundary03584 screenA387000Boundary04096 screenA387000Rows03584_04096 :=
  screenA387000Block03584_03840.append screenA387000Block03840_04096

end V8.RealModel.ScreenGrid
