import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows02560_02592 : List CellEndpoint := [
  ⟨4157382,4402077⟩,
  ⟨4157203,4401907⟩,
  ⟨4157025,4401738⟩,
  ⟨4156847,4401569⟩,
  ⟨4156668,4401400⟩,
  ⟨4156490,4401230⟩,
  ⟨4156312,4401061⟩,
  ⟨4156134,4400892⟩,
  ⟨4155956,4400723⟩,
  ⟨4155778,4400554⟩,
  ⟨4155600,4400385⟩,
  ⟨4155422,4400216⟩,
  ⟨4155245,4400048⟩,
  ⟨4155067,4399879⟩,
  ⟨4154889,4399710⟩,
  ⟨4154712,4399542⟩,
  ⟨4154534,4399373⟩,
  ⟨4154357,4399205⟩,
  ⟨4154179,4399036⟩,
  ⟨4154002,4398868⟩,
  ⟨4153825,4398700⟩,
  ⟨4153648,4398531⟩,
  ⟨4153471,4398363⟩,
  ⟨4153294,4398195⟩,
  ⟨4153116,4398027⟩,
  ⟨4152940,4397859⟩,
  ⟨4152763,4397691⟩,
  ⟨4152586,4397523⟩,
  ⟨4152409,4397355⟩,
  ⟨4152232,4397188⟩,
  ⟨4152056,4397020⟩,
  ⟨4151879,4396852⟩
]

theorem screenA213700Block02560_02592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02560 screenA213700Boundary02592 screenA213700Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2560 screenA213700Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02592_02624 : List CellEndpoint := [
  ⟨4151703,4396685⟩,
  ⟨4151526,4396517⟩,
  ⟨4151350,4396350⟩,
  ⟨4151173,4396182⟩,
  ⟨4150997,4396015⟩,
  ⟨4150821,4395848⟩,
  ⟨4150645,4395680⟩,
  ⟨4150469,4395513⟩,
  ⟨4150293,4395346⟩,
  ⟨4150117,4395179⟩,
  ⟨4149941,4395012⟩,
  ⟨4149765,4394845⟩,
  ⟨4149589,4394678⟩,
  ⟨4149414,4394511⟩,
  ⟨4149238,4394345⟩,
  ⟨4149062,4394178⟩,
  ⟨4148887,4394011⟩,
  ⟨4148711,4393845⟩,
  ⟨4148536,4393678⟩,
  ⟨4148360,4393512⟩,
  ⟨4148185,4393345⟩,
  ⟨4148010,4393179⟩,
  ⟨4147835,4393013⟩,
  ⟨4147660,4392846⟩,
  ⟨4147485,4392680⟩,
  ⟨4147310,4392514⟩,
  ⟨4147135,4392348⟩,
  ⟨4146960,4392182⟩,
  ⟨4146785,4392016⟩,
  ⟨4146610,4391850⟩,
  ⟨4146436,4391684⟩,
  ⟨4146261,4391519⟩
]

theorem screenA213700Block02592_02624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02592 screenA213700Boundary02624 screenA213700Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2592 screenA213700Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02624_02656 : List CellEndpoint := [
  ⟨4146086,4391353⟩,
  ⟨4145912,4391187⟩,
  ⟨4145737,4391022⟩,
  ⟨4145563,4390856⟩,
  ⟨4145389,4390691⟩,
  ⟨4145214,4390525⟩,
  ⟨4145040,4390360⟩,
  ⟨4144866,4390194⟩,
  ⟨4144692,4390029⟩,
  ⟨4144518,4389864⟩,
  ⟨4144344,4389699⟩,
  ⟨4144170,4389534⟩,
  ⟨4143996,4389369⟩,
  ⟨4143822,4389204⟩,
  ⟨4143649,4389039⟩,
  ⟨4143475,4388874⟩,
  ⟨4143301,4388709⟩,
  ⟨4143128,4388544⟩,
  ⟨4142954,4388380⟩,
  ⟨4142781,4388215⟩,
  ⟨4142607,4388050⟩,
  ⟨4142434,4387886⟩,
  ⟨4142261,4387721⟩,
  ⟨4142087,4387557⟩,
  ⟨4141914,4387393⟩,
  ⟨4141741,4387228⟩,
  ⟨4141568,4387064⟩,
  ⟨4141395,4386900⟩,
  ⟨4141222,4386736⟩,
  ⟨4141049,4386572⟩,
  ⟨4140877,4386408⟩,
  ⟨4140704,4386244⟩
]

theorem screenA213700Block02624_02656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02624 screenA213700Boundary02656 screenA213700Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2624 screenA213700Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02656_02688 : List CellEndpoint := [
  ⟨4140531,4386080⟩,
  ⟨4140359,4385916⟩,
  ⟨4140186,4385752⟩,
  ⟨4140014,4385588⟩,
  ⟨4139841,4385425⟩,
  ⟨4139669,4385261⟩,
  ⟨4139496,4385098⟩,
  ⟨4139324,4384934⟩,
  ⟨4139152,4384771⟩,
  ⟨4138980,4384607⟩,
  ⟨4138808,4384444⟩,
  ⟨4138636,4384280⟩,
  ⟨4138464,4384117⟩,
  ⟨4138292,4383954⟩,
  ⟨4138120,4383791⟩,
  ⟨4137948,4383628⟩,
  ⟨4137776,4383465⟩,
  ⟨4137605,4383302⟩,
  ⟨4137433,4383139⟩,
  ⟨4137261,4382976⟩,
  ⟨4137090,4382813⟩,
  ⟨4136918,4382651⟩,
  ⟨4136747,4382488⟩,
  ⟨4136576,4382325⟩,
  ⟨4136404,4382163⟩,
  ⟨4136233,4382000⟩,
  ⟨4136062,4381838⟩,
  ⟨4135891,4381675⟩,
  ⟨4135720,4381513⟩,
  ⟨4135549,4381351⟩,
  ⟨4135378,4381188⟩,
  ⟨4135207,4381026⟩
]

theorem screenA213700Block02656_02688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02656 screenA213700Boundary02688 screenA213700Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2656 screenA213700Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02688_02720 : List CellEndpoint := [
  ⟨4135036,4380864⟩,
  ⟨4134865,4380702⟩,
  ⟨4134694,4380540⟩,
  ⟨4134524,4380378⟩,
  ⟨4134353,4380216⟩,
  ⟨4134183,4380054⟩,
  ⟨4134012,4379892⟩,
  ⟨4133842,4379731⟩,
  ⟨4133671,4379569⟩,
  ⟨4133501,4379407⟩,
  ⟨4133331,4379246⟩,
  ⟨4133161,4379084⟩,
  ⟨4132990,4378923⟩,
  ⟨4132820,4378761⟩,
  ⟨4132650,4378600⟩,
  ⟨4132480,4378439⟩,
  ⟨4132310,4378277⟩,
  ⟨4132141,4378116⟩,
  ⟨4131971,4377955⟩,
  ⟨4131801,4377794⟩,
  ⟨4131631,4377633⟩,
  ⟨4131462,4377472⟩,
  ⟨4131292,4377311⟩,
  ⟨4131122,4377150⟩,
  ⟨4130953,4376989⟩,
  ⟨4130784,4376829⟩,
  ⟨4130614,4376668⟩,
  ⟨4130445,4376507⟩,
  ⟨4130276,4376347⟩,
  ⟨4130106,4376186⟩,
  ⟨4129937,4376025⟩,
  ⟨4129768,4375865⟩
]

theorem screenA213700Block02688_02720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02688 screenA213700Boundary02720 screenA213700Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2688 screenA213700Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02720_02752 : List CellEndpoint := [
  ⟨4129599,4375705⟩,
  ⟨4129430,4375544⟩,
  ⟨4129261,4375384⟩,
  ⟨4129092,4375224⟩,
  ⟨4128924,4375064⟩,
  ⟨4128755,4374903⟩,
  ⟨4128586,4374743⟩,
  ⟨4128418,4374583⟩,
  ⟨4128249,4374423⟩,
  ⟨4128081,4374263⟩,
  ⟨4127912,4374104⟩,
  ⟨4127744,4373944⟩,
  ⟨4127575,4373784⟩,
  ⟨4127407,4373624⟩,
  ⟨4127239,4373465⟩,
  ⟨4127071,4373305⟩,
  ⟨4126902,4373146⟩,
  ⟨4126734,4372986⟩,
  ⟨4126566,4372827⟩,
  ⟨4126398,4372667⟩,
  ⟨4126230,4372508⟩,
  ⟨4126063,4372349⟩,
  ⟨4125895,4372189⟩,
  ⟨4125727,4372030⟩,
  ⟨4125559,4371871⟩,
  ⟨4125392,4371712⟩,
  ⟨4125224,4371553⟩,
  ⟨4125057,4371394⟩,
  ⟨4124889,4371235⟩,
  ⟨4124722,4371076⟩,
  ⟨4124554,4370917⟩,
  ⟨4124387,4370759⟩
]

theorem screenA213700Block02720_02752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02720 screenA213700Boundary02752 screenA213700Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2720 screenA213700Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02752_02784 : List CellEndpoint := [
  ⟨4124220,4370600⟩,
  ⟨4124052,4370441⟩,
  ⟨4123885,4370283⟩,
  ⟨4123718,4370124⟩,
  ⟨4123551,4369966⟩,
  ⟨4123384,4369807⟩,
  ⟨4123217,4369649⟩,
  ⟨4123050,4369491⟩,
  ⟨4122884,4369332⟩,
  ⟨4122717,4369174⟩,
  ⟨4122550,4369016⟩,
  ⟨4122383,4368858⟩,
  ⟨4122217,4368700⟩,
  ⟨4122050,4368542⟩,
  ⟨4121884,4368384⟩,
  ⟨4121717,4368226⟩,
  ⟨4121551,4368068⟩,
  ⟨4121385,4367910⟩,
  ⟨4121218,4367752⟩,
  ⟨4121052,4367595⟩,
  ⟨4120886,4367437⟩,
  ⟨4120720,4367279⟩,
  ⟨4120554,4367122⟩,
  ⟨4120388,4366964⟩,
  ⟨4120222,4366807⟩,
  ⟨4120056,4366649⟩,
  ⟨4119890,4366492⟩,
  ⟨4119724,4366335⟩,
  ⟨4119558,4366177⟩,
  ⟨4119393,4366020⟩,
  ⟨4119227,4365863⟩,
  ⟨4119062,4365706⟩
]

theorem screenA213700Block02752_02784 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02752 screenA213700Boundary02784 screenA213700Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2752 screenA213700Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02784_02816 : List CellEndpoint := [
  ⟨4118896,4365549⟩,
  ⟨4118731,4365392⟩,
  ⟨4118565,4365235⟩,
  ⟨4118400,4365078⟩,
  ⟨4118234,4364921⟩,
  ⟨4118069,4364765⟩,
  ⟨4117904,4364608⟩,
  ⟨4117739,4364451⟩,
  ⟨4117574,4364294⟩,
  ⟨4117409,4364138⟩,
  ⟨4117244,4363981⟩,
  ⟨4117079,4363825⟩,
  ⟨4116914,4363668⟩,
  ⟨4116749,4363512⟩,
  ⟨4116584,4363356⟩,
  ⟨4116419,4363199⟩,
  ⟨4116255,4363043⟩,
  ⟨4116090,4362887⟩,
  ⟨4115926,4362731⟩,
  ⟨4115761,4362575⟩,
  ⟨4115597,4362419⟩,
  ⟨4115432,4362263⟩,
  ⟨4115268,4362107⟩,
  ⟨4115103,4361951⟩,
  ⟨4114939,4361795⟩,
  ⟨4114775,4361639⟩,
  ⟨4114611,4361484⟩,
  ⟨4114447,4361328⟩,
  ⟨4114283,4361172⟩,
  ⟨4114119,4361017⟩,
  ⟨4113955,4360861⟩,
  ⟨4113791,4360706⟩
]

theorem screenA213700Block02784_02816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02784 screenA213700Boundary02816 screenA213700Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2784 screenA213700Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02816_02848 : List CellEndpoint := [
  ⟨4113627,4360550⟩,
  ⟨4113463,4360395⟩,
  ⟨4113300,4360240⟩,
  ⟨4113136,4360084⟩,
  ⟨4112972,4359929⟩,
  ⟨4112809,4359774⟩,
  ⟨4112645,4359619⟩,
  ⟨4112482,4359464⟩,
  ⟨4112318,4359309⟩,
  ⟨4112155,4359154⟩,
  ⟨4111991,4358999⟩,
  ⟨4111828,4358844⟩,
  ⟨4111665,4358689⟩,
  ⟨4111502,4358535⟩,
  ⟨4111339,4358380⟩,
  ⟨4111176,4358225⟩,
  ⟨4111013,4358070⟩,
  ⟨4110850,4357916⟩,
  ⟨4110687,4357761⟩,
  ⟨4110524,4357607⟩,
  ⟨4110361,4357452⟩,
  ⟨4110198,4357298⟩,
  ⟨4110036,4357144⟩,
  ⟨4109873,4356989⟩,
  ⟨4109710,4356835⟩,
  ⟨4109548,4356681⟩,
  ⟨4109385,4356527⟩,
  ⟨4109223,4356373⟩,
  ⟨4109061,4356219⟩,
  ⟨4108898,4356065⟩,
  ⟨4108736,4355911⟩,
  ⟨4108574,4355757⟩
]

theorem screenA213700Block02816_02848 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02816 screenA213700Boundary02848 screenA213700Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2816 screenA213700Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02848_02880 : List CellEndpoint := [
  ⟨4108412,4355603⟩,
  ⟨4108249,4355449⟩,
  ⟨4108087,4355296⟩,
  ⟨4107925,4355142⟩,
  ⟨4107763,4354988⟩,
  ⟨4107601,4354835⟩,
  ⟨4107439,4354681⟩,
  ⟨4107278,4354528⟩,
  ⟨4107116,4354374⟩,
  ⟨4106954,4354221⟩,
  ⟨4106792,4354068⟩,
  ⟨4106631,4353914⟩,
  ⟨4106469,4353761⟩,
  ⟨4106308,4353608⟩,
  ⟨4106146,4353455⟩,
  ⟨4105985,4353302⟩,
  ⟨4105823,4353149⟩,
  ⟨4105662,4352996⟩,
  ⟨4105501,4352843⟩,
  ⟨4105340,4352690⟩,
  ⟨4105179,4352537⟩,
  ⟨4105017,4352384⟩,
  ⟨4104856,4352231⟩,
  ⟨4104695,4352078⟩,
  ⟨4104534,4351926⟩,
  ⟨4104373,4351773⟩,
  ⟨4104213,4351621⟩,
  ⟨4104052,4351468⟩,
  ⟨4103891,4351316⟩,
  ⟨4103730,4351163⟩,
  ⟨4103570,4351011⟩,
  ⟨4103409,4350858⟩
]

theorem screenA213700Block02848_02880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02848 screenA213700Boundary02880 screenA213700Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2848 screenA213700Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02880_02912 : List CellEndpoint := [
  ⟨4103248,4350706⟩,
  ⟨4103088,4350554⟩,
  ⟨4102927,4350402⟩,
  ⟨4102767,4350250⟩,
  ⟨4102607,4350098⟩,
  ⟨4102446,4349946⟩,
  ⟨4102286,4349794⟩,
  ⟨4102126,4349642⟩,
  ⟨4101966,4349490⟩,
  ⟨4101806,4349338⟩,
  ⟨4101645,4349186⟩,
  ⟨4101485,4349034⟩,
  ⟨4101325,4348883⟩,
  ⟨4101166,4348731⟩,
  ⟨4101006,4348579⟩,
  ⟨4100846,4348428⟩,
  ⟨4100686,4348276⟩,
  ⟨4100526,4348125⟩,
  ⟨4100367,4347973⟩,
  ⟨4100207,4347822⟩,
  ⟨4100048,4347671⟩,
  ⟨4099888,4347519⟩,
  ⟨4099729,4347368⟩,
  ⟨4099569,4347217⟩,
  ⟨4099410,4347066⟩,
  ⟨4099250,4346915⟩,
  ⟨4099091,4346764⟩,
  ⟨4098932,4346613⟩,
  ⟨4098773,4346462⟩,
  ⟨4098614,4346311⟩,
  ⟨4098454,4346160⟩,
  ⟨4098295,4346009⟩
]

theorem screenA213700Block02880_02912 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02880 screenA213700Boundary02912 screenA213700Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2880 screenA213700Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02912_02944 : List CellEndpoint := [
  ⟨4098136,4345858⟩,
  ⟨4097978,4345708⟩,
  ⟨4097819,4345557⟩,
  ⟨4097660,4345406⟩,
  ⟨4097501,4345256⟩,
  ⟨4097342,4345105⟩,
  ⟨4097184,4344955⟩,
  ⟨4097025,4344804⟩,
  ⟨4096866,4344654⟩,
  ⟨4096708,4344504⟩,
  ⟨4096549,4344353⟩,
  ⟨4096391,4344203⟩,
  ⟨4096232,4344053⟩,
  ⟨4096074,4343903⟩,
  ⟨4095916,4343753⟩,
  ⟨4095758,4343603⟩,
  ⟨4095599,4343453⟩,
  ⟨4095441,4343303⟩,
  ⟨4095283,4343153⟩,
  ⟨4095125,4343003⟩,
  ⟨4094967,4342853⟩,
  ⟨4094809,4342703⟩,
  ⟨4094651,4342553⟩,
  ⟨4094493,4342404⟩,
  ⟨4094336,4342254⟩,
  ⟨4094178,4342105⟩,
  ⟨4094020,4341955⟩,
  ⟨4093862,4341805⟩,
  ⟨4093705,4341656⟩,
  ⟨4093547,4341507⟩,
  ⟨4093390,4341357⟩,
  ⟨4093232,4341208⟩
]

theorem screenA213700Block02912_02944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02912 screenA213700Boundary02944 screenA213700Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2912 screenA213700Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02944_02976 : List CellEndpoint := [
  ⟨4093075,4341059⟩,
  ⟨4092917,4340909⟩,
  ⟨4092760,4340760⟩,
  ⟨4092603,4340611⟩,
  ⟨4092445,4340462⟩,
  ⟨4092288,4340313⟩,
  ⟨4092131,4340164⟩,
  ⟨4091974,4340015⟩,
  ⟨4091817,4339866⟩,
  ⟨4091660,4339717⟩,
  ⟨4091503,4339568⟩,
  ⟨4091346,4339420⟩,
  ⟨4091189,4339271⟩,
  ⟨4091032,4339122⟩,
  ⟨4090876,4338974⟩,
  ⟨4090719,4338825⟩,
  ⟨4090562,4338676⟩,
  ⟨4090406,4338528⟩,
  ⟨4090249,4338380⟩,
  ⟨4090093,4338231⟩,
  ⟨4089936,4338083⟩,
  ⟨4089780,4337934⟩,
  ⟨4089623,4337786⟩,
  ⟨4089467,4337638⟩,
  ⟨4089311,4337490⟩,
  ⟨4089154,4337342⟩,
  ⟨4088998,4337194⟩,
  ⟨4088842,4337046⟩,
  ⟨4088686,4336898⟩,
  ⟨4088530,4336750⟩,
  ⟨4088374,4336602⟩,
  ⟨4088218,4336454⟩
]

theorem screenA213700Block02944_02976 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02944 screenA213700Boundary02976 screenA213700Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2944 screenA213700Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02976_03008 : List CellEndpoint := [
  ⟨4088062,4336306⟩,
  ⟨4087906,4336158⟩,
  ⟨4087750,4336010⟩,
  ⟨4087595,4335863⟩,
  ⟨4087439,4335715⟩,
  ⟨4087283,4335568⟩,
  ⟨4087128,4335420⟩,
  ⟨4086972,4335273⟩,
  ⟨4086816,4335125⟩,
  ⟨4086661,4334978⟩,
  ⟨4086506,4334830⟩,
  ⟨4086350,4334683⟩,
  ⟨4086195,4334536⟩,
  ⟨4086039,4334388⟩,
  ⟨4085884,4334241⟩,
  ⟨4085729,4334094⟩,
  ⟨4085574,4333947⟩,
  ⟨4085419,4333800⟩,
  ⟨4085264,4333653⟩,
  ⟨4085109,4333506⟩,
  ⟨4084954,4333359⟩,
  ⟨4084799,4333212⟩,
  ⟨4084644,4333065⟩,
  ⟨4084489,4332919⟩,
  ⟨4084334,4332772⟩,
  ⟨4084179,4332625⟩,
  ⟨4084025,4332479⟩,
  ⟨4083870,4332332⟩,
  ⟨4083716,4332185⟩,
  ⟨4083561,4332039⟩,
  ⟨4083406,4331892⟩,
  ⟨4083252,4331746⟩
]

theorem screenA213700Block02976_03008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02976 screenA213700Boundary03008 screenA213700Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2976 screenA213700Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03008_03040 : List CellEndpoint := [
  ⟨4083098,4331600⟩,
  ⟨4082943,4331453⟩,
  ⟨4082789,4331307⟩,
  ⟨4082635,4331161⟩,
  ⟨4082480,4331014⟩,
  ⟨4082326,4330868⟩,
  ⟨4082172,4330722⟩,
  ⟨4082018,4330576⟩,
  ⟨4081864,4330430⟩,
  ⟨4081710,4330284⟩,
  ⟨4081556,4330138⟩,
  ⟨4081402,4329992⟩,
  ⟨4081248,4329846⟩,
  ⟨4081094,4329700⟩,
  ⟨4080940,4329555⟩,
  ⟨4080787,4329409⟩,
  ⟨4080633,4329263⟩,
  ⟨4080479,4329118⟩,
  ⟨4080326,4328972⟩,
  ⟨4080172,4328826⟩,
  ⟨4080019,4328681⟩,
  ⟨4079865,4328535⟩,
  ⟨4079712,4328390⟩,
  ⟨4079558,4328245⟩,
  ⟨4079405,4328099⟩,
  ⟨4079252,4327954⟩,
  ⟨4079099,4327809⟩,
  ⟨4078945,4327664⟩,
  ⟨4078792,4327518⟩,
  ⟨4078639,4327373⟩,
  ⟨4078486,4327228⟩,
  ⟨4078333,4327083⟩
]

theorem screenA213700Block03008_03040 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03008 screenA213700Boundary03040 screenA213700Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3008 screenA213700Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows03040_03072 : List CellEndpoint := [
  ⟨4078180,4326938⟩,
  ⟨4078027,4326793⟩,
  ⟨4077874,4326648⟩,
  ⟨4077722,4326504⟩,
  ⟨4077569,4326359⟩,
  ⟨4077416,4326214⟩,
  ⟨4077263,4326069⟩,
  ⟨4077111,4325924⟩,
  ⟨4076958,4325780⟩,
  ⟨4076805,4325635⟩,
  ⟨4076653,4325491⟩,
  ⟨4076501,4325346⟩,
  ⟨4076348,4325202⟩,
  ⟨4076196,4325057⟩,
  ⟨4076043,4324913⟩,
  ⟨4075891,4324769⟩,
  ⟨4075739,4324624⟩,
  ⟨4075587,4324480⟩,
  ⟨4075434,4324336⟩,
  ⟨4075282,4324192⟩,
  ⟨4075130,4324047⟩,
  ⟨4074978,4323903⟩,
  ⟨4074826,4323759⟩,
  ⟨4074674,4323615⟩,
  ⟨4074522,4323471⟩,
  ⟨4074371,4323327⟩,
  ⟨4074219,4323184⟩,
  ⟨4074067,4323040⟩,
  ⟨4073915,4322896⟩,
  ⟨4073764,4322752⟩,
  ⟨4073612,4322608⟩,
  ⟨4073460,4322465⟩
]

theorem screenA213700Block03040_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03040 screenA213700Boundary03072 screenA213700Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 3040 screenA213700Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02560_02624 : List CellEndpoint := screenA213700Rows02560_02592++screenA213700Rows02592_02624
theorem screenA213700Block02560_02624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02560 screenA213700Boundary02624 screenA213700Rows02560_02624 :=
  screenA213700Block02560_02592.append screenA213700Block02592_02624

def screenA213700Rows02624_02688 : List CellEndpoint := screenA213700Rows02624_02656++screenA213700Rows02656_02688
theorem screenA213700Block02624_02688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02624 screenA213700Boundary02688 screenA213700Rows02624_02688 :=
  screenA213700Block02624_02656.append screenA213700Block02656_02688

def screenA213700Rows02560_02688 : List CellEndpoint := screenA213700Rows02560_02624++screenA213700Rows02624_02688
theorem screenA213700Block02560_02688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02560 screenA213700Boundary02688 screenA213700Rows02560_02688 :=
  screenA213700Block02560_02624.append screenA213700Block02624_02688

def screenA213700Rows02688_02752 : List CellEndpoint := screenA213700Rows02688_02720++screenA213700Rows02720_02752
theorem screenA213700Block02688_02752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02688 screenA213700Boundary02752 screenA213700Rows02688_02752 :=
  screenA213700Block02688_02720.append screenA213700Block02720_02752

def screenA213700Rows02752_02816 : List CellEndpoint := screenA213700Rows02752_02784++screenA213700Rows02784_02816
theorem screenA213700Block02752_02816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02752 screenA213700Boundary02816 screenA213700Rows02752_02816 :=
  screenA213700Block02752_02784.append screenA213700Block02784_02816

def screenA213700Rows02688_02816 : List CellEndpoint := screenA213700Rows02688_02752++screenA213700Rows02752_02816
theorem screenA213700Block02688_02816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02688 screenA213700Boundary02816 screenA213700Rows02688_02816 :=
  screenA213700Block02688_02752.append screenA213700Block02752_02816

def screenA213700Rows02560_02816 : List CellEndpoint := screenA213700Rows02560_02688++screenA213700Rows02688_02816
theorem screenA213700Block02560_02816 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02560 screenA213700Boundary02816 screenA213700Rows02560_02816 :=
  screenA213700Block02560_02688.append screenA213700Block02688_02816

def screenA213700Rows02816_02880 : List CellEndpoint := screenA213700Rows02816_02848++screenA213700Rows02848_02880
theorem screenA213700Block02816_02880 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02816 screenA213700Boundary02880 screenA213700Rows02816_02880 :=
  screenA213700Block02816_02848.append screenA213700Block02848_02880

def screenA213700Rows02880_02944 : List CellEndpoint := screenA213700Rows02880_02912++screenA213700Rows02912_02944
theorem screenA213700Block02880_02944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02880 screenA213700Boundary02944 screenA213700Rows02880_02944 :=
  screenA213700Block02880_02912.append screenA213700Block02912_02944

def screenA213700Rows02816_02944 : List CellEndpoint := screenA213700Rows02816_02880++screenA213700Rows02880_02944
theorem screenA213700Block02816_02944 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02816 screenA213700Boundary02944 screenA213700Rows02816_02944 :=
  screenA213700Block02816_02880.append screenA213700Block02880_02944

def screenA213700Rows02944_03008 : List CellEndpoint := screenA213700Rows02944_02976++screenA213700Rows02976_03008
theorem screenA213700Block02944_03008 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02944 screenA213700Boundary03008 screenA213700Rows02944_03008 :=
  screenA213700Block02944_02976.append screenA213700Block02976_03008

def screenA213700Rows03008_03072 : List CellEndpoint := screenA213700Rows03008_03040++screenA213700Rows03040_03072
theorem screenA213700Block03008_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary03008 screenA213700Boundary03072 screenA213700Rows03008_03072 :=
  screenA213700Block03008_03040.append screenA213700Block03040_03072

def screenA213700Rows02944_03072 : List CellEndpoint := screenA213700Rows02944_03008++screenA213700Rows03008_03072
theorem screenA213700Block02944_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02944 screenA213700Boundary03072 screenA213700Rows02944_03072 :=
  screenA213700Block02944_03008.append screenA213700Block03008_03072

def screenA213700Rows02816_03072 : List CellEndpoint := screenA213700Rows02816_02944++screenA213700Rows02944_03072
theorem screenA213700Block02816_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02816 screenA213700Boundary03072 screenA213700Rows02816_03072 :=
  screenA213700Block02816_02944.append screenA213700Block02944_03072

def screenA213700Rows02560_03072 : List CellEndpoint := screenA213700Rows02560_02816++screenA213700Rows02816_03072
theorem screenA213700Block02560_03072 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02560 screenA213700Boundary03072 screenA213700Rows02560_03072 :=
  screenA213700Block02560_02816.append screenA213700Block02816_03072

end V8.RealModel.ScreenGrid
