import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows03072_03104 : List CellEndpoint := [
  ⟨4055696,4305637⟩,
  ⟨4055544,4305493⟩,
  ⟨4055392,4305349⟩,
  ⟨4055240,4305205⟩,
  ⟨4055088,4305061⟩,
  ⟨4054936,4304917⟩,
  ⟨4054784,4304773⟩,
  ⟨4054633,4304630⟩,
  ⟨4054481,4304486⟩,
  ⟨4054329,4304342⟩,
  ⟨4054177,4304198⟩,
  ⟨4054026,4304055⟩,
  ⟨4053874,4303911⟩,
  ⟨4053723,4303767⟩,
  ⟨4053571,4303624⟩,
  ⟨4053420,4303480⟩,
  ⟨4053268,4303337⟩,
  ⟨4053117,4303194⟩,
  ⟨4052965,4303050⟩,
  ⟨4052814,4302907⟩,
  ⟨4052663,4302764⟩,
  ⟨4052512,4302620⟩,
  ⟨4052361,4302477⟩,
  ⟨4052209,4302334⟩,
  ⟨4052058,4302191⟩,
  ⟨4051907,4302048⟩,
  ⟨4051756,4301905⟩,
  ⟨4051605,4301762⟩,
  ⟨4051454,4301619⟩,
  ⟨4051304,4301476⟩,
  ⟨4051153,4301333⟩,
  ⟨4051002,4301190⟩
]

theorem screenA198400Block03072_03104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary03104 screenA198400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3072 screenA198400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03104_03136 : List CellEndpoint := [
  ⟨4050851,4301047⟩,
  ⟨4050701,4300905⟩,
  ⟨4050550,4300762⟩,
  ⟨4050399,4300619⟩,
  ⟨4050249,4300477⟩,
  ⟨4050098,4300334⟩,
  ⟨4049948,4300192⟩,
  ⟨4049797,4300049⟩,
  ⟨4049647,4299907⟩,
  ⟨4049497,4299764⟩,
  ⟨4049346,4299622⟩,
  ⟨4049196,4299480⟩,
  ⟨4049046,4299337⟩,
  ⟨4048896,4299195⟩,
  ⟨4048746,4299053⟩,
  ⟨4048596,4298911⟩,
  ⟨4048446,4298769⟩,
  ⟨4048296,4298627⟩,
  ⟨4048146,4298485⟩,
  ⟨4047996,4298343⟩,
  ⟨4047846,4298201⟩,
  ⟨4047696,4298059⟩,
  ⟨4047546,4297917⟩,
  ⟨4047397,4297775⟩,
  ⟨4047247,4297633⟩,
  ⟨4047097,4297491⟩,
  ⟨4046948,4297350⟩,
  ⟨4046798,4297208⟩,
  ⟨4046649,4297066⟩,
  ⟨4046499,4296925⟩,
  ⟨4046350,4296783⟩,
  ⟨4046200,4296642⟩
]

theorem screenA198400Block03104_03136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03104 screenA198400Boundary03136 screenA198400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3104 screenA198400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03136_03168 : List CellEndpoint := [
  ⟨4046051,4296500⟩,
  ⟨4045902,4296359⟩,
  ⟨4045752,4296218⟩,
  ⟨4045603,4296076⟩,
  ⟨4045454,4295935⟩,
  ⟨4045305,4295794⟩,
  ⟨4045156,4295652⟩,
  ⟨4045007,4295511⟩,
  ⟨4044858,4295370⟩,
  ⟨4044709,4295229⟩,
  ⟨4044560,4295088⟩,
  ⟨4044411,4294947⟩,
  ⟨4044262,4294806⟩,
  ⟨4044113,4294665⟩,
  ⟨4043964,4294524⟩,
  ⟨4043816,4294383⟩,
  ⟨4043667,4294243⟩,
  ⟨4043518,4294102⟩,
  ⟨4043370,4293961⟩,
  ⟨4043221,4293820⟩,
  ⟨4043073,4293680⟩,
  ⟨4042924,4293539⟩,
  ⟨4042776,4293399⟩,
  ⟨4042628,4293258⟩,
  ⟨4042479,4293117⟩,
  ⟨4042331,4292977⟩,
  ⟨4042183,4292837⟩,
  ⟨4042034,4292696⟩,
  ⟨4041886,4292556⟩,
  ⟨4041738,4292416⟩,
  ⟨4041590,4292275⟩,
  ⟨4041442,4292135⟩
]

theorem screenA198400Block03136_03168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03136 screenA198400Boundary03168 screenA198400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3136 screenA198400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03168_03200 : List CellEndpoint := [
  ⟨4041294,4291995⟩,
  ⟨4041146,4291855⟩,
  ⟨4040998,4291715⟩,
  ⟨4040850,4291575⟩,
  ⟨4040702,4291435⟩,
  ⟨4040555,4291295⟩,
  ⟨4040407,4291155⟩,
  ⟨4040259,4291015⟩,
  ⟨4040112,4290875⟩,
  ⟨4039964,4290735⟩,
  ⟨4039816,4290596⟩,
  ⟨4039669,4290456⟩,
  ⟨4039521,4290316⟩,
  ⟨4039374,4290177⟩,
  ⟨4039226,4290037⟩,
  ⟨4039079,4289897⟩,
  ⟨4038932,4289758⟩,
  ⟨4038784,4289618⟩,
  ⟨4038637,4289479⟩,
  ⟨4038490,4289339⟩,
  ⟨4038343,4289200⟩,
  ⟨4038196,4289061⟩,
  ⟨4038049,4288921⟩,
  ⟨4037902,4288782⟩,
  ⟨4037755,4288643⟩,
  ⟨4037608,4288504⟩,
  ⟨4037461,4288365⟩,
  ⟨4037314,4288226⟩,
  ⟨4037167,4288087⟩,
  ⟨4037020,4287948⟩,
  ⟨4036873,4287809⟩,
  ⟨4036727,4287670⟩
]

theorem screenA198400Block03168_03200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03168 screenA198400Boundary03200 screenA198400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3168 screenA198400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03200_03232 : List CellEndpoint := [
  ⟨4036580,4287531⟩,
  ⟨4036433,4287392⟩,
  ⟨4036287,4287253⟩,
  ⟨4036140,4287114⟩,
  ⟨4035994,4286976⟩,
  ⟨4035847,4286837⟩,
  ⟨4035701,4286698⟩,
  ⟨4035555,4286560⟩,
  ⟨4035408,4286421⟩,
  ⟨4035262,4286282⟩,
  ⟨4035116,4286144⟩,
  ⟨4034969,4286005⟩,
  ⟨4034823,4285867⟩,
  ⟨4034677,4285729⟩,
  ⟨4034531,4285590⟩,
  ⟨4034385,4285452⟩,
  ⟨4034239,4285314⟩,
  ⟨4034093,4285176⟩,
  ⟨4033947,4285037⟩,
  ⟨4033801,4284899⟩,
  ⟨4033655,4284761⟩,
  ⟨4033509,4284623⟩,
  ⟨4033364,4284485⟩,
  ⟨4033218,4284347⟩,
  ⟨4033072,4284209⟩,
  ⟨4032927,4284071⟩,
  ⟨4032781,4283933⟩,
  ⟨4032635,4283795⟩,
  ⟨4032490,4283658⟩,
  ⟨4032344,4283520⟩,
  ⟨4032199,4283382⟩,
  ⟨4032053,4283244⟩
]

theorem screenA198400Block03200_03232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03200 screenA198400Boundary03232 screenA198400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3200 screenA198400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03232_03264 : List CellEndpoint := [
  ⟨4031908,4283107⟩,
  ⟨4031763,4282969⟩,
  ⟨4031617,4282832⟩,
  ⟨4031472,4282694⟩,
  ⟨4031327,4282557⟩,
  ⟨4031182,4282419⟩,
  ⟨4031037,4282282⟩,
  ⟨4030892,4282144⟩,
  ⟨4030747,4282007⟩,
  ⟨4030601,4281870⟩,
  ⟨4030457,4281732⟩,
  ⟨4030312,4281595⟩,
  ⟨4030167,4281458⟩,
  ⟨4030022,4281321⟩,
  ⟨4029877,4281184⟩,
  ⟨4029732,4281047⟩,
  ⟨4029588,4280910⟩,
  ⟨4029443,4280773⟩,
  ⟨4029298,4280636⟩,
  ⟨4029154,4280499⟩,
  ⟨4029009,4280362⟩,
  ⟨4028864,4280225⟩,
  ⟨4028720,4280088⟩,
  ⟨4028576,4279951⟩,
  ⟨4028431,4279815⟩,
  ⟨4028287,4279678⟩,
  ⟨4028142,4279541⟩,
  ⟨4027998,4279405⟩,
  ⟨4027854,4279268⟩,
  ⟨4027710,4279132⟩,
  ⟨4027565,4278995⟩,
  ⟨4027421,4278859⟩
]

theorem screenA198400Block03232_03264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03232 screenA198400Boundary03264 screenA198400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3232 screenA198400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03264_03296 : List CellEndpoint := [
  ⟨4027277,4278722⟩,
  ⟨4027133,4278586⟩,
  ⟨4026989,4278449⟩,
  ⟨4026845,4278313⟩,
  ⟨4026701,4278177⟩,
  ⟨4026557,4278041⟩,
  ⟨4026413,4277904⟩,
  ⟨4026270,4277768⟩,
  ⟨4026126,4277632⟩,
  ⟨4025982,4277496⟩,
  ⟨4025838,4277360⟩,
  ⟨4025695,4277224⟩,
  ⟨4025551,4277088⟩,
  ⟨4025408,4276952⟩,
  ⟨4025264,4276816⟩,
  ⟨4025120,4276680⟩,
  ⟨4024977,4276544⟩,
  ⟨4024834,4276409⟩,
  ⟨4024690,4276273⟩,
  ⟨4024547,4276137⟩,
  ⟨4024404,4276002⟩,
  ⟨4024260,4275866⟩,
  ⟨4024117,4275730⟩,
  ⟨4023974,4275595⟩,
  ⟨4023831,4275459⟩,
  ⟨4023688,4275324⟩,
  ⟨4023544,4275188⟩,
  ⟨4023401,4275053⟩,
  ⟨4023258,4274917⟩,
  ⟨4023115,4274782⟩,
  ⟨4022973,4274647⟩,
  ⟨4022830,4274512⟩
]

theorem screenA198400Block03264_03296 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03264 screenA198400Boundary03296 screenA198400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3264 screenA198400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03296_03328 : List CellEndpoint := [
  ⟨4022687,4274376⟩,
  ⟨4022544,4274241⟩,
  ⟨4022401,4274106⟩,
  ⟨4022258,4273971⟩,
  ⟨4022116,4273836⟩,
  ⟨4021973,4273701⟩,
  ⟨4021831,4273566⟩,
  ⟨4021688,4273431⟩,
  ⟨4021545,4273296⟩,
  ⟨4021403,4273161⟩,
  ⟨4021260,4273026⟩,
  ⟨4021118,4272891⟩,
  ⟨4020976,4272756⟩,
  ⟨4020833,4272622⟩,
  ⟨4020691,4272487⟩,
  ⟨4020549,4272352⟩,
  ⟨4020406,4272218⟩,
  ⟨4020264,4272083⟩,
  ⟨4020122,4271949⟩,
  ⟨4019980,4271814⟩,
  ⟨4019838,4271680⟩,
  ⟨4019696,4271545⟩,
  ⟨4019554,4271411⟩,
  ⟨4019412,4271276⟩,
  ⟨4019270,4271142⟩,
  ⟨4019128,4271008⟩,
  ⟨4018986,4270873⟩,
  ⟨4018845,4270739⟩,
  ⟨4018703,4270605⟩,
  ⟨4018561,4270471⟩,
  ⟨4018419,4270337⟩,
  ⟨4018278,4270203⟩
]

theorem screenA198400Block03296_03328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03296 screenA198400Boundary03328 screenA198400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3296 screenA198400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03328_03360 : List CellEndpoint := [
  ⟨4018136,4270069⟩,
  ⟨4017994,4269934⟩,
  ⟨4017853,4269801⟩,
  ⟨4017711,4269667⟩,
  ⟨4017570,4269533⟩,
  ⟨4017429,4269399⟩,
  ⟨4017287,4269265⟩,
  ⟨4017146,4269131⟩,
  ⟨4017004,4268997⟩,
  ⟨4016863,4268864⟩,
  ⟨4016722,4268730⟩,
  ⟨4016581,4268596⟩,
  ⟨4016440,4268463⟩,
  ⟨4016298,4268329⟩,
  ⟨4016157,4268196⟩,
  ⟨4016016,4268062⟩,
  ⟨4015875,4267929⟩,
  ⟨4015734,4267795⟩,
  ⟨4015593,4267662⟩,
  ⟨4015452,4267528⟩,
  ⟨4015312,4267395⟩,
  ⟨4015171,4267262⟩,
  ⟨4015030,4267129⟩,
  ⟨4014889,4266995⟩,
  ⟨4014749,4266862⟩,
  ⟨4014608,4266729⟩,
  ⟨4014467,4266596⟩,
  ⟨4014327,4266463⟩,
  ⟨4014186,4266330⟩,
  ⟨4014046,4266197⟩,
  ⟨4013905,4266064⟩,
  ⟨4013765,4265931⟩
]

theorem screenA198400Block03328_03360 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03328 screenA198400Boundary03360 screenA198400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3328 screenA198400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03360_03392 : List CellEndpoint := [
  ⟨4013624,4265798⟩,
  ⟨4013484,4265665⟩,
  ⟨4013343,4265532⟩,
  ⟨4013203,4265400⟩,
  ⟨4013063,4265267⟩,
  ⟨4012923,4265134⟩,
  ⟨4012783,4265001⟩,
  ⟨4012642,4264869⟩,
  ⟨4012502,4264736⟩,
  ⟨4012362,4264604⟩,
  ⟨4012222,4264471⟩,
  ⟨4012082,4264339⟩,
  ⟨4011942,4264206⟩,
  ⟨4011802,4264074⟩,
  ⟨4011662,4263941⟩,
  ⟨4011522,4263809⟩,
  ⟨4011383,4263677⟩,
  ⟨4011243,4263544⟩,
  ⟨4011103,4263412⟩,
  ⟨4010963,4263280⟩,
  ⟨4010824,4263148⟩,
  ⟨4010684,4263015⟩,
  ⟨4010545,4262883⟩,
  ⟨4010405,4262751⟩,
  ⟨4010265,4262619⟩,
  ⟨4010126,4262487⟩,
  ⟨4009987,4262355⟩,
  ⟨4009847,4262223⟩,
  ⟨4009708,4262091⟩,
  ⟨4009568,4261960⟩,
  ⟨4009429,4261828⟩,
  ⟨4009290,4261696⟩
]

theorem screenA198400Block03360_03392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03360 screenA198400Boundary03392 screenA198400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3360 screenA198400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03392_03424 : List CellEndpoint := [
  ⟨4009151,4261564⟩,
  ⟨4009011,4261432⟩,
  ⟨4008872,4261301⟩,
  ⟨4008733,4261169⟩,
  ⟨4008594,4261037⟩,
  ⟨4008455,4260906⟩,
  ⟨4008316,4260774⟩,
  ⟨4008177,4260643⟩,
  ⟨4008038,4260511⟩,
  ⟨4007899,4260380⟩,
  ⟨4007760,4260248⟩,
  ⟨4007622,4260117⟩,
  ⟨4007483,4259986⟩,
  ⟨4007344,4259854⟩,
  ⟨4007205,4259723⟩,
  ⟨4007067,4259592⟩,
  ⟨4006928,4259461⟩,
  ⟨4006789,4259330⟩,
  ⟨4006651,4259198⟩,
  ⟨4006512,4259067⟩,
  ⟨4006374,4258936⟩,
  ⟨4006235,4258805⟩,
  ⟨4006097,4258674⟩,
  ⟨4005958,4258543⟩,
  ⟨4005820,4258412⟩,
  ⟨4005682,4258281⟩,
  ⟨4005543,4258151⟩,
  ⟨4005405,4258020⟩,
  ⟨4005267,4257889⟩,
  ⟨4005129,4257758⟩,
  ⟨4004991,4257628⟩,
  ⟨4004853,4257497⟩
]

theorem screenA198400Block03392_03424 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03392 screenA198400Boundary03424 screenA198400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3392 screenA198400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03424_03456 : List CellEndpoint := [
  ⟨4004715,4257366⟩,
  ⟨4004577,4257236⟩,
  ⟨4004439,4257105⟩,
  ⟨4004301,4256974⟩,
  ⟨4004163,4256844⟩,
  ⟨4004025,4256713⟩,
  ⟨4003887,4256583⟩,
  ⟨4003749,4256453⟩,
  ⟨4003611,4256322⟩,
  ⟨4003474,4256192⟩,
  ⟨4003336,4256062⟩,
  ⟨4003198,4255931⟩,
  ⟨4003061,4255801⟩,
  ⟨4002923,4255671⟩,
  ⟨4002785,4255541⟩,
  ⟨4002648,4255411⟩,
  ⟨4002510,4255281⟩,
  ⟨4002373,4255150⟩,
  ⟨4002236,4255020⟩,
  ⟨4002098,4254890⟩,
  ⟨4001961,4254760⟩,
  ⟨4001823,4254631⟩,
  ⟨4001686,4254501⟩,
  ⟨4001549,4254371⟩,
  ⟨4001412,4254241⟩,
  ⟨4001275,4254111⟩,
  ⟨4001137,4253981⟩,
  ⟨4001000,4253852⟩,
  ⟨4000863,4253722⟩,
  ⟨4000726,4253592⟩,
  ⟨4000589,4253463⟩,
  ⟨4000452,4253333⟩
]

theorem screenA198400Block03424_03456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03424 screenA198400Boundary03456 screenA198400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3424 screenA198400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03456_03488 : List CellEndpoint := [
  ⟨4000315,4253204⟩,
  ⟨4000178,4253074⟩,
  ⟨4000042,4252945⟩,
  ⟨3999905,4252815⟩,
  ⟨3999768,4252686⟩,
  ⟨3999631,4252556⟩,
  ⟨3999495,4252427⟩,
  ⟨3999358,4252298⟩,
  ⟨3999221,4252168⟩,
  ⟨3999085,4252039⟩,
  ⟨3998948,4251910⟩,
  ⟨3998812,4251781⟩,
  ⟨3998675,4251652⟩,
  ⟨3998539,4251523⟩,
  ⟨3998402,4251393⟩,
  ⟨3998266,4251264⟩,
  ⟨3998129,4251135⟩,
  ⟨3997993,4251006⟩,
  ⟨3997857,4250877⟩,
  ⟨3997721,4250749⟩,
  ⟨3997584,4250620⟩,
  ⟨3997448,4250491⟩,
  ⟨3997312,4250362⟩,
  ⟨3997176,4250233⟩,
  ⟨3997040,4250105⟩,
  ⟨3996904,4249976⟩,
  ⟨3996768,4249847⟩,
  ⟨3996632,4249718⟩,
  ⟨3996496,4249590⟩,
  ⟨3996360,4249461⟩,
  ⟨3996224,4249333⟩,
  ⟨3996088,4249204⟩
]

theorem screenA198400Block03456_03488 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03456 screenA198400Boundary03488 screenA198400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3456 screenA198400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03488_03520 : List CellEndpoint := [
  ⟨3995952,4249076⟩,
  ⟨3995817,4248947⟩,
  ⟨3995681,4248819⟩,
  ⟨3995545,4248691⟩,
  ⟨3995410,4248562⟩,
  ⟨3995274,4248434⟩,
  ⟨3995138,4248306⟩,
  ⟨3995003,4248177⟩,
  ⟨3994867,4248049⟩,
  ⟨3994732,4247921⟩,
  ⟨3994596,4247793⟩,
  ⟨3994461,4247665⟩,
  ⟨3994325,4247537⟩,
  ⟨3994190,4247409⟩,
  ⟨3994055,4247281⟩,
  ⟨3993920,4247153⟩,
  ⟨3993784,4247025⟩,
  ⟨3993649,4246897⟩,
  ⟨3993514,4246769⟩,
  ⟨3993379,4246641⟩,
  ⟨3993244,4246513⟩,
  ⟨3993109,4246385⟩,
  ⟨3992974,4246258⟩,
  ⟨3992839,4246130⟩,
  ⟨3992704,4246002⟩,
  ⟨3992569,4245875⟩,
  ⟨3992434,4245747⟩,
  ⟨3992299,4245619⟩,
  ⟨3992164,4245492⟩,
  ⟨3992029,4245364⟩,
  ⟨3991894,4245237⟩,
  ⟨3991760,4245109⟩
]

theorem screenA198400Block03488_03520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03488 screenA198400Boundary03520 screenA198400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3488 screenA198400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03520_03552 : List CellEndpoint := [
  ⟨3991625,4244982⟩,
  ⟨3991490,4244855⟩,
  ⟨3991356,4244727⟩,
  ⟨3991221,4244600⟩,
  ⟨3991087,4244473⟩,
  ⟨3990952,4244345⟩,
  ⟨3990818,4244218⟩,
  ⟨3990683,4244091⟩,
  ⟨3990549,4243964⟩,
  ⟨3990414,4243837⟩,
  ⟨3990280,4243710⟩,
  ⟨3990146,4243582⟩,
  ⟨3990011,4243455⟩,
  ⟨3989877,4243328⟩,
  ⟨3989743,4243201⟩,
  ⟨3989609,4243075⟩,
  ⟨3989474,4242948⟩,
  ⟨3989340,4242821⟩,
  ⟨3989206,4242694⟩,
  ⟨3989072,4242567⟩,
  ⟨3988938,4242440⟩,
  ⟨3988804,4242314⟩,
  ⟨3988670,4242187⟩,
  ⟨3988536,4242060⟩,
  ⟨3988402,4241934⟩,
  ⟨3988269,4241807⟩,
  ⟨3988135,4241680⟩,
  ⟨3988001,4241554⟩,
  ⟨3987867,4241427⟩,
  ⟨3987734,4241301⟩,
  ⟨3987600,4241174⟩,
  ⟨3987466,4241048⟩
]

theorem screenA198400Block03520_03552 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03520 screenA198400Boundary03552 screenA198400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3520 screenA198400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03552_03584 : List CellEndpoint := [
  ⟨3987333,4240922⟩,
  ⟨3987199,4240795⟩,
  ⟨3987065,4240669⟩,
  ⟨3986932,4240543⟩,
  ⟨3986798,4240416⟩,
  ⟨3986665,4240290⟩,
  ⟨3986532,4240164⟩,
  ⟨3986398,4240038⟩,
  ⟨3986265,4239912⟩,
  ⟨3986132,4239786⟩,
  ⟨3985998,4239660⟩,
  ⟨3985865,4239534⟩,
  ⟨3985732,4239408⟩,
  ⟨3985599,4239282⟩,
  ⟨3985465,4239156⟩,
  ⟨3985332,4239030⟩,
  ⟨3985199,4238904⟩,
  ⟨3985066,4238778⟩,
  ⟨3984933,4238652⟩,
  ⟨3984800,4238526⟩,
  ⟨3984667,4238401⟩,
  ⟨3984534,4238275⟩,
  ⟨3984402,4238149⟩,
  ⟨3984269,4238024⟩,
  ⟨3984136,4237898⟩,
  ⟨3984003,4237772⟩,
  ⟨3983870,4237647⟩,
  ⟨3983738,4237521⟩,
  ⟨3983605,4237396⟩,
  ⟨3983472,4237270⟩,
  ⟨3983340,4237145⟩,
  ⟨3983207,4237020⟩
]

theorem screenA198400Block03552_03584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03552 screenA198400Boundary03584 screenA198400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 3552 screenA198400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows03072_03136 : List CellEndpoint := screenA198400Rows03072_03104++screenA198400Rows03104_03136
theorem screenA198400Block03072_03136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary03136 screenA198400Rows03072_03136 :=
  screenA198400Block03072_03104.append screenA198400Block03104_03136

def screenA198400Rows03136_03200 : List CellEndpoint := screenA198400Rows03136_03168++screenA198400Rows03168_03200
theorem screenA198400Block03136_03200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03136 screenA198400Boundary03200 screenA198400Rows03136_03200 :=
  screenA198400Block03136_03168.append screenA198400Block03168_03200

def screenA198400Rows03072_03200 : List CellEndpoint := screenA198400Rows03072_03136++screenA198400Rows03136_03200
theorem screenA198400Block03072_03200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary03200 screenA198400Rows03072_03200 :=
  screenA198400Block03072_03136.append screenA198400Block03136_03200

def screenA198400Rows03200_03264 : List CellEndpoint := screenA198400Rows03200_03232++screenA198400Rows03232_03264
theorem screenA198400Block03200_03264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03200 screenA198400Boundary03264 screenA198400Rows03200_03264 :=
  screenA198400Block03200_03232.append screenA198400Block03232_03264

def screenA198400Rows03264_03328 : List CellEndpoint := screenA198400Rows03264_03296++screenA198400Rows03296_03328
theorem screenA198400Block03264_03328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03264 screenA198400Boundary03328 screenA198400Rows03264_03328 :=
  screenA198400Block03264_03296.append screenA198400Block03296_03328

def screenA198400Rows03200_03328 : List CellEndpoint := screenA198400Rows03200_03264++screenA198400Rows03264_03328
theorem screenA198400Block03200_03328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03200 screenA198400Boundary03328 screenA198400Rows03200_03328 :=
  screenA198400Block03200_03264.append screenA198400Block03264_03328

def screenA198400Rows03072_03328 : List CellEndpoint := screenA198400Rows03072_03200++screenA198400Rows03200_03328
theorem screenA198400Block03072_03328 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary03328 screenA198400Rows03072_03328 :=
  screenA198400Block03072_03200.append screenA198400Block03200_03328

def screenA198400Rows03328_03392 : List CellEndpoint := screenA198400Rows03328_03360++screenA198400Rows03360_03392
theorem screenA198400Block03328_03392 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03328 screenA198400Boundary03392 screenA198400Rows03328_03392 :=
  screenA198400Block03328_03360.append screenA198400Block03360_03392

def screenA198400Rows03392_03456 : List CellEndpoint := screenA198400Rows03392_03424++screenA198400Rows03424_03456
theorem screenA198400Block03392_03456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03392 screenA198400Boundary03456 screenA198400Rows03392_03456 :=
  screenA198400Block03392_03424.append screenA198400Block03424_03456

def screenA198400Rows03328_03456 : List CellEndpoint := screenA198400Rows03328_03392++screenA198400Rows03392_03456
theorem screenA198400Block03328_03456 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03328 screenA198400Boundary03456 screenA198400Rows03328_03456 :=
  screenA198400Block03328_03392.append screenA198400Block03392_03456

def screenA198400Rows03456_03520 : List CellEndpoint := screenA198400Rows03456_03488++screenA198400Rows03488_03520
theorem screenA198400Block03456_03520 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03456 screenA198400Boundary03520 screenA198400Rows03456_03520 :=
  screenA198400Block03456_03488.append screenA198400Block03488_03520

def screenA198400Rows03520_03584 : List CellEndpoint := screenA198400Rows03520_03552++screenA198400Rows03552_03584
theorem screenA198400Block03520_03584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03520 screenA198400Boundary03584 screenA198400Rows03520_03584 :=
  screenA198400Block03520_03552.append screenA198400Block03552_03584

def screenA198400Rows03456_03584 : List CellEndpoint := screenA198400Rows03456_03520++screenA198400Rows03520_03584
theorem screenA198400Block03456_03584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03456 screenA198400Boundary03584 screenA198400Rows03456_03584 :=
  screenA198400Block03456_03520.append screenA198400Block03520_03584

def screenA198400Rows03328_03584 : List CellEndpoint := screenA198400Rows03328_03456++screenA198400Rows03456_03584
theorem screenA198400Block03328_03584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03328 screenA198400Boundary03584 screenA198400Rows03328_03584 :=
  screenA198400Block03328_03456.append screenA198400Block03456_03584

def screenA198400Rows03072_03584 : List CellEndpoint := screenA198400Rows03072_03328++screenA198400Rows03328_03584
theorem screenA198400Block03072_03584 : GridCertificateBlock screenA198400Parameters screenA198400Boundary03072 screenA198400Boundary03584 screenA198400Rows03072_03584 :=
  screenA198400Block03072_03328.append screenA198400Block03328_03584

end V8.RealModel.ScreenGrid
