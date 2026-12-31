import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows03840_03872 : List CellEndpoint := [
  ⟨4025330,4276859⟩,
  ⟨4025208,4276743⟩,
  ⟨4025085,4276627⟩,
  ⟨4024963,4276511⟩,
  ⟨4024840,4276395⟩,
  ⟨4024718,4276279⟩,
  ⟨4024595,4276163⟩,
  ⟨4024473,4276048⟩,
  ⟨4024351,4275932⟩,
  ⟨4024228,4275816⟩,
  ⟨4024106,4275700⟩,
  ⟨4023984,4275585⟩,
  ⟨4023862,4275469⟩,
  ⟨4023740,4275353⟩,
  ⟨4023617,4275238⟩,
  ⟨4023495,4275122⟩,
  ⟨4023373,4275006⟩,
  ⟨4023251,4274891⟩,
  ⟨4023129,4274775⟩,
  ⟨4023007,4274660⟩,
  ⟨4022885,4274544⟩,
  ⟨4022763,4274429⟩,
  ⟨4022641,4274314⟩,
  ⟨4022519,4274198⟩,
  ⟨4022398,4274083⟩,
  ⟨4022276,4273968⟩,
  ⟨4022154,4273852⟩,
  ⟨4022032,4273737⟩,
  ⟨4021910,4273622⟩,
  ⟨4021789,4273506⟩,
  ⟨4021667,4273391⟩,
  ⟨4021545,4273276⟩
]

theorem screenA268900Block03840_03872 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03840 screenA268900Boundary03872 screenA268900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3840 screenA268900Rows03840_03872 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03872_03904 : List CellEndpoint := [
  ⟨4021424,4273161⟩,
  ⟨4021302,4273046⟩,
  ⟨4021181,4272931⟩,
  ⟨4021059,4272816⟩,
  ⟨4020938,4272701⟩,
  ⟨4020816,4272586⟩,
  ⟨4020695,4272471⟩,
  ⟨4020573,4272356⟩,
  ⟨4020452,4272241⟩,
  ⟨4020330,4272126⟩,
  ⟨4020209,4272011⟩,
  ⟨4020088,4271896⟩,
  ⟨4019966,4271781⟩,
  ⟨4019845,4271667⟩,
  ⟨4019724,4271552⟩,
  ⟨4019603,4271437⟩,
  ⟨4019481,4271322⟩,
  ⟨4019360,4271208⟩,
  ⟨4019239,4271093⟩,
  ⟨4019118,4270978⟩,
  ⟨4018997,4270864⟩,
  ⟨4018876,4270749⟩,
  ⟨4018755,4270635⟩,
  ⟨4018634,4270520⟩,
  ⟨4018513,4270406⟩,
  ⟨4018392,4270291⟩,
  ⟨4018271,4270177⟩,
  ⟨4018150,4270062⟩,
  ⟨4018029,4269948⟩,
  ⟨4017909,4269834⟩,
  ⟨4017788,4269719⟩,
  ⟨4017667,4269605⟩
]

theorem screenA268900Block03872_03904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03872 screenA268900Boundary03904 screenA268900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3872 screenA268900Rows03872_03904 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03904_03936 : List CellEndpoint := [
  ⟨4017546,4269491⟩,
  ⟨4017426,4269376⟩,
  ⟨4017305,4269262⟩,
  ⟨4017184,4269148⟩,
  ⟨4017064,4269034⟩,
  ⟨4016943,4268920⟩,
  ⟨4016822,4268806⟩,
  ⟨4016702,4268691⟩,
  ⟨4016581,4268577⟩,
  ⟨4016461,4268463⟩,
  ⟨4016340,4268349⟩,
  ⟨4016220,4268235⟩,
  ⟨4016099,4268121⟩,
  ⟨4015979,4268007⟩,
  ⟨4015859,4267893⟩,
  ⟨4015738,4267780⟩,
  ⟨4015618,4267666⟩,
  ⟨4015498,4267552⟩,
  ⟨4015378,4267438⟩,
  ⟨4015257,4267324⟩,
  ⟨4015137,4267211⟩,
  ⟨4015017,4267097⟩,
  ⟨4014897,4266983⟩,
  ⟨4014777,4266869⟩,
  ⟨4014657,4266756⟩,
  ⟨4014537,4266642⟩,
  ⟨4014417,4266529⟩,
  ⟨4014297,4266415⟩,
  ⟨4014177,4266301⟩,
  ⟨4014057,4266188⟩,
  ⟨4013937,4266074⟩,
  ⟨4013817,4265961⟩
]

theorem screenA268900Block03904_03936 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03904 screenA268900Boundary03936 screenA268900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3904 screenA268900Rows03904_03936 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03936_03968 : List CellEndpoint := [
  ⟨4013697,4265847⟩,
  ⟨4013577,4265734⟩,
  ⟨4013457,4265621⟩,
  ⟨4013338,4265507⟩,
  ⟨4013218,4265394⟩,
  ⟨4013098,4265281⟩,
  ⟨4012978,4265167⟩,
  ⟨4012859,4265054⟩,
  ⟨4012739,4264941⟩,
  ⟨4012619,4264828⟩,
  ⟨4012500,4264714⟩,
  ⟨4012380,4264601⟩,
  ⟨4012261,4264488⟩,
  ⟨4012141,4264375⟩,
  ⟨4012022,4264262⟩,
  ⟨4011902,4264149⟩,
  ⟨4011783,4264036⟩,
  ⟨4011663,4263923⟩,
  ⟨4011544,4263810⟩,
  ⟨4011425,4263697⟩,
  ⟨4011305,4263584⟩,
  ⟨4011186,4263471⟩,
  ⟨4011067,4263358⟩,
  ⟨4010948,4263245⟩,
  ⟨4010828,4263133⟩,
  ⟨4010709,4263020⟩,
  ⟨4010590,4262907⟩,
  ⟨4010471,4262794⟩,
  ⟨4010352,4262682⟩,
  ⟨4010233,4262569⟩,
  ⟨4010114,4262456⟩,
  ⟨4009995,4262344⟩
]

theorem screenA268900Block03936_03968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03936 screenA268900Boundary03968 screenA268900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3936 screenA268900Rows03936_03968 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03968_04000 : List CellEndpoint := [
  ⟨4009876,4262231⟩,
  ⟨4009757,4262118⟩,
  ⟨4009638,4262006⟩,
  ⟨4009519,4261893⟩,
  ⟨4009400,4261781⟩,
  ⟨4009281,4261668⟩,
  ⟨4009162,4261556⟩,
  ⟨4009043,4261443⟩,
  ⟨4008925,4261331⟩,
  ⟨4008806,4261219⟩,
  ⟨4008687,4261106⟩,
  ⟨4008568,4260994⟩,
  ⟨4008450,4260882⟩,
  ⟨4008331,4260769⟩,
  ⟨4008212,4260657⟩,
  ⟨4008094,4260545⟩,
  ⟨4007975,4260433⟩,
  ⟨4007857,4260320⟩,
  ⟨4007738,4260208⟩,
  ⟨4007620,4260096⟩,
  ⟨4007501,4259984⟩,
  ⟨4007383,4259872⟩,
  ⟨4007264,4259760⟩,
  ⟨4007146,4259648⟩,
  ⟨4007028,4259536⟩,
  ⟨4006909,4259424⟩,
  ⟨4006791,4259312⟩,
  ⟨4006673,4259200⟩,
  ⟨4006554,4259088⟩,
  ⟨4006436,4258976⟩,
  ⟨4006318,4258864⟩,
  ⟨4006200,4258753⟩
]

theorem screenA268900Block03968_04000 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03968 screenA268900Boundary04000 screenA268900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 3968 screenA268900Rows03968_04000 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04000_04032 : List CellEndpoint := [
  ⟨4006082,4258641⟩,
  ⟨4005963,4258529⟩,
  ⟨4005845,4258417⟩,
  ⟨4005727,4258305⟩,
  ⟨4005609,4258194⟩,
  ⟨4005491,4258082⟩,
  ⟨4005373,4257970⟩,
  ⟨4005255,4257859⟩,
  ⟨4005137,4257747⟩,
  ⟨4005019,4257636⟩,
  ⟨4004902,4257524⟩,
  ⟨4004784,4257413⟩,
  ⟨4004666,4257301⟩,
  ⟨4004548,4257190⟩,
  ⟨4004430,4257078⟩,
  ⟨4004312,4256967⟩,
  ⟨4004195,4256855⟩,
  ⟨4004077,4256744⟩,
  ⟨4003959,4256633⟩,
  ⟨4003842,4256521⟩,
  ⟨4003724,4256410⟩,
  ⟨4003607,4256299⟩,
  ⟨4003489,4256187⟩,
  ⟨4003371,4256076⟩,
  ⟨4003254,4255965⟩,
  ⟨4003136,4255854⟩,
  ⟨4003019,4255743⟩,
  ⟨4002901,4255632⟩,
  ⟨4002784,4255521⟩,
  ⟨4002667,4255409⟩,
  ⟨4002549,4255298⟩,
  ⟨4002432,4255187⟩
]

theorem screenA268900Block04000_04032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04000 screenA268900Boundary04032 screenA268900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4000 screenA268900Rows04000_04032 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04032_04064 : List CellEndpoint := [
  ⟨4002315,4255076⟩,
  ⟨4002197,4254965⟩,
  ⟨4002080,4254854⟩,
  ⟨4001963,4254744⟩,
  ⟨4001846,4254633⟩,
  ⟨4001728,4254522⟩,
  ⟨4001611,4254411⟩,
  ⟨4001494,4254300⟩,
  ⟨4001377,4254189⟩,
  ⟨4001260,4254079⟩,
  ⟨4001143,4253968⟩,
  ⟨4001026,4253857⟩,
  ⟨4000909,4253746⟩,
  ⟨4000792,4253636⟩,
  ⟨4000675,4253525⟩,
  ⟨4000558,4253414⟩,
  ⟨4000441,4253304⟩,
  ⟨4000324,4253193⟩,
  ⟨4000207,4253083⟩,
  ⟨4000091,4252972⟩,
  ⟨3999974,4252862⟩,
  ⟨3999857,4252751⟩,
  ⟨3999740,4252641⟩,
  ⟨3999624,4252530⟩,
  ⟨3999507,4252420⟩,
  ⟨3999390,4252309⟩,
  ⟨3999274,4252199⟩,
  ⟨3999157,4252089⟩,
  ⟨3999040,4251978⟩,
  ⟨3998924,4251868⟩,
  ⟨3998807,4251758⟩,
  ⟨3998691,4251648⟩
]

theorem screenA268900Block04032_04064 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04032 screenA268900Boundary04064 screenA268900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4032 screenA268900Rows04032_04064 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows04064_04096 : List CellEndpoint := [
  ⟨3998574,4251538⟩,
  ⟨3998458,4251427⟩,
  ⟨3998341,4251317⟩,
  ⟨3998225,4251207⟩,
  ⟨3998109,4251097⟩,
  ⟨3997992,4250987⟩,
  ⟨3997876,4250877⟩,
  ⟨3997760,4250767⟩,
  ⟨3997643,4250657⟩,
  ⟨3997527,4250547⟩,
  ⟨3997411,4250437⟩,
  ⟨3997295,4250327⟩,
  ⟨3997178,4250217⟩,
  ⟨3997062,4250107⟩,
  ⟨3996946,4249997⟩,
  ⟨3996830,4249887⟩,
  ⟨3996714,4249778⟩,
  ⟨3996598,4249668⟩,
  ⟨3996482,4249558⟩,
  ⟨3996366,4249448⟩,
  ⟨3996250,4249338⟩,
  ⟨3996134,4249229⟩,
  ⟨3996018,4249119⟩,
  ⟨3995902,4249009⟩,
  ⟨3995786,4248900⟩,
  ⟨3995670,4248790⟩,
  ⟨3995555,4248681⟩,
  ⟨3995439,4248571⟩,
  ⟨3995323,4248462⟩,
  ⟨3995207,4248352⟩,
  ⟨3995091,4248243⟩,
  ⟨3994976,4248133⟩
]

theorem screenA268900Block04064_04096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04064 screenA268900Boundary04096 screenA268900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 4064 screenA268900Rows04064_04096 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows03840_03904 : List CellEndpoint := screenA268900Rows03840_03872++screenA268900Rows03872_03904
theorem screenA268900Block03840_03904 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03840 screenA268900Boundary03904 screenA268900Rows03840_03904 :=
  screenA268900Block03840_03872.append screenA268900Block03872_03904

def screenA268900Rows03904_03968 : List CellEndpoint := screenA268900Rows03904_03936++screenA268900Rows03936_03968
theorem screenA268900Block03904_03968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03904 screenA268900Boundary03968 screenA268900Rows03904_03968 :=
  screenA268900Block03904_03936.append screenA268900Block03936_03968

def screenA268900Rows03840_03968 : List CellEndpoint := screenA268900Rows03840_03904++screenA268900Rows03904_03968
theorem screenA268900Block03840_03968 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03840 screenA268900Boundary03968 screenA268900Rows03840_03968 :=
  screenA268900Block03840_03904.append screenA268900Block03904_03968

def screenA268900Rows03968_04032 : List CellEndpoint := screenA268900Rows03968_04000++screenA268900Rows04000_04032
theorem screenA268900Block03968_04032 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03968 screenA268900Boundary04032 screenA268900Rows03968_04032 :=
  screenA268900Block03968_04000.append screenA268900Block04000_04032

def screenA268900Rows04032_04096 : List CellEndpoint := screenA268900Rows04032_04064++screenA268900Rows04064_04096
theorem screenA268900Block04032_04096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary04032 screenA268900Boundary04096 screenA268900Rows04032_04096 :=
  screenA268900Block04032_04064.append screenA268900Block04064_04096

def screenA268900Rows03968_04096 : List CellEndpoint := screenA268900Rows03968_04032++screenA268900Rows04032_04096
theorem screenA268900Block03968_04096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03968 screenA268900Boundary04096 screenA268900Rows03968_04096 :=
  screenA268900Block03968_04032.append screenA268900Block04032_04096

def screenA268900Rows03840_04096 : List CellEndpoint := screenA268900Rows03840_03968++screenA268900Rows03968_04096
theorem screenA268900Block03840_04096 : GridCertificateBlock screenA268900Parameters screenA268900Boundary03840 screenA268900Boundary04096 screenA268900Rows03840_04096 :=
  screenA268900Block03840_03968.append screenA268900Block03968_04096

end V8.RealModel.ScreenGrid
