import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows04096_04128 : List CellEndpoint := [
  ⟨4040624,4291330⟩,
  ⟨4040510,4291222⟩,
  ⟨4040395,4291113⟩,
  ⟨4040281,4291005⟩,
  ⟨4040166,4290897⟩,
  ⟨4040052,4290788⟩,
  ⟨4039938,4290680⟩,
  ⟨4039823,4290572⟩,
  ⟨4039709,4290464⟩,
  ⟨4039595,4290355⟩,
  ⟨4039481,4290247⟩,
  ⟨4039366,4290139⟩,
  ⟨4039252,4290031⟩,
  ⟨4039138,4289923⟩,
  ⟨4039024,4289815⟩,
  ⟨4038910,4289707⟩,
  ⟨4038796,4289599⟩,
  ⟨4038682,4289491⟩,
  ⟨4038568,4289383⟩,
  ⟨4038454,4289275⟩,
  ⟨4038340,4289167⟩,
  ⟨4038226,4289059⟩,
  ⟨4038112,4288951⟩,
  ⟨4037998,4288843⟩,
  ⟨4037884,4288735⟩,
  ⟨4037770,4288627⟩,
  ⟨4037656,4288520⟩,
  ⟨4037542,4288412⟩,
  ⟨4037429,4288304⟩,
  ⟨4037315,4288196⟩,
  ⟨4037201,4288089⟩,
  ⟨4037087,4287981⟩
]

theorem screenA322300Block04096_04128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary04128 screenA322300Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4096 screenA322300Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04128_04160 : List CellEndpoint := [
  ⟨4036974,4287873⟩,
  ⟨4036860,4287766⟩,
  ⟨4036746,4287658⟩,
  ⟨4036633,4287550⟩,
  ⟨4036519,4287443⟩,
  ⟨4036405,4287335⟩,
  ⟨4036292,4287228⟩,
  ⟨4036178,4287120⟩,
  ⟨4036065,4287013⟩,
  ⟨4035951,4286905⟩,
  ⟨4035838,4286798⟩,
  ⟨4035725,4286691⟩,
  ⟨4035611,4286583⟩,
  ⟨4035498,4286476⟩,
  ⟨4035384,4286368⟩,
  ⟨4035271,4286261⟩,
  ⟨4035158,4286154⟩,
  ⟨4035044,4286047⟩,
  ⟨4034931,4285939⟩,
  ⟨4034818,4285832⟩,
  ⟨4034705,4285725⟩,
  ⟨4034592,4285618⟩,
  ⟨4034478,4285511⟩,
  ⟨4034365,4285404⟩,
  ⟨4034252,4285296⟩,
  ⟨4034139,4285189⟩,
  ⟨4034026,4285082⟩,
  ⟨4033913,4284975⟩,
  ⟨4033800,4284868⟩,
  ⟨4033687,4284761⟩,
  ⟨4033574,4284654⟩,
  ⟨4033461,4284547⟩
]

theorem screenA322300Block04128_04160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04128 screenA322300Boundary04160 screenA322300Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4128 screenA322300Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04160_04192 : List CellEndpoint := [
  ⟨4033348,4284440⟩,
  ⟨4033235,4284334⟩,
  ⟨4033122,4284227⟩,
  ⟨4033010,4284120⟩,
  ⟨4032897,4284013⟩,
  ⟨4032784,4283906⟩,
  ⟨4032671,4283800⟩,
  ⟨4032558,4283693⟩,
  ⟨4032446,4283586⟩,
  ⟨4032333,4283479⟩,
  ⟨4032220,4283373⟩,
  ⟨4032108,4283266⟩,
  ⟨4031995,4283159⟩,
  ⟨4031883,4283053⟩,
  ⟨4031770,4282946⟩,
  ⟨4031657,4282840⟩,
  ⟨4031545,4282733⟩,
  ⟨4031432,4282627⟩,
  ⟨4031320,4282520⟩,
  ⟨4031207,4282414⟩,
  ⟨4031095,4282307⟩,
  ⟨4030983,4282201⟩,
  ⟨4030870,4282094⟩,
  ⟨4030758,4281988⟩,
  ⟨4030646,4281882⟩,
  ⟨4030533,4281775⟩,
  ⟨4030421,4281669⟩,
  ⟨4030309,4281563⟩,
  ⟨4030196,4281456⟩,
  ⟨4030084,4281350⟩,
  ⟨4029972,4281244⟩,
  ⟨4029860,4281138⟩
]

theorem screenA322300Block04160_04192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04160 screenA322300Boundary04192 screenA322300Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4160 screenA322300Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04192_04224 : List CellEndpoint := [
  ⟨4029748,4281032⟩,
  ⟨4029636,4280925⟩,
  ⟨4029523,4280819⟩,
  ⟨4029411,4280713⟩,
  ⟨4029299,4280607⟩,
  ⟨4029187,4280501⟩,
  ⟨4029075,4280395⟩,
  ⟨4028963,4280289⟩,
  ⟨4028851,4280183⟩,
  ⟨4028739,4280077⟩,
  ⟨4028628,4279971⟩,
  ⟨4028516,4279865⟩,
  ⟨4028404,4279759⟩,
  ⟨4028292,4279653⟩,
  ⟨4028180,4279548⟩,
  ⟨4028068,4279442⟩,
  ⟨4027957,4279336⟩,
  ⟨4027845,4279230⟩,
  ⟨4027733,4279124⟩,
  ⟨4027622,4279019⟩,
  ⟨4027510,4278913⟩,
  ⟨4027398,4278807⟩,
  ⟨4027287,4278702⟩,
  ⟨4027175,4278596⟩,
  ⟨4027063,4278490⟩,
  ⟨4026952,4278385⟩,
  ⟨4026840,4278279⟩,
  ⟨4026729,4278174⟩,
  ⟨4026617,4278068⟩,
  ⟨4026506,4277963⟩,
  ⟨4026394,4277857⟩,
  ⟨4026283,4277752⟩
]

theorem screenA322300Block04192_04224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04192 screenA322300Boundary04224 screenA322300Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4192 screenA322300Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04224_04256 : List CellEndpoint := [
  ⟨4026172,4277646⟩,
  ⟨4026060,4277541⟩,
  ⟨4025949,4277435⟩,
  ⟨4025838,4277330⟩,
  ⟨4025726,4277225⟩,
  ⟨4025615,4277119⟩,
  ⟨4025504,4277014⟩,
  ⟨4025393,4276909⟩,
  ⟨4025281,4276803⟩,
  ⟨4025170,4276698⟩,
  ⟨4025059,4276593⟩,
  ⟨4024948,4276488⟩,
  ⟨4024837,4276383⟩,
  ⟨4024726,4276278⟩,
  ⟨4024615,4276172⟩,
  ⟨4024504,4276067⟩,
  ⟨4024393,4275962⟩,
  ⟨4024282,4275857⟩,
  ⟨4024171,4275752⟩,
  ⟨4024060,4275647⟩,
  ⟨4023949,4275542⟩,
  ⟨4023838,4275437⟩,
  ⟨4023727,4275332⟩,
  ⟨4023616,4275227⟩,
  ⟨4023505,4275122⟩,
  ⟨4023395,4275017⟩,
  ⟨4023284,4274913⟩,
  ⟨4023173,4274808⟩,
  ⟨4023062,4274703⟩,
  ⟨4022952,4274598⟩,
  ⟨4022841,4274493⟩,
  ⟨4022730,4274389⟩
]

theorem screenA322300Block04224_04256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04224 screenA322300Boundary04256 screenA322300Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4224 screenA322300Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04256_04288 : List CellEndpoint := [
  ⟨4022620,4274284⟩,
  ⟨4022509,4274179⟩,
  ⟨4022399,4274075⟩,
  ⟨4022288,4273970⟩,
  ⟨4022177,4273865⟩,
  ⟨4022067,4273761⟩,
  ⟨4021956,4273656⟩,
  ⟨4021846,4273551⟩,
  ⟨4021736,4273447⟩,
  ⟨4021625,4273342⟩,
  ⟨4021515,4273238⟩,
  ⟨4021404,4273133⟩,
  ⟨4021294,4273029⟩,
  ⟨4021184,4272925⟩,
  ⟨4021073,4272820⟩,
  ⟨4020963,4272716⟩,
  ⟨4020853,4272611⟩,
  ⟨4020743,4272507⟩,
  ⟨4020632,4272403⟩,
  ⟨4020522,4272298⟩,
  ⟨4020412,4272194⟩,
  ⟨4020302,4272090⟩,
  ⟨4020192,4271986⟩,
  ⟨4020082,4271881⟩,
  ⟨4019971,4271777⟩,
  ⟨4019861,4271673⟩,
  ⟨4019751,4271569⟩,
  ⟨4019641,4271465⟩,
  ⟨4019531,4271361⟩,
  ⟨4019421,4271257⟩,
  ⟨4019311,4271152⟩,
  ⟨4019202,4271048⟩
]

theorem screenA322300Block04256_04288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04256 screenA322300Boundary04288 screenA322300Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4256 screenA322300Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04288_04320 : List CellEndpoint := [
  ⟨4019092,4270944⟩,
  ⟨4018982,4270840⟩,
  ⟨4018872,4270736⟩,
  ⟨4018762,4270633⟩,
  ⟨4018652,4270529⟩,
  ⟨4018543,4270425⟩,
  ⟨4018433,4270321⟩,
  ⟨4018323,4270217⟩,
  ⟨4018213,4270113⟩,
  ⟨4018104,4270009⟩,
  ⟨4017994,4269905⟩,
  ⟨4017884,4269802⟩,
  ⟨4017775,4269698⟩,
  ⟨4017665,4269594⟩,
  ⟨4017555,4269491⟩,
  ⟨4017446,4269387⟩,
  ⟨4017336,4269283⟩,
  ⟨4017227,4269180⟩,
  ⟨4017117,4269076⟩,
  ⟨4017008,4268972⟩,
  ⟨4016899,4268869⟩,
  ⟨4016789,4268765⟩,
  ⟨4016680,4268662⟩,
  ⟨4016570,4268558⟩,
  ⟨4016461,4268455⟩,
  ⟨4016352,4268351⟩,
  ⟨4016242,4268248⟩,
  ⟨4016133,4268144⟩,
  ⟨4016024,4268041⟩,
  ⟨4015915,4267937⟩,
  ⟨4015805,4267834⟩,
  ⟨4015696,4267731⟩
]

theorem screenA322300Block04288_04320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04288 screenA322300Boundary04320 screenA322300Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4288 screenA322300Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04320_04352 : List CellEndpoint := [
  ⟨4015587,4267627⟩,
  ⟨4015478,4267524⟩,
  ⟨4015369,4267421⟩,
  ⟨4015260,4267318⟩,
  ⟨4015151,4267214⟩,
  ⟨4015041,4267111⟩,
  ⟨4014932,4267008⟩,
  ⟨4014823,4266905⟩,
  ⟨4014714,4266802⟩,
  ⟨4014605,4266699⟩,
  ⟨4014497,4266595⟩,
  ⟨4014388,4266492⟩,
  ⟨4014279,4266389⟩,
  ⟨4014170,4266286⟩,
  ⟨4014061,4266183⟩,
  ⟨4013952,4266080⟩,
  ⟨4013843,4265977⟩,
  ⟨4013735,4265874⟩,
  ⟨4013626,4265771⟩,
  ⟨4013517,4265668⟩,
  ⟨4013408,4265566⟩,
  ⟨4013300,4265463⟩,
  ⟨4013191,4265360⟩,
  ⟨4013082,4265257⟩,
  ⟨4012974,4265154⟩,
  ⟨4012865,4265051⟩,
  ⟨4012756,4264949⟩,
  ⟨4012648,4264846⟩,
  ⟨4012539,4264743⟩,
  ⟨4012431,4264641⟩,
  ⟨4012322,4264538⟩,
  ⟨4012214,4264435⟩
]

theorem screenA322300Block04320_04352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04320 screenA322300Boundary04352 screenA322300Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4320 screenA322300Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04352_04384 : List CellEndpoint := [
  ⟨4012105,4264333⟩,
  ⟨4011997,4264230⟩,
  ⟨4011889,4264127⟩,
  ⟨4011780,4264025⟩,
  ⟨4011672,4263922⟩,
  ⟨4011563,4263820⟩,
  ⟨4011455,4263717⟩,
  ⟨4011347,4263615⟩,
  ⟨4011239,4263512⟩,
  ⟨4011130,4263410⟩,
  ⟨4011022,4263307⟩,
  ⟨4010914,4263205⟩,
  ⟨4010806,4263103⟩,
  ⟨4010698,4263000⟩,
  ⟨4010589,4262898⟩,
  ⟨4010481,4262796⟩,
  ⟨4010373,4262693⟩,
  ⟨4010265,4262591⟩,
  ⟨4010157,4262489⟩,
  ⟨4010049,4262387⟩,
  ⟨4009941,4262284⟩,
  ⟨4009833,4262182⟩,
  ⟨4009725,4262080⟩,
  ⟨4009617,4261978⟩,
  ⟨4009509,4261876⟩,
  ⟨4009401,4261774⟩,
  ⟨4009293,4261672⟩,
  ⟨4009186,4261570⟩,
  ⟨4009078,4261468⟩,
  ⟨4008970,4261365⟩,
  ⟨4008862,4261263⟩,
  ⟨4008754,4261162⟩
]

theorem screenA322300Block04352_04384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04352 screenA322300Boundary04384 screenA322300Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4352 screenA322300Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04384_04416 : List CellEndpoint := [
  ⟨4008647,4261060⟩,
  ⟨4008539,4260958⟩,
  ⟨4008431,4260856⟩,
  ⟨4008324,4260754⟩,
  ⟨4008216,4260652⟩,
  ⟨4008108,4260550⟩,
  ⟨4008001,4260448⟩,
  ⟨4007893,4260346⟩,
  ⟨4007785,4260245⟩,
  ⟨4007678,4260143⟩,
  ⟨4007570,4260041⟩,
  ⟨4007463,4259939⟩,
  ⟨4007355,4259838⟩,
  ⟨4007248,4259736⟩,
  ⟨4007141,4259634⟩,
  ⟨4007033,4259533⟩,
  ⟨4006926,4259431⟩,
  ⟨4006818,4259330⟩,
  ⟨4006711,4259228⟩,
  ⟨4006604,4259126⟩,
  ⟨4006496,4259025⟩,
  ⟨4006389,4258923⟩,
  ⟨4006282,4258822⟩,
  ⟨4006175,4258720⟩,
  ⟨4006067,4258619⟩,
  ⟨4005960,4258518⟩,
  ⟨4005853,4258416⟩,
  ⟨4005746,4258315⟩,
  ⟨4005639,4258213⟩,
  ⟨4005532,4258112⟩,
  ⟨4005424,4258011⟩,
  ⟨4005317,4257909⟩
]

theorem screenA322300Block04384_04416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04384 screenA322300Boundary04416 screenA322300Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4384 screenA322300Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04416_04448 : List CellEndpoint := [
  ⟨4005210,4257808⟩,
  ⟨4005103,4257707⟩,
  ⟨4004996,4257606⟩,
  ⟨4004889,4257504⟩,
  ⟨4004782,4257403⟩,
  ⟨4004675,4257302⟩,
  ⟨4004568,4257201⟩,
  ⟨4004462,4257100⟩,
  ⟨4004355,4256999⟩,
  ⟨4004248,4256897⟩,
  ⟨4004141,4256796⟩,
  ⟨4004034,4256695⟩,
  ⟨4003927,4256594⟩,
  ⟨4003821,4256493⟩,
  ⟨4003714,4256392⟩,
  ⟨4003607,4256291⟩,
  ⟨4003501,4256190⟩,
  ⟨4003394,4256089⟩,
  ⟨4003287,4255988⟩,
  ⟨4003181,4255888⟩,
  ⟨4003074,4255787⟩,
  ⟨4002967,4255686⟩,
  ⟨4002861,4255585⟩,
  ⟨4002754,4255484⟩,
  ⟨4002648,4255383⟩,
  ⟨4002541,4255283⟩,
  ⟨4002435,4255182⟩,
  ⟨4002328,4255081⟩,
  ⟨4002222,4254980⟩,
  ⟨4002115,4254880⟩,
  ⟨4002009,4254779⟩,
  ⟨4001903,4254678⟩
]

theorem screenA322300Block04416_04448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04416 screenA322300Boundary04448 screenA322300Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4416 screenA322300Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04448_04480 : List CellEndpoint := [
  ⟨4001796,4254578⟩,
  ⟨4001690,4254477⟩,
  ⟨4001584,4254377⟩,
  ⟨4001477,4254276⟩,
  ⟨4001371,4254176⟩,
  ⟨4001265,4254075⟩,
  ⟨4001158,4253975⟩,
  ⟨4001052,4253874⟩,
  ⟨4000946,4253774⟩,
  ⟨4000840,4253673⟩,
  ⟨4000734,4253573⟩,
  ⟨4000628,4253472⟩,
  ⟨4000522,4253372⟩,
  ⟨4000415,4253272⟩,
  ⟨4000309,4253171⟩,
  ⟨4000203,4253071⟩,
  ⟨4000097,4252971⟩,
  ⟨3999991,4252870⟩,
  ⟨3999885,4252770⟩,
  ⟨3999779,4252670⟩,
  ⟨3999673,4252570⟩,
  ⟨3999568,4252469⟩,
  ⟨3999462,4252369⟩,
  ⟨3999356,4252269⟩,
  ⟨3999250,4252169⟩,
  ⟨3999144,4252069⟩,
  ⟨3999038,4251969⟩,
  ⟨3998932,4251869⟩,
  ⟨3998827,4251769⟩,
  ⟨3998721,4251669⟩,
  ⟨3998615,4251569⟩,
  ⟨3998510,4251469⟩
]

theorem screenA322300Block04448_04480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04448 screenA322300Boundary04480 screenA322300Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4448 screenA322300Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04480_04512 : List CellEndpoint := [
  ⟨3998404,4251369⟩,
  ⟨3998298,4251269⟩,
  ⟨3998193,4251169⟩,
  ⟨3998087,4251069⟩,
  ⟨3997981,4250969⟩,
  ⟨3997876,4250869⟩,
  ⟨3997770,4250769⟩,
  ⟨3997665,4250669⟩,
  ⟨3997559,4250569⟩,
  ⟨3997454,4250470⟩,
  ⟨3997348,4250370⟩,
  ⟨3997243,4250270⟩,
  ⟨3997137,4250170⟩,
  ⟨3997032,4250071⟩,
  ⟨3996927,4249971⟩,
  ⟨3996821,4249871⟩,
  ⟨3996716,4249772⟩,
  ⟨3996610,4249672⟩,
  ⟨3996505,4249572⟩,
  ⟨3996400,4249473⟩,
  ⟨3996295,4249373⟩,
  ⟨3996189,4249274⟩,
  ⟨3996084,4249174⟩,
  ⟨3995979,4249075⟩,
  ⟨3995874,4248975⟩,
  ⟨3995769,4248876⟩,
  ⟨3995663,4248776⟩,
  ⟨3995558,4248677⟩,
  ⟨3995453,4248577⟩,
  ⟨3995348,4248478⟩,
  ⟨3995243,4248379⟩,
  ⟨3995138,4248279⟩
]

theorem screenA322300Block04480_04512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04480 screenA322300Boundary04512 screenA322300Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4480 screenA322300Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04512_04544 : List CellEndpoint := [
  ⟨3995033,4248180⟩,
  ⟨3994928,4248081⟩,
  ⟨3994823,4247981⟩,
  ⟨3994718,4247882⟩,
  ⟨3994613,4247783⟩,
  ⟨3994508,4247684⟩,
  ⟨3994403,4247584⟩,
  ⟨3994299,4247485⟩,
  ⟨3994194,4247386⟩,
  ⟨3994089,4247287⟩,
  ⟨3993984,4247188⟩,
  ⟨3993879,4247089⟩,
  ⟨3993775,4246989⟩,
  ⟨3993670,4246890⟩,
  ⟨3993565,4246791⟩,
  ⟨3993460,4246692⟩,
  ⟨3993356,4246593⟩,
  ⟨3993251,4246494⟩,
  ⟨3993146,4246395⟩,
  ⟨3993042,4246296⟩,
  ⟨3992937,4246197⟩,
  ⟨3992833,4246098⟩,
  ⟨3992728,4246000⟩,
  ⟨3992624,4245901⟩,
  ⟨3992519,4245802⟩,
  ⟨3992415,4245703⟩,
  ⟨3992310,4245604⟩,
  ⟨3992206,4245505⟩,
  ⟨3992101,4245407⟩,
  ⟨3991997,4245308⟩,
  ⟨3991892,4245209⟩,
  ⟨3991788,4245110⟩
]

theorem screenA322300Block04512_04544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04512 screenA322300Boundary04544 screenA322300Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4512 screenA322300Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04544_04576 : List CellEndpoint := [
  ⟨3991684,4245012⟩,
  ⟨3991579,4244913⟩,
  ⟨3991475,4244814⟩,
  ⟨3991371,4244716⟩,
  ⟨3991266,4244617⟩,
  ⟨3991162,4244518⟩,
  ⟨3991058,4244420⟩,
  ⟨3990954,4244321⟩,
  ⟨3990850,4244223⟩,
  ⟨3990745,4244124⟩,
  ⟨3990641,4244026⟩,
  ⟨3990537,4243927⟩,
  ⟨3990433,4243829⟩,
  ⟨3990329,4243730⟩,
  ⟨3990225,4243632⟩,
  ⟨3990121,4243533⟩,
  ⟨3990017,4243435⟩,
  ⟨3989913,4243337⟩,
  ⟨3989809,4243238⟩,
  ⟨3989705,4243140⟩,
  ⟨3989601,4243042⟩,
  ⟨3989497,4242943⟩,
  ⟨3989393,4242845⟩,
  ⟨3989289,4242747⟩,
  ⟨3989185,4242649⟩,
  ⟨3989081,4242550⟩,
  ⟨3988978,4242452⟩,
  ⟨3988874,4242354⟩,
  ⟨3988770,4242256⟩,
  ⟨3988666,4242158⟩,
  ⟨3988563,4242060⟩,
  ⟨3988459,4241962⟩
]

theorem screenA322300Block04544_04576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04544 screenA322300Boundary04576 screenA322300Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4544 screenA322300Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04576_04608 : List CellEndpoint := [
  ⟨3988355,4241863⟩,
  ⟨3988251,4241765⟩,
  ⟨3988148,4241667⟩,
  ⟨3988044,4241569⟩,
  ⟨3987940,4241471⟩,
  ⟨3987837,4241373⟩,
  ⟨3987733,4241275⟩,
  ⟨3987630,4241177⟩,
  ⟨3987526,4241080⟩,
  ⟨3987423,4240982⟩,
  ⟨3987319,4240884⟩,
  ⟨3987216,4240786⟩,
  ⟨3987112,4240688⟩,
  ⟨3987009,4240590⟩,
  ⟨3986905,4240492⟩,
  ⟨3986802,4240395⟩,
  ⟨3986699,4240297⟩,
  ⟨3986595,4240199⟩,
  ⟨3986492,4240101⟩,
  ⟨3986389,4240004⟩,
  ⟨3986285,4239906⟩,
  ⟨3986182,4239808⟩,
  ⟨3986079,4239711⟩,
  ⟨3985976,4239613⟩,
  ⟨3985872,4239515⟩,
  ⟨3985769,4239418⟩,
  ⟨3985666,4239320⟩,
  ⟨3985563,4239223⟩,
  ⟨3985460,4239125⟩,
  ⟨3985356,4239028⟩,
  ⟨3985253,4238930⟩,
  ⟨3985150,4238833⟩
]

theorem screenA322300Block04576_04608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04576 screenA322300Boundary04608 screenA322300Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 4576 screenA322300Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows04096_04160 : List CellEndpoint := screenA322300Rows04096_04128++screenA322300Rows04128_04160
theorem screenA322300Block04096_04160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary04160 screenA322300Rows04096_04160 :=
  screenA322300Block04096_04128.append screenA322300Block04128_04160

def screenA322300Rows04160_04224 : List CellEndpoint := screenA322300Rows04160_04192++screenA322300Rows04192_04224
theorem screenA322300Block04160_04224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04160 screenA322300Boundary04224 screenA322300Rows04160_04224 :=
  screenA322300Block04160_04192.append screenA322300Block04192_04224

def screenA322300Rows04096_04224 : List CellEndpoint := screenA322300Rows04096_04160++screenA322300Rows04160_04224
theorem screenA322300Block04096_04224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary04224 screenA322300Rows04096_04224 :=
  screenA322300Block04096_04160.append screenA322300Block04160_04224

def screenA322300Rows04224_04288 : List CellEndpoint := screenA322300Rows04224_04256++screenA322300Rows04256_04288
theorem screenA322300Block04224_04288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04224 screenA322300Boundary04288 screenA322300Rows04224_04288 :=
  screenA322300Block04224_04256.append screenA322300Block04256_04288

def screenA322300Rows04288_04352 : List CellEndpoint := screenA322300Rows04288_04320++screenA322300Rows04320_04352
theorem screenA322300Block04288_04352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04288 screenA322300Boundary04352 screenA322300Rows04288_04352 :=
  screenA322300Block04288_04320.append screenA322300Block04320_04352

def screenA322300Rows04224_04352 : List CellEndpoint := screenA322300Rows04224_04288++screenA322300Rows04288_04352
theorem screenA322300Block04224_04352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04224 screenA322300Boundary04352 screenA322300Rows04224_04352 :=
  screenA322300Block04224_04288.append screenA322300Block04288_04352

def screenA322300Rows04096_04352 : List CellEndpoint := screenA322300Rows04096_04224++screenA322300Rows04224_04352
theorem screenA322300Block04096_04352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary04352 screenA322300Rows04096_04352 :=
  screenA322300Block04096_04224.append screenA322300Block04224_04352

def screenA322300Rows04352_04416 : List CellEndpoint := screenA322300Rows04352_04384++screenA322300Rows04384_04416
theorem screenA322300Block04352_04416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04352 screenA322300Boundary04416 screenA322300Rows04352_04416 :=
  screenA322300Block04352_04384.append screenA322300Block04384_04416

def screenA322300Rows04416_04480 : List CellEndpoint := screenA322300Rows04416_04448++screenA322300Rows04448_04480
theorem screenA322300Block04416_04480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04416 screenA322300Boundary04480 screenA322300Rows04416_04480 :=
  screenA322300Block04416_04448.append screenA322300Block04448_04480

def screenA322300Rows04352_04480 : List CellEndpoint := screenA322300Rows04352_04416++screenA322300Rows04416_04480
theorem screenA322300Block04352_04480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04352 screenA322300Boundary04480 screenA322300Rows04352_04480 :=
  screenA322300Block04352_04416.append screenA322300Block04416_04480

def screenA322300Rows04480_04544 : List CellEndpoint := screenA322300Rows04480_04512++screenA322300Rows04512_04544
theorem screenA322300Block04480_04544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04480 screenA322300Boundary04544 screenA322300Rows04480_04544 :=
  screenA322300Block04480_04512.append screenA322300Block04512_04544

def screenA322300Rows04544_04608 : List CellEndpoint := screenA322300Rows04544_04576++screenA322300Rows04576_04608
theorem screenA322300Block04544_04608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04544 screenA322300Boundary04608 screenA322300Rows04544_04608 :=
  screenA322300Block04544_04576.append screenA322300Block04576_04608

def screenA322300Rows04480_04608 : List CellEndpoint := screenA322300Rows04480_04544++screenA322300Rows04544_04608
theorem screenA322300Block04480_04608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04480 screenA322300Boundary04608 screenA322300Rows04480_04608 :=
  screenA322300Block04480_04544.append screenA322300Block04544_04608

def screenA322300Rows04352_04608 : List CellEndpoint := screenA322300Rows04352_04480++screenA322300Rows04480_04608
theorem screenA322300Block04352_04608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04352 screenA322300Boundary04608 screenA322300Rows04352_04608 :=
  screenA322300Block04352_04480.append screenA322300Block04480_04608

def screenA322300Rows04096_04608 : List CellEndpoint := screenA322300Rows04096_04352++screenA322300Rows04352_04608
theorem screenA322300Block04096_04608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary04096 screenA322300Boundary04608 screenA322300Rows04096_04608 :=
  screenA322300Block04096_04352.append screenA322300Block04352_04608

end V8.RealModel.ScreenGrid
