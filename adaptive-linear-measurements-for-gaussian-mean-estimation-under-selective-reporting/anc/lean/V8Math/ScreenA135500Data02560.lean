import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows02560_02592 : List CellEndpoint := [
  ⟨4046115,4296593⟩,
  ⟨4045932,4296420⟩,
  ⟨4045749,4296246⟩,
  ⟨4045567,4296073⟩,
  ⟨4045384,4295900⟩,
  ⟨4045201,4295727⟩,
  ⟨4045019,4295554⟩,
  ⟨4044836,4295381⟩,
  ⟨4044654,4295209⟩,
  ⟨4044471,4295036⟩,
  ⟨4044289,4294863⟩,
  ⟨4044107,4294691⟩,
  ⟨4043925,4294518⟩,
  ⟨4043743,4294346⟩,
  ⟨4043561,4294173⟩,
  ⟨4043379,4294001⟩,
  ⟨4043197,4293828⟩,
  ⟨4043015,4293656⟩,
  ⟨4042833,4293484⟩,
  ⟨4042651,4293312⟩,
  ⟨4042470,4293140⟩,
  ⟨4042288,4292968⟩,
  ⟨4042106,4292796⟩,
  ⟨4041925,4292624⟩,
  ⟨4041744,4292452⟩,
  ⟨4041562,4292280⟩,
  ⟨4041381,4292109⟩,
  ⟨4041200,4291937⟩,
  ⟨4041018,4291765⟩,
  ⟨4040837,4291594⟩,
  ⟨4040656,4291422⟩,
  ⟨4040475,4291251⟩
]

theorem screenA135500Block02560_02592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02560 screenA135500Boundary02592 screenA135500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2560 screenA135500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02592_02624 : List CellEndpoint := [
  ⟨4040294,4291080⟩,
  ⟨4040114,4290908⟩,
  ⟨4039933,4290737⟩,
  ⟨4039752,4290566⟩,
  ⟨4039571,4290395⟩,
  ⟨4039391,4290224⟩,
  ⟨4039210,4290053⟩,
  ⟨4039030,4289882⟩,
  ⟨4038849,4289711⟩,
  ⟨4038669,4289540⟩,
  ⟨4038489,4289369⟩,
  ⟨4038308,4289199⟩,
  ⟨4038128,4289028⟩,
  ⟨4037948,4288857⟩,
  ⟨4037768,4288687⟩,
  ⟨4037588,4288516⟩,
  ⟨4037408,4288346⟩,
  ⟨4037228,4288176⟩,
  ⟨4037049,4288005⟩,
  ⟨4036869,4287835⟩,
  ⟨4036689,4287665⟩,
  ⟨4036509,4287495⟩,
  ⟨4036330,4287325⟩,
  ⟨4036150,4287155⟩,
  ⟨4035971,4286985⟩,
  ⟨4035792,4286815⟩,
  ⟨4035612,4286645⟩,
  ⟨4035433,4286475⟩,
  ⟨4035254,4286306⟩,
  ⟨4035075,4286136⟩,
  ⟨4034896,4285967⟩,
  ⟨4034717,4285797⟩
]

theorem screenA135500Block02592_02624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02592 screenA135500Boundary02624 screenA135500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2592 screenA135500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02624_02656 : List CellEndpoint := [
  ⟨4034538,4285628⟩,
  ⟨4034359,4285458⟩,
  ⟨4034180,4285289⟩,
  ⟨4034001,4285120⟩,
  ⟨4033823,4284950⟩,
  ⟨4033644,4284781⟩,
  ⟨4033465,4284612⟩,
  ⟨4033287,4284443⟩,
  ⟨4033108,4284274⟩,
  ⟨4032930,4284105⟩,
  ⟨4032752,4283936⟩,
  ⟨4032573,4283767⟩,
  ⟨4032395,4283599⟩,
  ⟨4032217,4283430⟩,
  ⟨4032039,4283261⟩,
  ⟨4031861,4283093⟩,
  ⟨4031683,4282924⟩,
  ⟨4031505,4282756⟩,
  ⟨4031327,4282587⟩,
  ⟨4031149,4282419⟩,
  ⟨4030972,4282251⟩,
  ⟨4030794,4282082⟩,
  ⟨4030616,4281914⟩,
  ⟨4030439,4281746⟩,
  ⟨4030261,4281578⟩,
  ⟨4030084,4281410⟩,
  ⟨4029906,4281242⟩,
  ⟨4029729,4281074⟩,
  ⟨4029552,4280906⟩,
  ⟨4029375,4280739⟩,
  ⟨4029198,4280571⟩,
  ⟨4029021,4280403⟩
]

theorem screenA135500Block02624_02656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02624 screenA135500Boundary02656 screenA135500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2624 screenA135500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02656_02688 : List CellEndpoint := [
  ⟨4028844,4280236⟩,
  ⟨4028667,4280068⟩,
  ⟨4028490,4279901⟩,
  ⟨4028313,4279733⟩,
  ⟨4028136,4279566⟩,
  ⟨4027959,4279398⟩,
  ⟨4027783,4279231⟩,
  ⟨4027606,4279064⟩,
  ⟨4027430,4278897⟩,
  ⟨4027253,4278730⟩,
  ⟨4027077,4278563⟩,
  ⟨4026900,4278396⟩,
  ⟨4026724,4278229⟩,
  ⟨4026548,4278062⟩,
  ⟨4026372,4277895⟩,
  ⟨4026195,4277728⟩,
  ⟨4026019,4277562⟩,
  ⟨4025843,4277395⟩,
  ⟨4025667,4277228⟩,
  ⟨4025492,4277062⟩,
  ⟨4025316,4276895⟩,
  ⟨4025140,4276729⟩,
  ⟨4024964,4276563⟩,
  ⟨4024789,4276396⟩,
  ⟨4024613,4276230⟩,
  ⟨4024437,4276064⟩,
  ⟨4024262,4275898⟩,
  ⟨4024087,4275732⟩,
  ⟨4023911,4275566⟩,
  ⟨4023736,4275400⟩,
  ⟨4023561,4275234⟩,
  ⟨4023385,4275068⟩
]

theorem screenA135500Block02656_02688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02656 screenA135500Boundary02688 screenA135500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2656 screenA135500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02688_02720 : List CellEndpoint := [
  ⟨4023210,4274902⟩,
  ⟨4023035,4274736⟩,
  ⟨4022860,4274571⟩,
  ⟨4022685,4274405⟩,
  ⟨4022510,4274239⟩,
  ⟨4022336,4274074⟩,
  ⟨4022161,4273908⟩,
  ⟨4021986,4273743⟩,
  ⟨4021811,4273578⟩,
  ⟨4021637,4273412⟩,
  ⟨4021462,4273247⟩,
  ⟨4021288,4273082⟩,
  ⟨4021113,4272917⟩,
  ⟨4020939,4272752⟩,
  ⟨4020765,4272587⟩,
  ⟨4020590,4272422⟩,
  ⟨4020416,4272257⟩,
  ⟨4020242,4272092⟩,
  ⟨4020068,4271927⟩,
  ⟨4019894,4271762⟩,
  ⟨4019720,4271598⟩,
  ⟨4019546,4271433⟩,
  ⟨4019372,4271268⟩,
  ⟨4019198,4271104⟩,
  ⟨4019025,4270939⟩,
  ⟨4018851,4270775⟩,
  ⟨4018677,4270611⟩,
  ⟨4018504,4270446⟩,
  ⟨4018330,4270282⟩,
  ⟨4018157,4270118⟩,
  ⟨4017983,4269954⟩,
  ⟨4017810,4269790⟩
]

theorem screenA135500Block02688_02720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02688 screenA135500Boundary02720 screenA135500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2688 screenA135500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02720_02752 : List CellEndpoint := [
  ⟨4017637,4269626⟩,
  ⟨4017463,4269462⟩,
  ⟨4017290,4269298⟩,
  ⟨4017117,4269134⟩,
  ⟨4016944,4268970⟩,
  ⟨4016771,4268806⟩,
  ⟨4016598,4268643⟩,
  ⟨4016425,4268479⟩,
  ⟨4016252,4268315⟩,
  ⟨4016080,4268152⟩,
  ⟨4015907,4267988⟩,
  ⟨4015734,4267825⟩,
  ⟨4015562,4267661⟩,
  ⟨4015389,4267498⟩,
  ⟨4015217,4267335⟩,
  ⟨4015044,4267172⟩,
  ⟨4014872,4267008⟩,
  ⟨4014700,4266845⟩,
  ⟨4014527,4266682⟩,
  ⟨4014355,4266519⟩,
  ⟨4014183,4266356⟩,
  ⟨4014011,4266193⟩,
  ⟨4013839,4266031⟩,
  ⟨4013667,4265868⟩,
  ⟨4013495,4265705⟩,
  ⟨4013323,4265542⟩,
  ⟨4013151,4265380⟩,
  ⟨4012979,4265217⟩,
  ⟨4012808,4265055⟩,
  ⟨4012636,4264892⟩,
  ⟨4012464,4264730⟩,
  ⟨4012293,4264567⟩
]

theorem screenA135500Block02720_02752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02720 screenA135500Boundary02752 screenA135500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2720 screenA135500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02752_02784 : List CellEndpoint := [
  ⟨4012121,4264405⟩,
  ⟨4011950,4264243⟩,
  ⟨4011779,4264081⟩,
  ⟨4011607,4263918⟩,
  ⟨4011436,4263756⟩,
  ⟨4011265,4263594⟩,
  ⟨4011094,4263432⟩,
  ⟨4010923,4263270⟩,
  ⟨4010752,4263108⟩,
  ⟨4010581,4262947⟩,
  ⟨4010410,4262785⟩,
  ⟨4010239,4262623⟩,
  ⟨4010068,4262461⟩,
  ⟨4009897,4262300⟩,
  ⟨4009726,4262138⟩,
  ⟨4009556,4261977⟩,
  ⟨4009385,4261815⟩,
  ⟨4009215,4261654⟩,
  ⟨4009044,4261493⟩,
  ⟨4008874,4261331⟩,
  ⟨4008703,4261170⟩,
  ⟨4008533,4261009⟩,
  ⟨4008363,4260848⟩,
  ⟨4008193,4260687⟩,
  ⟨4008022,4260526⟩,
  ⟨4007852,4260365⟩,
  ⟨4007682,4260204⟩,
  ⟨4007512,4260043⟩,
  ⟨4007342,4259882⟩,
  ⟨4007172,4259721⟩,
  ⟨4007003,4259560⟩,
  ⟨4006833,4259400⟩
]

theorem screenA135500Block02752_02784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02752 screenA135500Boundary02784 screenA135500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2752 screenA135500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02784_02816 : List CellEndpoint := [
  ⟨4006663,4259239⟩,
  ⟨4006493,4259079⟩,
  ⟨4006324,4258918⟩,
  ⟨4006154,4258758⟩,
  ⟨4005985,4258597⟩,
  ⟨4005815,4258437⟩,
  ⟨4005646,4258276⟩,
  ⟨4005477,4258116⟩,
  ⟨4005307,4257956⟩,
  ⟨4005138,4257796⟩,
  ⟨4004969,4257636⟩,
  ⟨4004800,4257476⟩,
  ⟨4004631,4257316⟩,
  ⟨4004462,4257156⟩,
  ⟨4004293,4256996⟩,
  ⟨4004124,4256836⟩,
  ⟨4003955,4256676⟩,
  ⟨4003786,4256516⟩,
  ⟨4003617,4256357⟩,
  ⟨4003449,4256197⟩,
  ⟨4003280,4256038⟩,
  ⟨4003111,4255878⟩,
  ⟨4002943,4255719⟩,
  ⟨4002774,4255559⟩,
  ⟨4002606,4255400⟩,
  ⟨4002438,4255240⟩,
  ⟨4002269,4255081⟩,
  ⟨4002101,4254922⟩,
  ⟨4001933,4254763⟩,
  ⟨4001765,4254604⟩,
  ⟨4001597,4254445⟩,
  ⟨4001429,4254286⟩
]

theorem screenA135500Block02784_02816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02784 screenA135500Boundary02816 screenA135500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2784 screenA135500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02816_02848 : List CellEndpoint := [
  ⟨4001261,4254127⟩,
  ⟨4001093,4253968⟩,
  ⟨4000925,4253809⟩,
  ⟨4000757,4253650⟩,
  ⟨4000589,4253491⟩,
  ⟨4000421,4253332⟩,
  ⟨4000254,4253174⟩,
  ⟨4000086,4253015⟩,
  ⟨3999918,4252857⟩,
  ⟨3999751,4252698⟩,
  ⟨3999584,4252540⟩,
  ⟨3999416,4252381⟩,
  ⟨3999249,4252223⟩,
  ⟨3999081,4252065⟩,
  ⟨3998914,4251906⟩,
  ⟨3998747,4251748⟩,
  ⟨3998580,4251590⟩,
  ⟨3998413,4251432⟩,
  ⟨3998246,4251274⟩,
  ⟨3998079,4251116⟩,
  ⟨3997912,4250958⟩,
  ⟨3997745,4250800⟩,
  ⟨3997578,4250642⟩,
  ⟨3997411,4250484⟩,
  ⟨3997245,4250327⟩,
  ⟨3997078,4250169⟩,
  ⟨3996911,4250011⟩,
  ⟨3996745,4249854⟩,
  ⟨3996578,4249696⟩,
  ⟨3996412,4249539⟩,
  ⟨3996245,4249381⟩,
  ⟨3996079,4249224⟩
]

theorem screenA135500Block02816_02848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02816 screenA135500Boundary02848 screenA135500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2816 screenA135500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02848_02880 : List CellEndpoint := [
  ⟨3995913,4249066⟩,
  ⟨3995746,4248909⟩,
  ⟨3995580,4248752⟩,
  ⟨3995414,4248595⟩,
  ⟨3995248,4248437⟩,
  ⟨3995082,4248280⟩,
  ⟨3994916,4248123⟩,
  ⟨3994750,4247966⟩,
  ⟨3994584,4247809⟩,
  ⟨3994418,4247652⟩,
  ⟨3994252,4247496⟩,
  ⟨3994087,4247339⟩,
  ⟨3993921,4247182⟩,
  ⟨3993755,4247025⟩,
  ⟨3993590,4246869⟩,
  ⟨3993424,4246712⟩,
  ⟨3993259,4246555⟩,
  ⟨3993093,4246399⟩,
  ⟨3992928,4246242⟩,
  ⟨3992763,4246086⟩,
  ⟨3992597,4245930⟩,
  ⟨3992432,4245773⟩,
  ⟨3992267,4245617⟩,
  ⟨3992102,4245461⟩,
  ⟨3991937,4245305⟩,
  ⟨3991772,4245149⟩,
  ⟨3991607,4244993⟩,
  ⟨3991442,4244837⟩,
  ⟨3991277,4244681⟩,
  ⟨3991112,4244525⟩,
  ⟨3990947,4244369⟩,
  ⟨3990783,4244213⟩
]

theorem screenA135500Block02848_02880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02848 screenA135500Boundary02880 screenA135500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2848 screenA135500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02880_02912 : List CellEndpoint := [
  ⟨3990618,4244057⟩,
  ⟨3990453,4243901⟩,
  ⟨3990289,4243746⟩,
  ⟨3990124,4243590⟩,
  ⟨3989960,4243435⟩,
  ⟨3989795,4243279⟩,
  ⟨3989631,4243124⟩,
  ⟨3989467,4242968⟩,
  ⟨3989302,4242813⟩,
  ⟨3989138,4242657⟩,
  ⟨3988974,4242502⟩,
  ⟨3988810,4242347⟩,
  ⟨3988646,4242192⟩,
  ⟨3988482,4242037⟩,
  ⟨3988318,4241882⟩,
  ⟨3988154,4241726⟩,
  ⟨3987990,4241571⟩,
  ⟨3987826,4241417⟩,
  ⟨3987663,4241262⟩,
  ⟨3987499,4241107⟩,
  ⟨3987335,4240952⟩,
  ⟨3987172,4240797⟩,
  ⟨3987008,4240643⟩,
  ⟨3986845,4240488⟩,
  ⟨3986681,4240333⟩,
  ⟨3986518,4240179⟩,
  ⟨3986355,4240024⟩,
  ⟨3986191,4239870⟩,
  ⟨3986028,4239715⟩,
  ⟨3985865,4239561⟩,
  ⟨3985702,4239407⟩,
  ⟨3985539,4239252⟩
]

theorem screenA135500Block02880_02912 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02880 screenA135500Boundary02912 screenA135500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2880 screenA135500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02912_02944 : List CellEndpoint := [
  ⟨3985376,4239098⟩,
  ⟨3985213,4238944⟩,
  ⟨3985050,4238790⟩,
  ⟨3984887,4238636⟩,
  ⟨3984724,4238482⟩,
  ⟨3984561,4238328⟩,
  ⟨3984398,4238174⟩,
  ⟨3984236,4238020⟩,
  ⟨3984073,4237866⟩,
  ⟨3983910,4237712⟩,
  ⟨3983748,4237559⟩,
  ⟨3983585,4237405⟩,
  ⟨3983423,4237251⟩,
  ⟨3983260,4237098⟩,
  ⟨3983098,4236944⟩,
  ⟨3982936,4236790⟩,
  ⟨3982774,4236637⟩,
  ⟨3982611,4236484⟩,
  ⟨3982449,4236330⟩,
  ⟨3982287,4236177⟩,
  ⟨3982125,4236024⟩,
  ⟨3981963,4235870⟩,
  ⟨3981801,4235717⟩,
  ⟨3981639,4235564⟩,
  ⟨3981477,4235411⟩,
  ⟨3981316,4235258⟩,
  ⟨3981154,4235105⟩,
  ⟨3980992,4234952⟩,
  ⟨3980830,4234799⟩,
  ⟨3980669,4234646⟩,
  ⟨3980507,4234494⟩,
  ⟨3980346,4234341⟩
]

theorem screenA135500Block02912_02944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02912 screenA135500Boundary02944 screenA135500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2912 screenA135500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02944_02976 : List CellEndpoint := [
  ⟨3980184,4234188⟩,
  ⟨3980023,4234035⟩,
  ⟨3979861,4233883⟩,
  ⟨3979700,4233730⟩,
  ⟨3979539,4233578⟩,
  ⟨3979378,4233425⟩,
  ⟨3979217,4233273⟩,
  ⟨3979055,4233120⟩,
  ⟨3978894,4232968⟩,
  ⟨3978733,4232816⟩,
  ⟨3978572,4232664⟩,
  ⟨3978411,4232511⟩,
  ⟨3978251,4232359⟩,
  ⟨3978090,4232207⟩,
  ⟨3977929,4232055⟩,
  ⟨3977768,4231903⟩,
  ⟨3977607,4231751⟩,
  ⟨3977447,4231599⟩,
  ⟨3977286,4231447⟩,
  ⟨3977126,4231295⟩,
  ⟨3976965,4231144⟩,
  ⟨3976805,4230992⟩,
  ⟨3976644,4230840⟩,
  ⟨3976484,4230689⟩,
  ⟨3976324,4230537⟩,
  ⟨3976164,4230385⟩,
  ⟨3976003,4230234⟩,
  ⟨3975843,4230083⟩,
  ⟨3975683,4229931⟩,
  ⟨3975523,4229780⟩,
  ⟨3975363,4229628⟩,
  ⟨3975203,4229477⟩
]

theorem screenA135500Block02944_02976 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02944 screenA135500Boundary02976 screenA135500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2944 screenA135500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02976_03008 : List CellEndpoint := [
  ⟨3975043,4229326⟩,
  ⟨3974883,4229175⟩,
  ⟨3974723,4229024⟩,
  ⟨3974564,4228873⟩,
  ⟨3974404,4228721⟩,
  ⟨3974244,4228570⟩,
  ⟨3974085,4228420⟩,
  ⟨3973925,4228269⟩,
  ⟨3973766,4228118⟩,
  ⟨3973606,4227967⟩,
  ⟨3973447,4227816⟩,
  ⟨3973287,4227665⟩,
  ⟨3973128,4227515⟩,
  ⟨3972969,4227364⟩,
  ⟨3972809,4227214⟩,
  ⟨3972650,4227063⟩,
  ⟨3972491,4226913⟩,
  ⟨3972332,4226762⟩,
  ⟨3972173,4226612⟩,
  ⟨3972014,4226461⟩,
  ⟨3971855,4226311⟩,
  ⟨3971696,4226161⟩,
  ⟨3971537,4226011⟩,
  ⟨3971378,4225860⟩,
  ⟨3971219,4225710⟩,
  ⟨3971061,4225560⟩,
  ⟨3970902,4225410⟩,
  ⟨3970743,4225260⟩,
  ⟨3970585,4225110⟩,
  ⟨3970426,4224960⟩,
  ⟨3970268,4224810⟩,
  ⟨3970109,4224661⟩
]

theorem screenA135500Block02976_03008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02976 screenA135500Boundary03008 screenA135500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 2976 screenA135500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03008_03040 : List CellEndpoint := [
  ⟨3969951,4224511⟩,
  ⟨3969793,4224361⟩,
  ⟨3969634,4224211⟩,
  ⟨3969476,4224062⟩,
  ⟨3969318,4223912⟩,
  ⟨3969160,4223763⟩,
  ⟨3969002,4223613⟩,
  ⟨3968844,4223464⟩,
  ⟨3968686,4223314⟩,
  ⟨3968528,4223165⟩,
  ⟨3968370,4223016⟩,
  ⟨3968212,4222866⟩,
  ⟨3968054,4222717⟩,
  ⟨3967896,4222568⟩,
  ⟨3967738,4222419⟩,
  ⟨3967581,4222270⟩,
  ⟨3967423,4222121⟩,
  ⟨3967265,4221972⟩,
  ⟨3967108,4221823⟩,
  ⟨3966950,4221674⟩,
  ⟨3966793,4221525⟩,
  ⟨3966635,4221376⟩,
  ⟨3966478,4221227⟩,
  ⟨3966321,4221078⟩,
  ⟨3966163,4220930⟩,
  ⟨3966006,4220781⟩,
  ⟨3965849,4220632⟩,
  ⟨3965692,4220484⟩,
  ⟨3965535,4220335⟩,
  ⟨3965378,4220187⟩,
  ⟨3965221,4220038⟩,
  ⟨3965064,4219890⟩
]

theorem screenA135500Block03008_03040 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03008 screenA135500Boundary03040 screenA135500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3008 screenA135500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows03040_03072 : List CellEndpoint := [
  ⟨3964907,4219742⟩,
  ⟨3964750,4219593⟩,
  ⟨3964593,4219445⟩,
  ⟨3964436,4219297⟩,
  ⟨3964280,4219149⟩,
  ⟨3964123,4219001⟩,
  ⟨3963966,4218853⟩,
  ⟨3963810,4218705⟩,
  ⟨3963653,4218557⟩,
  ⟨3963497,4218409⟩,
  ⟨3963340,4218261⟩,
  ⟨3963184,4218113⟩,
  ⟨3963028,4217965⟩,
  ⟨3962871,4217817⟩,
  ⟨3962715,4217669⟩,
  ⟨3962559,4217522⟩,
  ⟨3962403,4217374⟩,
  ⟨3962247,4217227⟩,
  ⟨3962090,4217079⟩,
  ⟨3961934,4216931⟩,
  ⟨3961778,4216784⟩,
  ⟨3961622,4216637⟩,
  ⟨3961467,4216489⟩,
  ⟨3961311,4216342⟩,
  ⟨3961155,4216195⟩,
  ⟨3960999,4216047⟩,
  ⟨3960843,4215900⟩,
  ⟨3960688,4215753⟩,
  ⟨3960532,4215606⟩,
  ⟨3960376,4215459⟩,
  ⟨3960221,4215312⟩,
  ⟨3960065,4215165⟩
]

theorem screenA135500Block03040_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03040 screenA135500Boundary03072 screenA135500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 3040 screenA135500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows02560_02624 : List CellEndpoint := screenA135500Rows02560_02592++screenA135500Rows02592_02624
theorem screenA135500Block02560_02624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02560 screenA135500Boundary02624 screenA135500Rows02560_02624 :=
  screenA135500Block02560_02592.append screenA135500Block02592_02624

def screenA135500Rows02624_02688 : List CellEndpoint := screenA135500Rows02624_02656++screenA135500Rows02656_02688
theorem screenA135500Block02624_02688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02624 screenA135500Boundary02688 screenA135500Rows02624_02688 :=
  screenA135500Block02624_02656.append screenA135500Block02656_02688

def screenA135500Rows02560_02688 : List CellEndpoint := screenA135500Rows02560_02624++screenA135500Rows02624_02688
theorem screenA135500Block02560_02688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02560 screenA135500Boundary02688 screenA135500Rows02560_02688 :=
  screenA135500Block02560_02624.append screenA135500Block02624_02688

def screenA135500Rows02688_02752 : List CellEndpoint := screenA135500Rows02688_02720++screenA135500Rows02720_02752
theorem screenA135500Block02688_02752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02688 screenA135500Boundary02752 screenA135500Rows02688_02752 :=
  screenA135500Block02688_02720.append screenA135500Block02720_02752

def screenA135500Rows02752_02816 : List CellEndpoint := screenA135500Rows02752_02784++screenA135500Rows02784_02816
theorem screenA135500Block02752_02816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02752 screenA135500Boundary02816 screenA135500Rows02752_02816 :=
  screenA135500Block02752_02784.append screenA135500Block02784_02816

def screenA135500Rows02688_02816 : List CellEndpoint := screenA135500Rows02688_02752++screenA135500Rows02752_02816
theorem screenA135500Block02688_02816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02688 screenA135500Boundary02816 screenA135500Rows02688_02816 :=
  screenA135500Block02688_02752.append screenA135500Block02752_02816

def screenA135500Rows02560_02816 : List CellEndpoint := screenA135500Rows02560_02688++screenA135500Rows02688_02816
theorem screenA135500Block02560_02816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02560 screenA135500Boundary02816 screenA135500Rows02560_02816 :=
  screenA135500Block02560_02688.append screenA135500Block02688_02816

def screenA135500Rows02816_02880 : List CellEndpoint := screenA135500Rows02816_02848++screenA135500Rows02848_02880
theorem screenA135500Block02816_02880 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02816 screenA135500Boundary02880 screenA135500Rows02816_02880 :=
  screenA135500Block02816_02848.append screenA135500Block02848_02880

def screenA135500Rows02880_02944 : List CellEndpoint := screenA135500Rows02880_02912++screenA135500Rows02912_02944
theorem screenA135500Block02880_02944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02880 screenA135500Boundary02944 screenA135500Rows02880_02944 :=
  screenA135500Block02880_02912.append screenA135500Block02912_02944

def screenA135500Rows02816_02944 : List CellEndpoint := screenA135500Rows02816_02880++screenA135500Rows02880_02944
theorem screenA135500Block02816_02944 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02816 screenA135500Boundary02944 screenA135500Rows02816_02944 :=
  screenA135500Block02816_02880.append screenA135500Block02880_02944

def screenA135500Rows02944_03008 : List CellEndpoint := screenA135500Rows02944_02976++screenA135500Rows02976_03008
theorem screenA135500Block02944_03008 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02944 screenA135500Boundary03008 screenA135500Rows02944_03008 :=
  screenA135500Block02944_02976.append screenA135500Block02976_03008

def screenA135500Rows03008_03072 : List CellEndpoint := screenA135500Rows03008_03040++screenA135500Rows03040_03072
theorem screenA135500Block03008_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary03008 screenA135500Boundary03072 screenA135500Rows03008_03072 :=
  screenA135500Block03008_03040.append screenA135500Block03040_03072

def screenA135500Rows02944_03072 : List CellEndpoint := screenA135500Rows02944_03008++screenA135500Rows03008_03072
theorem screenA135500Block02944_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02944 screenA135500Boundary03072 screenA135500Rows02944_03072 :=
  screenA135500Block02944_03008.append screenA135500Block03008_03072

def screenA135500Rows02816_03072 : List CellEndpoint := screenA135500Rows02816_02944++screenA135500Rows02944_03072
theorem screenA135500Block02816_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02816 screenA135500Boundary03072 screenA135500Rows02816_03072 :=
  screenA135500Block02816_02944.append screenA135500Block02944_03072

def screenA135500Rows02560_03072 : List CellEndpoint := screenA135500Rows02560_02816++screenA135500Rows02816_03072
theorem screenA135500Block02560_03072 : GridCertificateBlock screenA135500Parameters screenA135500Boundary02560 screenA135500Boundary03072 screenA135500Rows02560_03072 :=
  screenA135500Block02560_02816.append screenA135500Block02816_03072

end V8.RealModel.ScreenGrid
