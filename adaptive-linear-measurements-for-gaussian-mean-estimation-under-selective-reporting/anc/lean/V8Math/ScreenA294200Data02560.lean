import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows02560_02592 : List CellEndpoint := [
  ⟨4232664,4473587⟩,
  ⟨4232488,4473420⟩,
  ⟨4232313,4473253⟩,
  ⟨4232137,4473086⟩,
  ⟨4231962,4472919⟩,
  ⟨4231787,4472753⟩,
  ⟨4231611,4472586⟩,
  ⟨4231436,4472419⟩,
  ⟨4231261,4472253⟩,
  ⟨4231086,4472086⟩,
  ⟨4230911,4471920⟩,
  ⟨4230736,4471754⟩,
  ⟨4230561,4471587⟩,
  ⟨4230386,4471421⟩,
  ⟨4230212,4471255⟩,
  ⟨4230037,4471089⟩,
  ⟨4229862,4470923⟩,
  ⟨4229688,4470757⟩,
  ⟨4229513,4470591⟩,
  ⟨4229339,4470425⟩,
  ⟨4229165,4470259⟩,
  ⟨4228990,4470093⟩,
  ⟨4228816,4469928⟩,
  ⟨4228642,4469762⟩,
  ⟨4228468,4469596⟩,
  ⟨4228294,4469431⟩,
  ⟨4228120,4469265⟩,
  ⟨4227946,4469100⟩,
  ⟨4227772,4468935⟩,
  ⟨4227598,4468769⟩,
  ⟨4227424,4468604⟩,
  ⟨4227250,4468439⟩
]

theorem screenA294200Block02560_02592 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02560 screenA294200Boundary02592 screenA294200Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2560 screenA294200Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02592_02624 : List CellEndpoint := [
  ⟨4227077,4468274⟩,
  ⟨4226903,4468109⟩,
  ⟨4226730,4467944⟩,
  ⟨4226556,4467779⟩,
  ⟨4226383,4467614⟩,
  ⟨4226209,4467449⟩,
  ⟨4226036,4467284⟩,
  ⟨4225863,4467120⟩,
  ⟨4225690,4466955⟩,
  ⟨4225517,4466790⟩,
  ⟨4225344,4466626⟩,
  ⟨4225171,4466461⟩,
  ⟨4224998,4466297⟩,
  ⟨4224825,4466132⟩,
  ⟨4224652,4465968⟩,
  ⟨4224479,4465804⟩,
  ⟨4224307,4465640⟩,
  ⟨4224134,4465476⟩,
  ⟨4223961,4465312⟩,
  ⟨4223789,4465147⟩,
  ⟨4223616,4464984⟩,
  ⟨4223444,4464820⟩,
  ⟨4223272,4464656⟩,
  ⟨4223099,4464492⟩,
  ⟨4222927,4464328⟩,
  ⟨4222755,4464165⟩,
  ⟨4222583,4464001⟩,
  ⟨4222411,4463837⟩,
  ⟨4222239,4463674⟩,
  ⟨4222067,4463510⟩,
  ⟨4221895,4463347⟩,
  ⟨4221723,4463184⟩
]

theorem screenA294200Block02592_02624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02592 screenA294200Boundary02624 screenA294200Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2592 screenA294200Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02624_02656 : List CellEndpoint := [
  ⟨4221552,4463020⟩,
  ⟨4221380,4462857⟩,
  ⟨4221208,4462694⟩,
  ⟨4221037,4462531⟩,
  ⟨4220865,4462368⟩,
  ⟨4220694,4462205⟩,
  ⟨4220522,4462042⟩,
  ⟨4220351,4461879⟩,
  ⟨4220180,4461716⟩,
  ⟨4220009,4461553⟩,
  ⟨4219838,4461391⟩,
  ⟨4219666,4461228⟩,
  ⟨4219495,4461065⟩,
  ⟨4219324,4460903⟩,
  ⟨4219154,4460740⟩,
  ⟨4218983,4460578⟩,
  ⟨4218812,4460416⟩,
  ⟨4218641,4460253⟩,
  ⟨4218470,4460091⟩,
  ⟨4218300,4459929⟩,
  ⟨4218129,4459767⟩,
  ⟨4217959,4459604⟩,
  ⟨4217788,4459442⟩,
  ⟨4217618,4459280⟩,
  ⟨4217448,4459119⟩,
  ⟨4217277,4458957⟩,
  ⟨4217107,4458795⟩,
  ⟨4216937,4458633⟩,
  ⟨4216767,4458471⟩,
  ⟨4216597,4458310⟩,
  ⟨4216427,4458148⟩,
  ⟨4216257,4457987⟩
]

theorem screenA294200Block02624_02656 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02624 screenA294200Boundary02656 screenA294200Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2624 screenA294200Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02656_02688 : List CellEndpoint := [
  ⟨4216087,4457825⟩,
  ⟨4215917,4457664⟩,
  ⟨4215747,4457502⟩,
  ⟨4215578,4457341⟩,
  ⟨4215408,4457180⟩,
  ⟨4215239,4457018⟩,
  ⟨4215069,4456857⟩,
  ⟨4214900,4456696⟩,
  ⟨4214730,4456535⟩,
  ⟨4214561,4456374⟩,
  ⟨4214392,4456213⟩,
  ⟨4214222,4456052⟩,
  ⟨4214053,4455892⟩,
  ⟨4213884,4455731⟩,
  ⟨4213715,4455570⟩,
  ⟨4213546,4455409⟩,
  ⟨4213377,4455249⟩,
  ⟨4213208,4455088⟩,
  ⟨4213039,4454928⟩,
  ⟨4212870,4454767⟩,
  ⟨4212702,4454607⟩,
  ⟨4212533,4454447⟩,
  ⟨4212364,4454286⟩,
  ⟨4212196,4454126⟩,
  ⟨4212027,4453966⟩,
  ⟨4211859,4453806⟩,
  ⟨4211691,4453646⟩,
  ⟨4211522,4453486⟩,
  ⟨4211354,4453326⟩,
  ⟨4211186,4453166⟩,
  ⟨4211018,4453006⟩,
  ⟨4210850,4452846⟩
]

theorem screenA294200Block02656_02688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02656 screenA294200Boundary02688 screenA294200Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2656 screenA294200Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02688_02720 : List CellEndpoint := [
  ⟨4210682,4452687⟩,
  ⟨4210514,4452527⟩,
  ⟨4210346,4452367⟩,
  ⟨4210178,4452208⟩,
  ⟨4210010,4452048⟩,
  ⟨4209842,4451889⟩,
  ⟨4209674,4451729⟩,
  ⟨4209507,4451570⟩,
  ⟨4209339,4451411⟩,
  ⟨4209172,4451251⟩,
  ⟨4209004,4451092⟩,
  ⟨4208837,4450933⟩,
  ⟨4208669,4450774⟩,
  ⟨4208502,4450615⟩,
  ⟨4208335,4450456⟩,
  ⟨4208168,4450297⟩,
  ⟨4208000,4450138⟩,
  ⟨4207833,4449979⟩,
  ⟨4207666,4449821⟩,
  ⟨4207499,4449662⟩,
  ⟨4207332,4449503⟩,
  ⟨4207166,4449345⟩,
  ⟨4206999,4449186⟩,
  ⟨4206832,4449028⟩,
  ⟨4206665,4448869⟩,
  ⟨4206499,4448711⟩,
  ⟨4206332,4448552⟩,
  ⟨4206166,4448394⟩,
  ⟨4205999,4448236⟩,
  ⟨4205833,4448078⟩,
  ⟨4205666,4447920⟩,
  ⟨4205500,4447761⟩
]

theorem screenA294200Block02688_02720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02688 screenA294200Boundary02720 screenA294200Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2688 screenA294200Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02720_02752 : List CellEndpoint := [
  ⟨4205334,4447603⟩,
  ⟨4205168,4447446⟩,
  ⟨4205001,4447288⟩,
  ⟨4204835,4447130⟩,
  ⟨4204669,4446972⟩,
  ⟨4204503,4446814⟩,
  ⟨4204337,4446656⟩,
  ⟨4204171,4446499⟩,
  ⟨4204006,4446341⟩,
  ⟨4203840,4446184⟩,
  ⟨4203674,4446026⟩,
  ⟨4203509,4445869⟩,
  ⟨4203343,4445711⟩,
  ⟨4203177,4445554⟩,
  ⟨4203012,4445397⟩,
  ⟨4202846,4445240⟩,
  ⟨4202681,4445082⟩,
  ⟨4202516,4444925⟩,
  ⟨4202350,4444768⟩,
  ⟨4202185,4444611⟩,
  ⟨4202020,4444454⟩,
  ⟨4201855,4444297⟩,
  ⟨4201690,4444140⟩,
  ⟨4201525,4443984⟩,
  ⟨4201360,4443827⟩,
  ⟨4201195,4443670⟩,
  ⟨4201030,4443513⟩,
  ⟨4200865,4443357⟩,
  ⟨4200701,4443200⟩,
  ⟨4200536,4443044⟩,
  ⟨4200371,4442887⟩,
  ⟨4200207,4442731⟩
]

theorem screenA294200Block02720_02752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02720 screenA294200Boundary02752 screenA294200Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2720 screenA294200Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02752_02784 : List CellEndpoint := [
  ⟨4200042,4442575⟩,
  ⟨4199878,4442418⟩,
  ⟨4199713,4442262⟩,
  ⟨4199549,4442106⟩,
  ⟨4199385,4441950⟩,
  ⟨4199221,4441794⟩,
  ⟨4199056,4441638⟩,
  ⟨4198892,4441482⟩,
  ⟨4198728,4441326⟩,
  ⟨4198564,4441170⟩,
  ⟨4198400,4441014⟩,
  ⟨4198236,4440858⟩,
  ⟨4198072,4440703⟩,
  ⟨4197909,4440547⟩,
  ⟨4197745,4440391⟩,
  ⟨4197581,4440236⟩,
  ⟨4197417,4440080⟩,
  ⟨4197254,4439925⟩,
  ⟨4197090,4439769⟩,
  ⟨4196927,4439614⟩,
  ⟨4196763,4439459⟩,
  ⟨4196600,4439303⟩,
  ⟨4196437,4439148⟩,
  ⟨4196273,4438993⟩,
  ⟨4196110,4438838⟩,
  ⟨4195947,4438683⟩,
  ⟨4195784,4438528⟩,
  ⟨4195621,4438373⟩,
  ⟨4195458,4438218⟩,
  ⟨4195295,4438063⟩,
  ⟨4195132,4437908⟩,
  ⟨4194969,4437753⟩
]

theorem screenA294200Block02752_02784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02752 screenA294200Boundary02784 screenA294200Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2752 screenA294200Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02784_02816 : List CellEndpoint := [
  ⟨4194806,4437599⟩,
  ⟨4194643,4437444⟩,
  ⟨4194481,4437289⟩,
  ⟨4194318,4437135⟩,
  ⟨4194155,4436980⟩,
  ⟨4193993,4436826⟩,
  ⟨4193830,4436672⟩,
  ⟨4193668,4436517⟩,
  ⟨4193506,4436363⟩,
  ⟨4193343,4436209⟩,
  ⟨4193181,4436054⟩,
  ⟨4193019,4435900⟩,
  ⟨4192857,4435746⟩,
  ⟨4192694,4435592⟩,
  ⟨4192532,4435438⟩,
  ⟨4192370,4435284⟩,
  ⟨4192208,4435130⟩,
  ⟨4192046,4434976⟩,
  ⟨4191885,4434823⟩,
  ⟨4191723,4434669⟩,
  ⟨4191561,4434515⟩,
  ⟨4191399,4434362⟩,
  ⟨4191238,4434208⟩,
  ⟨4191076,4434054⟩,
  ⟨4190915,4433901⟩,
  ⟨4190753,4433747⟩,
  ⟨4190592,4433594⟩,
  ⟨4190430,4433441⟩,
  ⟨4190269,4433287⟩,
  ⟨4190108,4433134⟩,
  ⟨4189946,4432981⟩,
  ⟨4189785,4432828⟩
]

theorem screenA294200Block02784_02816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02784 screenA294200Boundary02816 screenA294200Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2784 screenA294200Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02816_02848 : List CellEndpoint := [
  ⟨4189624,4432675⟩,
  ⟨4189463,4432522⟩,
  ⟨4189302,4432369⟩,
  ⟨4189141,4432216⟩,
  ⟨4188980,4432063⟩,
  ⟨4188819,4431910⟩,
  ⟨4188658,4431757⟩,
  ⟨4188497,4431604⟩,
  ⟨4188337,4431452⟩,
  ⟨4188176,4431299⟩,
  ⟨4188015,4431146⟩,
  ⟨4187855,4430994⟩,
  ⟨4187694,4430841⟩,
  ⟨4187534,4430689⟩,
  ⟨4187373,4430536⟩,
  ⟨4187213,4430384⟩,
  ⟨4187053,4430232⟩,
  ⟨4186892,4430079⟩,
  ⟨4186732,4429927⟩,
  ⟨4186572,4429775⟩,
  ⟨4186412,4429623⟩,
  ⟨4186252,4429471⟩,
  ⟨4186092,4429319⟩,
  ⟨4185932,4429167⟩,
  ⟨4185772,4429015⟩,
  ⟨4185612,4428863⟩,
  ⟨4185452,4428711⟩,
  ⟨4185293,4428560⟩,
  ⟨4185133,4428408⟩,
  ⟨4184973,4428256⟩,
  ⟨4184814,4428104⟩,
  ⟨4184654,4427953⟩
]

theorem screenA294200Block02816_02848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02816 screenA294200Boundary02848 screenA294200Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2816 screenA294200Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02848_02880 : List CellEndpoint := [
  ⟨4184495,4427801⟩,
  ⟨4184335,4427650⟩,
  ⟨4184176,4427498⟩,
  ⟨4184016,4427347⟩,
  ⟨4183857,4427196⟩,
  ⟨4183698,4427044⟩,
  ⟨4183539,4426893⟩,
  ⟨4183379,4426742⟩,
  ⟨4183220,4426591⟩,
  ⟨4183061,4426440⟩,
  ⟨4182902,4426289⟩,
  ⟨4182743,4426138⟩,
  ⟨4182584,4425987⟩,
  ⟨4182426,4425836⟩,
  ⟨4182267,4425685⟩,
  ⟨4182108,4425534⟩,
  ⟨4181949,4425383⟩,
  ⟨4181791,4425233⟩,
  ⟨4181632,4425082⟩,
  ⟨4181474,4424931⟩,
  ⟨4181315,4424781⟩,
  ⟨4181157,4424630⟩,
  ⟨4180998,4424480⟩,
  ⟨4180840,4424329⟩,
  ⟨4180681,4424179⟩,
  ⟨4180523,4424029⟩,
  ⟨4180365,4423878⟩,
  ⟨4180207,4423728⟩,
  ⟨4180049,4423578⟩,
  ⟨4179891,4423428⟩,
  ⟨4179733,4423278⟩,
  ⟨4179575,4423128⟩
]

theorem screenA294200Block02848_02880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02848 screenA294200Boundary02880 screenA294200Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2848 screenA294200Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02880_02912 : List CellEndpoint := [
  ⟨4179417,4422978⟩,
  ⟨4179259,4422828⟩,
  ⟨4179101,4422678⟩,
  ⟨4178943,4422528⟩,
  ⟨4178786,4422378⟩,
  ⟨4178628,4422228⟩,
  ⟨4178470,4422079⟩,
  ⟨4178313,4421929⟩,
  ⟨4178155,4421779⟩,
  ⟨4177998,4421630⟩,
  ⟨4177840,4421480⟩,
  ⟨4177683,4421331⟩,
  ⟨4177526,4421181⟩,
  ⟨4177369,4421032⟩,
  ⟨4177211,4420883⟩,
  ⟨4177054,4420733⟩,
  ⟨4176897,4420584⟩,
  ⟨4176740,4420435⟩,
  ⟨4176583,4420286⟩,
  ⟨4176426,4420137⟩,
  ⟨4176269,4419988⟩,
  ⟨4176112,4419839⟩,
  ⟨4175955,4419690⟩,
  ⟨4175799,4419541⟩,
  ⟨4175642,4419392⟩,
  ⟨4175485,4419243⟩,
  ⟨4175328,4419094⟩,
  ⟨4175172,4418945⟩,
  ⟨4175015,4418797⟩,
  ⟨4174859,4418648⟩,
  ⟨4174702,4418500⟩,
  ⟨4174546,4418351⟩
]

theorem screenA294200Block02880_02912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02880 screenA294200Boundary02912 screenA294200Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2880 screenA294200Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02912_02944 : List CellEndpoint := [
  ⟨4174390,4418202⟩,
  ⟨4174233,4418054⟩,
  ⟨4174077,4417906⟩,
  ⟨4173921,4417757⟩,
  ⟨4173765,4417609⟩,
  ⟨4173609,4417461⟩,
  ⟨4173453,4417312⟩,
  ⟨4173297,4417164⟩,
  ⟨4173141,4417016⟩,
  ⟨4172985,4416868⟩,
  ⟨4172829,4416720⟩,
  ⟨4172673,4416572⟩,
  ⟨4172517,4416424⟩,
  ⟨4172362,4416276⟩,
  ⟨4172206,4416128⟩,
  ⟨4172050,4415981⟩,
  ⟨4171895,4415833⟩,
  ⟨4171739,4415685⟩,
  ⟨4171584,4415537⟩,
  ⟨4171428,4415390⟩,
  ⟨4171273,4415242⟩,
  ⟨4171118,4415095⟩,
  ⟨4170962,4414947⟩,
  ⟨4170807,4414800⟩,
  ⟨4170652,4414652⟩,
  ⟨4170497,4414505⟩,
  ⟨4170342,4414358⟩,
  ⟨4170187,4414210⟩,
  ⟨4170032,4414063⟩,
  ⟨4169877,4413916⟩,
  ⟨4169722,4413769⟩,
  ⟨4169567,4413622⟩
]

theorem screenA294200Block02912_02944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02912 screenA294200Boundary02944 screenA294200Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2912 screenA294200Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02944_02976 : List CellEndpoint := [
  ⟨4169412,4413475⟩,
  ⟨4169257,4413328⟩,
  ⟨4169103,4413181⟩,
  ⟨4168948,4413034⟩,
  ⟨4168793,4412887⟩,
  ⟨4168639,4412740⟩,
  ⟨4168484,4412594⟩,
  ⟨4168330,4412447⟩,
  ⟨4168175,4412300⟩,
  ⟨4168021,4412154⟩,
  ⟨4167866,4412007⟩,
  ⟨4167712,4411860⟩,
  ⟨4167558,4411714⟩,
  ⟨4167404,4411568⟩,
  ⟨4167250,4411421⟩,
  ⟨4167095,4411275⟩,
  ⟨4166941,4411129⟩,
  ⟨4166787,4410982⟩,
  ⟨4166633,4410836⟩,
  ⟨4166479,4410690⟩,
  ⟨4166326,4410544⟩,
  ⟨4166172,4410398⟩,
  ⟨4166018,4410252⟩,
  ⟨4165864,4410106⟩,
  ⟨4165711,4409960⟩,
  ⟨4165557,4409814⟩,
  ⟨4165403,4409668⟩,
  ⟨4165250,4409522⟩,
  ⟨4165096,4409376⟩,
  ⟨4164943,4409231⟩,
  ⟨4164789,4409085⟩,
  ⟨4164636,4408939⟩
]

theorem screenA294200Block02944_02976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02944 screenA294200Boundary02976 screenA294200Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2944 screenA294200Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02976_03008 : List CellEndpoint := [
  ⟨4164483,4408794⟩,
  ⟨4164330,4408648⟩,
  ⟨4164176,4408503⟩,
  ⟨4164023,4408357⟩,
  ⟨4163870,4408212⟩,
  ⟨4163717,4408066⟩,
  ⟨4163564,4407921⟩,
  ⟨4163411,4407776⟩,
  ⟨4163258,4407631⟩,
  ⟨4163105,4407485⟩,
  ⟨4162952,4407340⟩,
  ⟨4162799,4407195⟩,
  ⟨4162647,4407050⟩,
  ⟨4162494,4406905⟩,
  ⟨4162341,4406760⟩,
  ⟨4162189,4406615⟩,
  ⟨4162036,4406470⟩,
  ⟨4161884,4406325⟩,
  ⟨4161731,4406181⟩,
  ⟨4161579,4406036⟩,
  ⟨4161426,4405891⟩,
  ⟨4161274,4405747⟩,
  ⟨4161122,4405602⟩,
  ⟨4160969,4405457⟩,
  ⟨4160817,4405313⟩,
  ⟨4160665,4405168⟩,
  ⟨4160513,4405024⟩,
  ⟨4160361,4404880⟩,
  ⟨4160209,4404735⟩,
  ⟨4160057,4404591⟩,
  ⟨4159905,4404447⟩,
  ⟨4159753,4404302⟩
]

theorem screenA294200Block02976_03008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02976 screenA294200Boundary03008 screenA294200Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 2976 screenA294200Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03008_03040 : List CellEndpoint := [
  ⟨4159601,4404158⟩,
  ⟨4159449,4404014⟩,
  ⟨4159298,4403870⟩,
  ⟨4159146,4403726⟩,
  ⟨4158994,4403582⟩,
  ⟨4158843,4403438⟩,
  ⟨4158691,4403294⟩,
  ⟨4158539,4403150⟩,
  ⟨4158388,4403006⟩,
  ⟨4158237,4402863⟩,
  ⟨4158085,4402719⟩,
  ⟨4157934,4402575⟩,
  ⟨4157782,4402431⟩,
  ⟨4157631,4402288⟩,
  ⟨4157480,4402144⟩,
  ⟨4157329,4402001⟩,
  ⟨4157178,4401857⟩,
  ⟨4157027,4401714⟩,
  ⟨4156876,4401570⟩,
  ⟨4156725,4401427⟩,
  ⟨4156574,4401284⟩,
  ⟨4156423,4401140⟩,
  ⟨4156272,4400997⟩,
  ⟨4156121,4400854⟩,
  ⟨4155970,4400711⟩,
  ⟨4155820,4400568⟩,
  ⟨4155669,4400425⟩,
  ⟨4155518,4400282⟩,
  ⟨4155368,4400139⟩,
  ⟨4155217,4399996⟩,
  ⟨4155067,4399853⟩,
  ⟨4154916,4399710⟩
]

theorem screenA294200Block03008_03040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03008 screenA294200Boundary03040 screenA294200Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3008 screenA294200Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows03040_03072 : List CellEndpoint := [
  ⟨4154766,4399567⟩,
  ⟨4154616,4399425⟩,
  ⟨4154465,4399282⟩,
  ⟨4154315,4399139⟩,
  ⟨4154165,4398997⟩,
  ⟨4154015,4398854⟩,
  ⟨4153864,4398711⟩,
  ⟨4153714,4398569⟩,
  ⟨4153564,4398426⟩,
  ⟨4153414,4398284⟩,
  ⟨4153264,4398142⟩,
  ⟨4153114,4397999⟩,
  ⟨4152964,4397857⟩,
  ⟨4152815,4397715⟩,
  ⟨4152665,4397573⟩,
  ⟨4152515,4397430⟩,
  ⟨4152365,4397288⟩,
  ⟨4152216,4397146⟩,
  ⟨4152066,4397004⟩,
  ⟨4151917,4396862⟩,
  ⟨4151767,4396720⟩,
  ⟨4151618,4396578⟩,
  ⟨4151468,4396437⟩,
  ⟨4151319,4396295⟩,
  ⟨4151169,4396153⟩,
  ⟨4151020,4396011⟩,
  ⟨4150871,4395869⟩,
  ⟨4150722,4395728⟩,
  ⟨4150573,4395586⟩,
  ⟨4150423,4395445⟩,
  ⟨4150274,4395303⟩,
  ⟨4150125,4395162⟩
]

theorem screenA294200Block03040_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03040 screenA294200Boundary03072 screenA294200Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 3040 screenA294200Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows02560_02624 : List CellEndpoint := screenA294200Rows02560_02592++screenA294200Rows02592_02624
theorem screenA294200Block02560_02624 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02560 screenA294200Boundary02624 screenA294200Rows02560_02624 :=
  screenA294200Block02560_02592.append screenA294200Block02592_02624

def screenA294200Rows02624_02688 : List CellEndpoint := screenA294200Rows02624_02656++screenA294200Rows02656_02688
theorem screenA294200Block02624_02688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02624 screenA294200Boundary02688 screenA294200Rows02624_02688 :=
  screenA294200Block02624_02656.append screenA294200Block02656_02688

def screenA294200Rows02560_02688 : List CellEndpoint := screenA294200Rows02560_02624++screenA294200Rows02624_02688
theorem screenA294200Block02560_02688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02560 screenA294200Boundary02688 screenA294200Rows02560_02688 :=
  screenA294200Block02560_02624.append screenA294200Block02624_02688

def screenA294200Rows02688_02752 : List CellEndpoint := screenA294200Rows02688_02720++screenA294200Rows02720_02752
theorem screenA294200Block02688_02752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02688 screenA294200Boundary02752 screenA294200Rows02688_02752 :=
  screenA294200Block02688_02720.append screenA294200Block02720_02752

def screenA294200Rows02752_02816 : List CellEndpoint := screenA294200Rows02752_02784++screenA294200Rows02784_02816
theorem screenA294200Block02752_02816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02752 screenA294200Boundary02816 screenA294200Rows02752_02816 :=
  screenA294200Block02752_02784.append screenA294200Block02784_02816

def screenA294200Rows02688_02816 : List CellEndpoint := screenA294200Rows02688_02752++screenA294200Rows02752_02816
theorem screenA294200Block02688_02816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02688 screenA294200Boundary02816 screenA294200Rows02688_02816 :=
  screenA294200Block02688_02752.append screenA294200Block02752_02816

def screenA294200Rows02560_02816 : List CellEndpoint := screenA294200Rows02560_02688++screenA294200Rows02688_02816
theorem screenA294200Block02560_02816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02560 screenA294200Boundary02816 screenA294200Rows02560_02816 :=
  screenA294200Block02560_02688.append screenA294200Block02688_02816

def screenA294200Rows02816_02880 : List CellEndpoint := screenA294200Rows02816_02848++screenA294200Rows02848_02880
theorem screenA294200Block02816_02880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02816 screenA294200Boundary02880 screenA294200Rows02816_02880 :=
  screenA294200Block02816_02848.append screenA294200Block02848_02880

def screenA294200Rows02880_02944 : List CellEndpoint := screenA294200Rows02880_02912++screenA294200Rows02912_02944
theorem screenA294200Block02880_02944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02880 screenA294200Boundary02944 screenA294200Rows02880_02944 :=
  screenA294200Block02880_02912.append screenA294200Block02912_02944

def screenA294200Rows02816_02944 : List CellEndpoint := screenA294200Rows02816_02880++screenA294200Rows02880_02944
theorem screenA294200Block02816_02944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02816 screenA294200Boundary02944 screenA294200Rows02816_02944 :=
  screenA294200Block02816_02880.append screenA294200Block02880_02944

def screenA294200Rows02944_03008 : List CellEndpoint := screenA294200Rows02944_02976++screenA294200Rows02976_03008
theorem screenA294200Block02944_03008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02944 screenA294200Boundary03008 screenA294200Rows02944_03008 :=
  screenA294200Block02944_02976.append screenA294200Block02976_03008

def screenA294200Rows03008_03072 : List CellEndpoint := screenA294200Rows03008_03040++screenA294200Rows03040_03072
theorem screenA294200Block03008_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary03008 screenA294200Boundary03072 screenA294200Rows03008_03072 :=
  screenA294200Block03008_03040.append screenA294200Block03040_03072

def screenA294200Rows02944_03072 : List CellEndpoint := screenA294200Rows02944_03008++screenA294200Rows03008_03072
theorem screenA294200Block02944_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02944 screenA294200Boundary03072 screenA294200Rows02944_03072 :=
  screenA294200Block02944_03008.append screenA294200Block03008_03072

def screenA294200Rows02816_03072 : List CellEndpoint := screenA294200Rows02816_02944++screenA294200Rows02944_03072
theorem screenA294200Block02816_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02816 screenA294200Boundary03072 screenA294200Rows02816_03072 :=
  screenA294200Block02816_02944.append screenA294200Block02944_03072

def screenA294200Rows02560_03072 : List CellEndpoint := screenA294200Rows02560_02816++screenA294200Rows02816_03072
theorem screenA294200Block02560_03072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary02560 screenA294200Boundary03072 screenA294200Rows02560_03072 :=
  screenA294200Block02560_02816.append screenA294200Block02816_03072

end V8.RealModel.ScreenGrid
