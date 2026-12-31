import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows13824_13856 : List CellEndpoint := [
  ⟨3368682,3666747⟩,
  ⟨3368641,3666710⟩,
  ⟨3368599,3666673⟩,
  ⟨3368558,3666636⟩,
  ⟨3368516,3666599⟩,
  ⟨3368475,3666562⟩,
  ⟨3368433,3666525⟩,
  ⟨3368391,3666488⟩,
  ⟨3368350,3666451⟩,
  ⟨3368308,3666414⟩,
  ⟨3368267,3666377⟩,
  ⟨3368225,3666340⟩,
  ⟨3368184,3666303⟩,
  ⟨3368142,3666266⟩,
  ⟨3368101,3666229⟩,
  ⟨3368059,3666192⟩,
  ⟨3368018,3666155⟩,
  ⟨3367976,3666118⟩,
  ⟨3367935,3666081⟩,
  ⟨3367893,3666044⟩,
  ⟨3367852,3666007⟩,
  ⟨3367810,3665970⟩,
  ⟨3367769,3665933⟩,
  ⟨3367727,3665896⟩,
  ⟨3367686,3665859⟩,
  ⟨3367644,3665822⟩,
  ⟨3367603,3665786⟩,
  ⟨3367561,3665749⟩,
  ⟨3367520,3665712⟩,
  ⟨3367478,3665675⟩,
  ⟨3367437,3665638⟩,
  ⟨3367395,3665601⟩
]

theorem screenA268900Block13824_13856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13824 screenA268900Boundary13856 screenA268900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13824 screenA268900Rows13824_13856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13856_13888 : List CellEndpoint := [
  ⟨3367354,3665564⟩,
  ⟨3367312,3665527⟩,
  ⟨3367271,3665490⟩,
  ⟨3367230,3665453⟩,
  ⟨3367188,3665416⟩,
  ⟨3367147,3665379⟩,
  ⟨3367105,3665342⟩,
  ⟨3367064,3665305⟩,
  ⟨3367022,3665268⟩,
  ⟨3366981,3665232⟩,
  ⟨3366939,3665195⟩,
  ⟨3366898,3665158⟩,
  ⟨3366856,3665121⟩,
  ⟨3366815,3665084⟩,
  ⟨3366774,3665047⟩,
  ⟨3366732,3665010⟩,
  ⟨3366691,3664973⟩,
  ⟨3366649,3664936⟩,
  ⟨3366608,3664899⟩,
  ⟨3366566,3664863⟩,
  ⟨3366525,3664826⟩,
  ⟨3366484,3664789⟩,
  ⟨3366442,3664752⟩,
  ⟨3366401,3664715⟩,
  ⟨3366359,3664678⟩,
  ⟨3366318,3664641⟩,
  ⟨3366276,3664604⟩,
  ⟨3366235,3664567⟩,
  ⟨3366194,3664531⟩,
  ⟨3366152,3664494⟩,
  ⟨3366111,3664457⟩,
  ⟨3366069,3664420⟩
]

theorem screenA268900Block13856_13888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13856 screenA268900Boundary13888 screenA268900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13856 screenA268900Rows13856_13888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13888_13920 : List CellEndpoint := [
  ⟨3366028,3664383⟩,
  ⟨3365987,3664346⟩,
  ⟨3365945,3664309⟩,
  ⟨3365904,3664273⟩,
  ⟨3365862,3664236⟩,
  ⟨3365821,3664199⟩,
  ⟨3365780,3664162⟩,
  ⟨3365738,3664125⟩,
  ⟨3365697,3664088⟩,
  ⟨3365655,3664051⟩,
  ⟨3365614,3664015⟩,
  ⟨3365573,3663978⟩,
  ⟨3365531,3663941⟩,
  ⟨3365490,3663904⟩,
  ⟨3365449,3663867⟩,
  ⟨3365407,3663830⟩,
  ⟨3365366,3663794⟩,
  ⟨3365324,3663757⟩,
  ⟨3365283,3663720⟩,
  ⟨3365242,3663683⟩,
  ⟨3365200,3663646⟩,
  ⟨3365159,3663610⟩,
  ⟨3365118,3663573⟩,
  ⟨3365076,3663536⟩,
  ⟨3365035,3663499⟩,
  ⟨3364994,3663462⟩,
  ⟨3364952,3663425⟩,
  ⟨3364911,3663389⟩,
  ⟨3364869,3663352⟩,
  ⟨3364828,3663315⟩,
  ⟨3364787,3663278⟩,
  ⟨3364745,3663242⟩
]

theorem screenA268900Block13888_13920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13888 screenA268900Boundary13920 screenA268900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13888 screenA268900Rows13888_13920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13920_13952 : List CellEndpoint := [
  ⟨3364704,3663205⟩,
  ⟨3364663,3663168⟩,
  ⟨3364621,3663131⟩,
  ⟨3364580,3663094⟩,
  ⟨3364539,3663058⟩,
  ⟨3364497,3663021⟩,
  ⟨3364456,3662984⟩,
  ⟨3364415,3662947⟩,
  ⟨3364374,3662910⟩,
  ⟨3364332,3662874⟩,
  ⟨3364291,3662837⟩,
  ⟨3364250,3662800⟩,
  ⟨3364208,3662763⟩,
  ⟨3364167,3662727⟩,
  ⟨3364126,3662690⟩,
  ⟨3364084,3662653⟩,
  ⟨3364043,3662616⟩,
  ⟨3364002,3662580⟩,
  ⟨3363961,3662543⟩,
  ⟨3363919,3662506⟩,
  ⟨3363878,3662469⟩,
  ⟨3363837,3662433⟩,
  ⟨3363795,3662396⟩,
  ⟨3363754,3662359⟩,
  ⟨3363713,3662322⟩,
  ⟨3363672,3662286⟩,
  ⟨3363630,3662249⟩,
  ⟨3363589,3662212⟩,
  ⟨3363548,3662176⟩,
  ⟨3363506,3662139⟩,
  ⟨3363465,3662102⟩,
  ⟨3363424,3662065⟩
]

theorem screenA268900Block13920_13952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13920 screenA268900Boundary13952 screenA268900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13920 screenA268900Rows13920_13952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13952_13984 : List CellEndpoint := [
  ⟨3363383,3662029⟩,
  ⟨3363341,3661992⟩,
  ⟨3363300,3661955⟩,
  ⟨3363259,3661919⟩,
  ⟨3363218,3661882⟩,
  ⟨3363176,3661845⟩,
  ⟨3363135,3661808⟩,
  ⟨3363094,3661772⟩,
  ⟨3363053,3661735⟩,
  ⟨3363011,3661698⟩,
  ⟨3362970,3661662⟩,
  ⟨3362929,3661625⟩,
  ⟨3362888,3661588⟩,
  ⟨3362847,3661552⟩,
  ⟨3362805,3661515⟩,
  ⟨3362764,3661478⟩,
  ⟨3362723,3661442⟩,
  ⟨3362682,3661405⟩,
  ⟨3362640,3661368⟩,
  ⟨3362599,3661332⟩,
  ⟨3362558,3661295⟩,
  ⟨3362517,3661258⟩,
  ⟨3362476,3661222⟩,
  ⟨3362434,3661185⟩,
  ⟨3362393,3661148⟩,
  ⟨3362352,3661112⟩,
  ⟨3362311,3661075⟩,
  ⟨3362270,3661038⟩,
  ⟨3362228,3661002⟩,
  ⟨3362187,3660965⟩,
  ⟨3362146,3660928⟩,
  ⟨3362105,3660892⟩
]

theorem screenA268900Block13952_13984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13952 screenA268900Boundary13984 screenA268900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13952 screenA268900Rows13952_13984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13984_14016 : List CellEndpoint := [
  ⟨3362064,3660855⟩,
  ⟨3362022,3660818⟩,
  ⟨3361981,3660782⟩,
  ⟨3361940,3660745⟩,
  ⟨3361899,3660708⟩,
  ⟨3361858,3660672⟩,
  ⟨3361817,3660635⟩,
  ⟨3361775,3660599⟩,
  ⟨3361734,3660562⟩,
  ⟨3361693,3660525⟩,
  ⟨3361652,3660489⟩,
  ⟨3361611,3660452⟩,
  ⟨3361570,3660416⟩,
  ⟨3361528,3660379⟩,
  ⟨3361487,3660342⟩,
  ⟨3361446,3660306⟩,
  ⟨3361405,3660269⟩,
  ⟨3361364,3660232⟩,
  ⟨3361323,3660196⟩,
  ⟨3361282,3660159⟩,
  ⟨3361240,3660123⟩,
  ⟨3361199,3660086⟩,
  ⟨3361158,3660050⟩,
  ⟨3361117,3660013⟩,
  ⟨3361076,3659976⟩,
  ⟨3361035,3659940⟩,
  ⟨3360994,3659903⟩,
  ⟨3360952,3659867⟩,
  ⟨3360911,3659830⟩,
  ⟨3360870,3659793⟩,
  ⟨3360829,3659757⟩,
  ⟨3360788,3659720⟩
]

theorem screenA268900Block13984_14016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13984 screenA268900Boundary14016 screenA268900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 13984 screenA268900Rows13984_14016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14016_14048 : List CellEndpoint := [
  ⟨3360747,3659684⟩,
  ⟨3360706,3659647⟩,
  ⟨3360665,3659611⟩,
  ⟨3360624,3659574⟩,
  ⟨3360582,3659537⟩,
  ⟨3360541,3659501⟩,
  ⟨3360500,3659464⟩,
  ⟨3360459,3659428⟩,
  ⟨3360418,3659391⟩,
  ⟨3360377,3659355⟩,
  ⟨3360336,3659318⟩,
  ⟨3360295,3659282⟩,
  ⟨3360254,3659245⟩,
  ⟨3360213,3659209⟩,
  ⟨3360172,3659172⟩,
  ⟨3360130,3659135⟩,
  ⟨3360089,3659099⟩,
  ⟨3360048,3659062⟩,
  ⟨3360007,3659026⟩,
  ⟨3359966,3658989⟩,
  ⟨3359925,3658953⟩,
  ⟨3359884,3658916⟩,
  ⟨3359843,3658880⟩,
  ⟨3359802,3658843⟩,
  ⟨3359761,3658807⟩,
  ⟨3359720,3658770⟩,
  ⟨3359679,3658734⟩,
  ⟨3359638,3658697⟩,
  ⟨3359597,3658661⟩,
  ⟨3359556,3658624⟩,
  ⟨3359515,3658588⟩,
  ⟨3359473,3658551⟩
]

theorem screenA268900Block14016_14048 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14016 screenA268900Boundary14048 screenA268900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14016 screenA268900Rows14016_14048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows14048_14080 : List CellEndpoint := [
  ⟨3359432,3658515⟩,
  ⟨3359391,3658478⟩,
  ⟨3359350,3658442⟩,
  ⟨3359309,3658405⟩,
  ⟨3359268,3658369⟩,
  ⟨3359227,3658332⟩,
  ⟨3359186,3658296⟩,
  ⟨3359145,3658259⟩,
  ⟨3359104,3658223⟩,
  ⟨3359063,3658186⟩,
  ⟨3359022,3658150⟩,
  ⟨3358981,3658113⟩,
  ⟨3358940,3658077⟩,
  ⟨3358899,3658041⟩,
  ⟨3358858,3658004⟩,
  ⟨3358817,3657968⟩,
  ⟨3358776,3657931⟩,
  ⟨3358735,3657895⟩,
  ⟨3358694,3657858⟩,
  ⟨3358653,3657822⟩,
  ⟨3358612,3657785⟩,
  ⟨3358571,3657749⟩,
  ⟨3358530,3657712⟩,
  ⟨3358489,3657676⟩,
  ⟨3358448,3657640⟩,
  ⟨3358407,3657603⟩,
  ⟨3358366,3657567⟩,
  ⟨3358325,3657530⟩,
  ⟨3358284,3657494⟩,
  ⟨3358243,3657457⟩,
  ⟨3358202,3657421⟩,
  ⟨3358161,3657385⟩
]

theorem screenA268900Block14048_14080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14048 screenA268900Boundary14080 screenA268900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 14048 screenA268900Rows14048_14080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows13824_13888 : List CellEndpoint := screenA268900Rows13824_13856++screenA268900Rows13856_13888
theorem screenA268900Block13824_13888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13824 screenA268900Boundary13888 screenA268900Rows13824_13888 :=
  screenA268900Block13824_13856.append screenA268900Block13856_13888

def screenA268900Rows13888_13952 : List CellEndpoint := screenA268900Rows13888_13920++screenA268900Rows13920_13952
theorem screenA268900Block13888_13952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13888 screenA268900Boundary13952 screenA268900Rows13888_13952 :=
  screenA268900Block13888_13920.append screenA268900Block13920_13952

def screenA268900Rows13824_13952 : List CellEndpoint := screenA268900Rows13824_13888++screenA268900Rows13888_13952
theorem screenA268900Block13824_13952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13824 screenA268900Boundary13952 screenA268900Rows13824_13952 :=
  screenA268900Block13824_13888.append screenA268900Block13888_13952

def screenA268900Rows13952_14016 : List CellEndpoint := screenA268900Rows13952_13984++screenA268900Rows13984_14016
theorem screenA268900Block13952_14016 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13952 screenA268900Boundary14016 screenA268900Rows13952_14016 :=
  screenA268900Block13952_13984.append screenA268900Block13984_14016

def screenA268900Rows14016_14080 : List CellEndpoint := screenA268900Rows14016_14048++screenA268900Rows14048_14080
theorem screenA268900Block14016_14080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary14016 screenA268900Boundary14080 screenA268900Rows14016_14080 :=
  screenA268900Block14016_14048.append screenA268900Block14048_14080

def screenA268900Rows13952_14080 : List CellEndpoint := screenA268900Rows13952_14016++screenA268900Rows14016_14080
theorem screenA268900Block13952_14080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13952 screenA268900Boundary14080 screenA268900Rows13952_14080 :=
  screenA268900Block13952_14016.append screenA268900Block14016_14080

def screenA268900Rows13824_14080 : List CellEndpoint := screenA268900Rows13824_13952++screenA268900Rows13952_14080
theorem screenA268900Block13824_14080 : GridCertificateBlock screenA268900Parameters screenA268900Boundary13824 screenA268900Boundary14080 screenA268900Rows13824_14080 :=
  screenA268900Block13824_13952.append screenA268900Block13952_14080

end V8.RealModel.ScreenGrid
