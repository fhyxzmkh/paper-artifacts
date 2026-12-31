import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows09728_09760 : List CellEndpoint := [
  ⟨3783192,4049165⟩,
  ⟨3783140,4049117⟩,
  ⟨3783088,4049069⟩,
  ⟨3783037,4049021⟩,
  ⟨3782985,4048973⟩,
  ⟨3782933,4048924⟩,
  ⟨3782881,4048876⟩,
  ⟨3782830,4048828⟩,
  ⟨3782778,4048780⟩,
  ⟨3782726,4048732⟩,
  ⟨3782675,4048684⟩,
  ⟨3782623,4048636⟩,
  ⟨3782571,4048588⟩,
  ⟨3782520,4048540⟩,
  ⟨3782468,4048492⟩,
  ⟨3782416,4048444⟩,
  ⟨3782365,4048396⟩,
  ⟨3782313,4048348⟩,
  ⟨3782261,4048300⟩,
  ⟨3782210,4048252⟩,
  ⟨3782158,4048203⟩,
  ⟨3782107,4048155⟩,
  ⟨3782055,4048107⟩,
  ⟨3782003,4048059⟩,
  ⟨3781952,4048011⟩,
  ⟨3781900,4047963⟩,
  ⟨3781848,4047915⟩,
  ⟨3781797,4047867⟩,
  ⟨3781745,4047819⟩,
  ⟨3781694,4047771⟩,
  ⟨3781642,4047723⟩,
  ⟨3781590,4047675⟩
]

theorem screenA606900Block09728_09760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09728 screenA606900Boundary09760 screenA606900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9728 screenA606900Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09760_09792 : List CellEndpoint := [
  ⟨3781539,4047627⟩,
  ⟨3781487,4047579⟩,
  ⟨3781436,4047531⟩,
  ⟨3781384,4047484⟩,
  ⟨3781333,4047436⟩,
  ⟨3781281,4047388⟩,
  ⟨3781229,4047340⟩,
  ⟨3781178,4047292⟩,
  ⟨3781126,4047244⟩,
  ⟨3781075,4047196⟩,
  ⟨3781023,4047148⟩,
  ⟨3780972,4047100⟩,
  ⟨3780920,4047052⟩,
  ⟨3780869,4047004⟩,
  ⟨3780817,4046956⟩,
  ⟨3780766,4046908⟩,
  ⟨3780714,4046860⟩,
  ⟨3780663,4046812⟩,
  ⟨3780611,4046765⟩,
  ⟨3780560,4046717⟩,
  ⟨3780508,4046669⟩,
  ⟨3780457,4046621⟩,
  ⟨3780405,4046573⟩,
  ⟨3780354,4046525⟩,
  ⟨3780302,4046477⟩,
  ⟨3780251,4046429⟩,
  ⟨3780199,4046381⟩,
  ⟨3780148,4046334⟩,
  ⟨3780096,4046286⟩,
  ⟨3780045,4046238⟩,
  ⟨3779993,4046190⟩,
  ⟨3779942,4046142⟩
]

theorem screenA606900Block09760_09792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09760 screenA606900Boundary09792 screenA606900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9760 screenA606900Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09792_09824 : List CellEndpoint := [
  ⟨3779891,4046094⟩,
  ⟨3779839,4046047⟩,
  ⟨3779788,4045999⟩,
  ⟨3779736,4045951⟩,
  ⟨3779685,4045903⟩,
  ⟨3779633,4045855⟩,
  ⟨3779582,4045807⟩,
  ⟨3779531,4045760⟩,
  ⟨3779479,4045712⟩,
  ⟨3779428,4045664⟩,
  ⟨3779376,4045616⟩,
  ⟨3779325,4045568⟩,
  ⟨3779274,4045521⟩,
  ⟨3779222,4045473⟩,
  ⟨3779171,4045425⟩,
  ⟨3779119,4045377⟩,
  ⟨3779068,4045330⟩,
  ⟨3779017,4045282⟩,
  ⟨3778965,4045234⟩,
  ⟨3778914,4045186⟩,
  ⟨3778863,4045138⟩,
  ⟨3778811,4045091⟩,
  ⟨3778760,4045043⟩,
  ⟨3778709,4044995⟩,
  ⟨3778657,4044948⟩,
  ⟨3778606,4044900⟩,
  ⟨3778554,4044852⟩,
  ⟨3778503,4044804⟩,
  ⟨3778452,4044757⟩,
  ⟨3778401,4044709⟩,
  ⟨3778349,4044661⟩,
  ⟨3778298,4044613⟩
]

theorem screenA606900Block09792_09824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09792 screenA606900Boundary09824 screenA606900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9792 screenA606900Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09824_09856 : List CellEndpoint := [
  ⟨3778247,4044566⟩,
  ⟨3778195,4044518⟩,
  ⟨3778144,4044470⟩,
  ⟨3778093,4044423⟩,
  ⟨3778041,4044375⟩,
  ⟨3777990,4044327⟩,
  ⟨3777939,4044280⟩,
  ⟨3777888,4044232⟩,
  ⟨3777836,4044184⟩,
  ⟨3777785,4044137⟩,
  ⟨3777734,4044089⟩,
  ⟨3777683,4044041⟩,
  ⟨3777631,4043994⟩,
  ⟨3777580,4043946⟩,
  ⟨3777529,4043898⟩,
  ⟨3777478,4043851⟩,
  ⟨3777426,4043803⟩,
  ⟨3777375,4043756⟩,
  ⟨3777324,4043708⟩,
  ⟨3777273,4043660⟩,
  ⟨3777221,4043613⟩,
  ⟨3777170,4043565⟩,
  ⟨3777119,4043517⟩,
  ⟨3777068,4043470⟩,
  ⟨3777017,4043422⟩,
  ⟨3776965,4043375⟩,
  ⟨3776914,4043327⟩,
  ⟨3776863,4043280⟩,
  ⟨3776812,4043232⟩,
  ⟨3776761,4043184⟩,
  ⟨3776710,4043137⟩,
  ⟨3776658,4043089⟩
]

theorem screenA606900Block09824_09856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09824 screenA606900Boundary09856 screenA606900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9824 screenA606900Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09856_09888 : List CellEndpoint := [
  ⟨3776607,4043042⟩,
  ⟨3776556,4042994⟩,
  ⟨3776505,4042947⟩,
  ⟨3776454,4042899⟩,
  ⟨3776403,4042851⟩,
  ⟨3776351,4042804⟩,
  ⟨3776300,4042756⟩,
  ⟨3776249,4042709⟩,
  ⟨3776198,4042661⟩,
  ⟨3776147,4042614⟩,
  ⟨3776096,4042566⟩,
  ⟨3776045,4042519⟩,
  ⟨3775994,4042471⟩,
  ⟨3775942,4042424⟩,
  ⟨3775891,4042376⟩,
  ⟨3775840,4042329⟩,
  ⟨3775789,4042281⟩,
  ⟨3775738,4042234⟩,
  ⟨3775687,4042186⟩,
  ⟨3775636,4042139⟩,
  ⟨3775585,4042091⟩,
  ⟨3775534,4042044⟩,
  ⟨3775483,4041996⟩,
  ⟨3775432,4041949⟩,
  ⟨3775381,4041901⟩,
  ⟨3775330,4041854⟩,
  ⟨3775278,4041807⟩,
  ⟨3775227,4041759⟩,
  ⟨3775176,4041712⟩,
  ⟨3775125,4041664⟩,
  ⟨3775074,4041617⟩,
  ⟨3775023,4041569⟩
]

theorem screenA606900Block09856_09888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09856 screenA606900Boundary09888 screenA606900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9856 screenA606900Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09888_09920 : List CellEndpoint := [
  ⟨3774972,4041522⟩,
  ⟨3774921,4041475⟩,
  ⟨3774870,4041427⟩,
  ⟨3774819,4041380⟩,
  ⟨3774768,4041332⟩,
  ⟨3774717,4041285⟩,
  ⟨3774666,4041237⟩,
  ⟨3774615,4041190⟩,
  ⟨3774564,4041143⟩,
  ⟨3774513,4041095⟩,
  ⟨3774462,4041048⟩,
  ⟨3774411,4041001⟩,
  ⟨3774360,4040953⟩,
  ⟨3774309,4040906⟩,
  ⟨3774258,4040858⟩,
  ⟨3774207,4040811⟩,
  ⟨3774156,4040764⟩,
  ⟨3774105,4040716⟩,
  ⟨3774054,4040669⟩,
  ⟨3774004,4040622⟩,
  ⟨3773953,4040574⟩,
  ⟨3773902,4040527⟩,
  ⟨3773851,4040480⟩,
  ⟨3773800,4040432⟩,
  ⟨3773749,4040385⟩,
  ⟨3773698,4040338⟩,
  ⟨3773647,4040290⟩,
  ⟨3773596,4040243⟩,
  ⟨3773545,4040196⟩,
  ⟨3773494,4040148⟩,
  ⟨3773443,4040101⟩,
  ⟨3773392,4040054⟩
]

theorem screenA606900Block09888_09920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09888 screenA606900Boundary09920 screenA606900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9888 screenA606900Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09920_09952 : List CellEndpoint := [
  ⟨3773342,4040007⟩,
  ⟨3773291,4039959⟩,
  ⟨3773240,4039912⟩,
  ⟨3773189,4039865⟩,
  ⟨3773138,4039818⟩,
  ⟨3773087,4039770⟩,
  ⟨3773036,4039723⟩,
  ⟨3772985,4039676⟩,
  ⟨3772935,4039628⟩,
  ⟨3772884,4039581⟩,
  ⟨3772833,4039534⟩,
  ⟨3772782,4039487⟩,
  ⟨3772731,4039440⟩,
  ⟨3772680,4039392⟩,
  ⟨3772629,4039345⟩,
  ⟨3772579,4039298⟩,
  ⟨3772528,4039251⟩,
  ⟨3772477,4039203⟩,
  ⟨3772426,4039156⟩,
  ⟨3772375,4039109⟩,
  ⟨3772325,4039062⟩,
  ⟨3772274,4039015⟩,
  ⟨3772223,4038967⟩,
  ⟨3772172,4038920⟩,
  ⟨3772121,4038873⟩,
  ⟨3772071,4038826⟩,
  ⟨3772020,4038779⟩,
  ⟨3771969,4038731⟩,
  ⟨3771918,4038684⟩,
  ⟨3771867,4038637⟩,
  ⟨3771817,4038590⟩,
  ⟨3771766,4038543⟩
]

theorem screenA606900Block09920_09952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09920 screenA606900Boundary09952 screenA606900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9920 screenA606900Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09952_09984 : List CellEndpoint := [
  ⟨3771715,4038496⟩,
  ⟨3771664,4038449⟩,
  ⟨3771614,4038401⟩,
  ⟨3771563,4038354⟩,
  ⟨3771512,4038307⟩,
  ⟨3771461,4038260⟩,
  ⟨3771411,4038213⟩,
  ⟨3771360,4038166⟩,
  ⟨3771309,4038119⟩,
  ⟨3771258,4038072⟩,
  ⟨3771208,4038024⟩,
  ⟨3771157,4037977⟩,
  ⟨3771106,4037930⟩,
  ⟨3771056,4037883⟩,
  ⟨3771005,4037836⟩,
  ⟨3770954,4037789⟩,
  ⟨3770904,4037742⟩,
  ⟨3770853,4037695⟩,
  ⟨3770802,4037648⟩,
  ⟨3770752,4037601⟩,
  ⟨3770701,4037554⟩,
  ⟨3770650,4037506⟩,
  ⟨3770599,4037459⟩,
  ⟨3770549,4037412⟩,
  ⟨3770498,4037365⟩,
  ⟨3770448,4037318⟩,
  ⟨3770397,4037271⟩,
  ⟨3770346,4037224⟩,
  ⟨3770296,4037177⟩,
  ⟨3770245,4037130⟩,
  ⟨3770194,4037083⟩,
  ⟨3770144,4037036⟩
]

theorem screenA606900Block09952_09984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09952 screenA606900Boundary09984 screenA606900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9952 screenA606900Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09984_10016 : List CellEndpoint := [
  ⟨3770093,4036989⟩,
  ⟨3770042,4036942⟩,
  ⟨3769992,4036895⟩,
  ⟨3769941,4036848⟩,
  ⟨3769891,4036801⟩,
  ⟨3769840,4036754⟩,
  ⟨3769789,4036707⟩,
  ⟨3769739,4036660⟩,
  ⟨3769688,4036613⟩,
  ⟨3769638,4036566⟩,
  ⟨3769587,4036519⟩,
  ⟨3769537,4036472⟩,
  ⟨3769486,4036425⟩,
  ⟨3769435,4036378⟩,
  ⟨3769385,4036331⟩,
  ⟨3769334,4036284⟩,
  ⟨3769284,4036237⟩,
  ⟨3769233,4036190⟩,
  ⟨3769183,4036143⟩,
  ⟨3769132,4036097⟩,
  ⟨3769082,4036050⟩,
  ⟨3769031,4036003⟩,
  ⟨3768981,4035956⟩,
  ⟨3768930,4035909⟩,
  ⟨3768879,4035862⟩,
  ⟨3768829,4035815⟩,
  ⟨3768778,4035768⟩,
  ⟨3768728,4035721⟩,
  ⟨3768677,4035674⟩,
  ⟨3768627,4035627⟩,
  ⟨3768576,4035581⟩,
  ⟨3768526,4035534⟩
]

theorem screenA606900Block09984_10016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09984 screenA606900Boundary10016 screenA606900Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 9984 screenA606900Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10016_10048 : List CellEndpoint := [
  ⟨3768476,4035487⟩,
  ⟨3768425,4035440⟩,
  ⟨3768375,4035393⟩,
  ⟨3768324,4035346⟩,
  ⟨3768274,4035299⟩,
  ⟨3768223,4035252⟩,
  ⟨3768173,4035206⟩,
  ⟨3768122,4035159⟩,
  ⟨3768072,4035112⟩,
  ⟨3768021,4035065⟩,
  ⟨3767971,4035018⟩,
  ⟨3767921,4034971⟩,
  ⟨3767870,4034925⟩,
  ⟨3767820,4034878⟩,
  ⟨3767769,4034831⟩,
  ⟨3767719,4034784⟩,
  ⟨3767668,4034737⟩,
  ⟨3767618,4034690⟩,
  ⟨3767568,4034644⟩,
  ⟨3767517,4034597⟩,
  ⟨3767467,4034550⟩,
  ⟨3767416,4034503⟩,
  ⟨3767366,4034456⟩,
  ⟨3767315,4034410⟩,
  ⟨3767265,4034363⟩,
  ⟨3767215,4034316⟩,
  ⟨3767164,4034269⟩,
  ⟨3767114,4034223⟩,
  ⟨3767064,4034176⟩,
  ⟨3767013,4034129⟩,
  ⟨3766963,4034082⟩,
  ⟨3766912,4034036⟩
]

theorem screenA606900Block10016_10048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10016 screenA606900Boundary10048 screenA606900Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10016 screenA606900Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10048_10080 : List CellEndpoint := [
  ⟨3766862,4033989⟩,
  ⟨3766812,4033942⟩,
  ⟨3766761,4033895⟩,
  ⟨3766711,4033849⟩,
  ⟨3766661,4033802⟩,
  ⟨3766610,4033755⟩,
  ⟨3766560,4033708⟩,
  ⟨3766510,4033662⟩,
  ⟨3766459,4033615⟩,
  ⟨3766409,4033568⟩,
  ⟨3766359,4033522⟩,
  ⟨3766308,4033475⟩,
  ⟨3766258,4033428⟩,
  ⟨3766208,4033381⟩,
  ⟨3766157,4033335⟩,
  ⟨3766107,4033288⟩,
  ⟨3766057,4033241⟩,
  ⟨3766007,4033195⟩,
  ⟨3765956,4033148⟩,
  ⟨3765906,4033101⟩,
  ⟨3765856,4033055⟩,
  ⟨3765805,4033008⟩,
  ⟨3765755,4032961⟩,
  ⟨3765705,4032915⟩,
  ⟨3765655,4032868⟩,
  ⟨3765604,4032821⟩,
  ⟨3765554,4032775⟩,
  ⟨3765504,4032728⟩,
  ⟨3765454,4032682⟩,
  ⟨3765403,4032635⟩,
  ⟨3765353,4032588⟩,
  ⟨3765303,4032542⟩
]

theorem screenA606900Block10048_10080 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10048 screenA606900Boundary10080 screenA606900Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10048 screenA606900Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10080_10112 : List CellEndpoint := [
  ⟨3765253,4032495⟩,
  ⟨3765202,4032448⟩,
  ⟨3765152,4032402⟩,
  ⟨3765102,4032355⟩,
  ⟨3765052,4032309⟩,
  ⟨3765002,4032262⟩,
  ⟨3764951,4032215⟩,
  ⟨3764901,4032169⟩,
  ⟨3764851,4032122⟩,
  ⟨3764801,4032076⟩,
  ⟨3764751,4032029⟩,
  ⟨3764700,4031983⟩,
  ⟨3764650,4031936⟩,
  ⟨3764600,4031889⟩,
  ⟨3764550,4031843⟩,
  ⟨3764500,4031796⟩,
  ⟨3764450,4031750⟩,
  ⟨3764399,4031703⟩,
  ⟨3764349,4031657⟩,
  ⟨3764299,4031610⟩,
  ⟨3764249,4031564⟩,
  ⟨3764199,4031517⟩,
  ⟨3764149,4031471⟩,
  ⟨3764099,4031424⟩,
  ⟨3764048,4031378⟩,
  ⟨3763998,4031331⟩,
  ⟨3763948,4031284⟩,
  ⟨3763898,4031238⟩,
  ⟨3763848,4031191⟩,
  ⟨3763798,4031145⟩,
  ⟨3763748,4031099⟩,
  ⟨3763698,4031052⟩
]

theorem screenA606900Block10080_10112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10080 screenA606900Boundary10112 screenA606900Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10080 screenA606900Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10112_10144 : List CellEndpoint := [
  ⟨3763648,4031006⟩,
  ⟨3763598,4030959⟩,
  ⟨3763547,4030913⟩,
  ⟨3763497,4030866⟩,
  ⟨3763447,4030820⟩,
  ⟨3763397,4030773⟩,
  ⟨3763347,4030727⟩,
  ⟨3763297,4030680⟩,
  ⟨3763247,4030634⟩,
  ⟨3763197,4030587⟩,
  ⟨3763147,4030541⟩,
  ⟨3763097,4030494⟩,
  ⟨3763047,4030448⟩,
  ⟨3762997,4030402⟩,
  ⟨3762947,4030355⟩,
  ⟨3762897,4030309⟩,
  ⟨3762847,4030262⟩,
  ⟨3762797,4030216⟩,
  ⟨3762747,4030170⟩,
  ⟨3762697,4030123⟩,
  ⟨3762647,4030077⟩,
  ⟨3762597,4030030⟩,
  ⟨3762547,4029984⟩,
  ⟨3762497,4029938⟩,
  ⟨3762447,4029891⟩,
  ⟨3762397,4029845⟩,
  ⟨3762347,4029798⟩,
  ⟨3762297,4029752⟩,
  ⟨3762247,4029706⟩,
  ⟨3762197,4029659⟩,
  ⟨3762147,4029613⟩,
  ⟨3762097,4029567⟩
]

theorem screenA606900Block10112_10144 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10112 screenA606900Boundary10144 screenA606900Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10112 screenA606900Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10144_10176 : List CellEndpoint := [
  ⟨3762047,4029520⟩,
  ⟨3761997,4029474⟩,
  ⟨3761947,4029428⟩,
  ⟨3761897,4029381⟩,
  ⟨3761847,4029335⟩,
  ⟨3761797,4029289⟩,
  ⟨3761747,4029242⟩,
  ⟨3761697,4029196⟩,
  ⟨3761647,4029150⟩,
  ⟨3761598,4029103⟩,
  ⟨3761548,4029057⟩,
  ⟨3761498,4029011⟩,
  ⟨3761448,4028964⟩,
  ⟨3761398,4028918⟩,
  ⟨3761348,4028872⟩,
  ⟨3761298,4028825⟩,
  ⟨3761248,4028779⟩,
  ⟨3761198,4028733⟩,
  ⟨3761148,4028687⟩,
  ⟨3761099,4028640⟩,
  ⟨3761049,4028594⟩,
  ⟨3760999,4028548⟩,
  ⟨3760949,4028502⟩,
  ⟨3760899,4028455⟩,
  ⟨3760849,4028409⟩,
  ⟨3760799,4028363⟩,
  ⟨3760749,4028317⟩,
  ⟨3760700,4028270⟩,
  ⟨3760650,4028224⟩,
  ⟨3760600,4028178⟩,
  ⟨3760550,4028132⟩,
  ⟨3760500,4028085⟩
]

theorem screenA606900Block10144_10176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10144 screenA606900Boundary10176 screenA606900Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10144 screenA606900Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10176_10208 : List CellEndpoint := [
  ⟨3760450,4028039⟩,
  ⟨3760400,4027993⟩,
  ⟨3760351,4027947⟩,
  ⟨3760301,4027900⟩,
  ⟨3760251,4027854⟩,
  ⟨3760201,4027808⟩,
  ⟨3760151,4027762⟩,
  ⟨3760102,4027716⟩,
  ⟨3760052,4027670⟩,
  ⟨3760002,4027623⟩,
  ⟨3759952,4027577⟩,
  ⟨3759902,4027531⟩,
  ⟨3759853,4027485⟩,
  ⟨3759803,4027439⟩,
  ⟨3759753,4027392⟩,
  ⟨3759703,4027346⟩,
  ⟨3759653,4027300⟩,
  ⟨3759604,4027254⟩,
  ⟨3759554,4027208⟩,
  ⟨3759504,4027162⟩,
  ⟨3759454,4027116⟩,
  ⟨3759405,4027069⟩,
  ⟨3759355,4027023⟩,
  ⟨3759305,4026977⟩,
  ⟨3759255,4026931⟩,
  ⟨3759206,4026885⟩,
  ⟨3759156,4026839⟩,
  ⟨3759106,4026793⟩,
  ⟨3759056,4026747⟩,
  ⟨3759007,4026700⟩,
  ⟨3758957,4026654⟩,
  ⟨3758907,4026608⟩
]

theorem screenA606900Block10176_10208 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10176 screenA606900Boundary10208 screenA606900Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10176 screenA606900Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows10208_10240 : List CellEndpoint := [
  ⟨3758858,4026562⟩,
  ⟨3758808,4026516⟩,
  ⟨3758758,4026470⟩,
  ⟨3758708,4026424⟩,
  ⟨3758659,4026378⟩,
  ⟨3758609,4026332⟩,
  ⟨3758559,4026286⟩,
  ⟨3758510,4026240⟩,
  ⟨3758460,4026194⟩,
  ⟨3758410,4026148⟩,
  ⟨3758361,4026101⟩,
  ⟨3758311,4026055⟩,
  ⟨3758261,4026009⟩,
  ⟨3758212,4025963⟩,
  ⟨3758162,4025917⟩,
  ⟨3758112,4025871⟩,
  ⟨3758063,4025825⟩,
  ⟨3758013,4025779⟩,
  ⟨3757963,4025733⟩,
  ⟨3757914,4025687⟩,
  ⟨3757864,4025641⟩,
  ⟨3757815,4025595⟩,
  ⟨3757765,4025549⟩,
  ⟨3757715,4025503⟩,
  ⟨3757666,4025457⟩,
  ⟨3757616,4025411⟩,
  ⟨3757567,4025365⟩,
  ⟨3757517,4025319⟩,
  ⟨3757467,4025273⟩,
  ⟨3757418,4025227⟩,
  ⟨3757368,4025181⟩,
  ⟨3757319,4025135⟩
]

theorem screenA606900Block10208_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10208 screenA606900Boundary10240 screenA606900Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 10208 screenA606900Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows09728_09792 : List CellEndpoint := screenA606900Rows09728_09760++screenA606900Rows09760_09792
theorem screenA606900Block09728_09792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09728 screenA606900Boundary09792 screenA606900Rows09728_09792 :=
  screenA606900Block09728_09760.append screenA606900Block09760_09792

def screenA606900Rows09792_09856 : List CellEndpoint := screenA606900Rows09792_09824++screenA606900Rows09824_09856
theorem screenA606900Block09792_09856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09792 screenA606900Boundary09856 screenA606900Rows09792_09856 :=
  screenA606900Block09792_09824.append screenA606900Block09824_09856

def screenA606900Rows09728_09856 : List CellEndpoint := screenA606900Rows09728_09792++screenA606900Rows09792_09856
theorem screenA606900Block09728_09856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09728 screenA606900Boundary09856 screenA606900Rows09728_09856 :=
  screenA606900Block09728_09792.append screenA606900Block09792_09856

def screenA606900Rows09856_09920 : List CellEndpoint := screenA606900Rows09856_09888++screenA606900Rows09888_09920
theorem screenA606900Block09856_09920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09856 screenA606900Boundary09920 screenA606900Rows09856_09920 :=
  screenA606900Block09856_09888.append screenA606900Block09888_09920

def screenA606900Rows09920_09984 : List CellEndpoint := screenA606900Rows09920_09952++screenA606900Rows09952_09984
theorem screenA606900Block09920_09984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09920 screenA606900Boundary09984 screenA606900Rows09920_09984 :=
  screenA606900Block09920_09952.append screenA606900Block09952_09984

def screenA606900Rows09856_09984 : List CellEndpoint := screenA606900Rows09856_09920++screenA606900Rows09920_09984
theorem screenA606900Block09856_09984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09856 screenA606900Boundary09984 screenA606900Rows09856_09984 :=
  screenA606900Block09856_09920.append screenA606900Block09920_09984

def screenA606900Rows09728_09984 : List CellEndpoint := screenA606900Rows09728_09856++screenA606900Rows09856_09984
theorem screenA606900Block09728_09984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09728 screenA606900Boundary09984 screenA606900Rows09728_09984 :=
  screenA606900Block09728_09856.append screenA606900Block09856_09984

def screenA606900Rows09984_10048 : List CellEndpoint := screenA606900Rows09984_10016++screenA606900Rows10016_10048
theorem screenA606900Block09984_10048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09984 screenA606900Boundary10048 screenA606900Rows09984_10048 :=
  screenA606900Block09984_10016.append screenA606900Block10016_10048

def screenA606900Rows10048_10112 : List CellEndpoint := screenA606900Rows10048_10080++screenA606900Rows10080_10112
theorem screenA606900Block10048_10112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10048 screenA606900Boundary10112 screenA606900Rows10048_10112 :=
  screenA606900Block10048_10080.append screenA606900Block10080_10112

def screenA606900Rows09984_10112 : List CellEndpoint := screenA606900Rows09984_10048++screenA606900Rows10048_10112
theorem screenA606900Block09984_10112 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09984 screenA606900Boundary10112 screenA606900Rows09984_10112 :=
  screenA606900Block09984_10048.append screenA606900Block10048_10112

def screenA606900Rows10112_10176 : List CellEndpoint := screenA606900Rows10112_10144++screenA606900Rows10144_10176
theorem screenA606900Block10112_10176 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10112 screenA606900Boundary10176 screenA606900Rows10112_10176 :=
  screenA606900Block10112_10144.append screenA606900Block10144_10176

def screenA606900Rows10176_10240 : List CellEndpoint := screenA606900Rows10176_10208++screenA606900Rows10208_10240
theorem screenA606900Block10176_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10176 screenA606900Boundary10240 screenA606900Rows10176_10240 :=
  screenA606900Block10176_10208.append screenA606900Block10208_10240

def screenA606900Rows10112_10240 : List CellEndpoint := screenA606900Rows10112_10176++screenA606900Rows10176_10240
theorem screenA606900Block10112_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary10112 screenA606900Boundary10240 screenA606900Rows10112_10240 :=
  screenA606900Block10112_10176.append screenA606900Block10176_10240

def screenA606900Rows09984_10240 : List CellEndpoint := screenA606900Rows09984_10112++screenA606900Rows10112_10240
theorem screenA606900Block09984_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09984 screenA606900Boundary10240 screenA606900Rows09984_10240 :=
  screenA606900Block09984_10112.append screenA606900Block10112_10240

def screenA606900Rows09728_10240 : List CellEndpoint := screenA606900Rows09728_09984++screenA606900Rows09984_10240
theorem screenA606900Block09728_10240 : GridCertificateBlock screenA606900Parameters screenA606900Boundary09728 screenA606900Boundary10240 screenA606900Rows09728_10240 :=
  screenA606900Block09728_09984.append screenA606900Block09984_10240

end V8.RealModel.ScreenGrid
