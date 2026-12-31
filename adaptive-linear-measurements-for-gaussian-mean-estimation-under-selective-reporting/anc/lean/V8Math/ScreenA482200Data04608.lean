import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows04608_04640 : List CellEndpoint := [
  ⟨4084814,4333176⟩,
  ⟨4084713,4333081⟩,
  ⟨4084612,4332985⟩,
  ⟨4084512,4332890⟩,
  ⟨4084411,4332794⟩,
  ⟨4084310,4332699⟩,
  ⟨4084210,4332604⟩,
  ⟨4084109,4332508⟩,
  ⟨4084008,4332413⟩,
  ⟨4083908,4332317⟩,
  ⟨4083807,4332222⟩,
  ⟨4083707,4332127⟩,
  ⟨4083606,4332032⟩,
  ⟨4083506,4331936⟩,
  ⟨4083405,4331841⟩,
  ⟨4083305,4331746⟩,
  ⟨4083204,4331651⟩,
  ⟨4083104,4331555⟩,
  ⟨4083003,4331460⟩,
  ⟨4082903,4331365⟩,
  ⟨4082802,4331270⟩,
  ⟨4082702,4331175⟩,
  ⟨4082602,4331080⟩,
  ⟨4082501,4330985⟩,
  ⟨4082401,4330889⟩,
  ⟨4082301,4330794⟩,
  ⟨4082201,4330699⟩,
  ⟨4082100,4330604⟩,
  ⟨4082000,4330509⟩,
  ⟨4081900,4330414⟩,
  ⟨4081800,4330319⟩,
  ⟨4081699,4330224⟩
]

theorem screenA482200Block04608_04640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04608 screenA482200Boundary04640 screenA482200Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4608 screenA482200Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04640_04672 : List CellEndpoint := [
  ⟨4081599,4330130⟩,
  ⟨4081499,4330035⟩,
  ⟨4081399,4329940⟩,
  ⟨4081299,4329845⟩,
  ⟨4081199,4329750⟩,
  ⟨4081099,4329655⟩,
  ⟨4080999,4329560⟩,
  ⟨4080899,4329466⟩,
  ⟨4080799,4329371⟩,
  ⟨4080699,4329276⟩,
  ⟨4080599,4329181⟩,
  ⟨4080499,4329087⟩,
  ⟨4080399,4328992⟩,
  ⟨4080299,4328897⟩,
  ⟨4080199,4328803⟩,
  ⟨4080099,4328708⟩,
  ⟨4080000,4328613⟩,
  ⟨4079900,4328519⟩,
  ⟨4079800,4328424⟩,
  ⟨4079700,4328329⟩,
  ⟨4079600,4328235⟩,
  ⟨4079501,4328140⟩,
  ⟨4079401,4328046⟩,
  ⟨4079301,4327951⟩,
  ⟨4079201,4327857⟩,
  ⟨4079102,4327762⟩,
  ⟨4079002,4327668⟩,
  ⟨4078903,4327574⟩,
  ⟨4078803,4327479⟩,
  ⟨4078703,4327385⟩,
  ⟨4078604,4327290⟩,
  ⟨4078504,4327196⟩
]

theorem screenA482200Block04640_04672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04640 screenA482200Boundary04672 screenA482200Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4640 screenA482200Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04672_04704 : List CellEndpoint := [
  ⟨4078405,4327102⟩,
  ⟨4078305,4327007⟩,
  ⟨4078206,4326913⟩,
  ⟨4078106,4326819⟩,
  ⟨4078007,4326725⟩,
  ⟨4077907,4326630⟩,
  ⟨4077808,4326536⟩,
  ⟨4077708,4326442⟩,
  ⟨4077609,4326348⟩,
  ⟨4077510,4326253⟩,
  ⟨4077410,4326159⟩,
  ⟨4077311,4326065⟩,
  ⟨4077212,4325971⟩,
  ⟨4077112,4325877⟩,
  ⟨4077013,4325783⟩,
  ⟨4076914,4325689⟩,
  ⟨4076815,4325595⟩,
  ⟨4076715,4325501⟩,
  ⟨4076616,4325407⟩,
  ⟨4076517,4325313⟩,
  ⟨4076418,4325219⟩,
  ⟨4076319,4325125⟩,
  ⟨4076220,4325031⟩,
  ⟨4076121,4324937⟩,
  ⟨4076021,4324843⟩,
  ⟨4075922,4324749⟩,
  ⟨4075823,4324655⟩,
  ⟨4075724,4324562⟩,
  ⟨4075625,4324468⟩,
  ⟨4075526,4324374⟩,
  ⟨4075427,4324280⟩,
  ⟨4075328,4324186⟩
]

theorem screenA482200Block04672_04704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04672 screenA482200Boundary04704 screenA482200Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4672 screenA482200Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04704_04736 : List CellEndpoint := [
  ⟨4075229,4324093⟩,
  ⟨4075131,4323999⟩,
  ⟨4075032,4323905⟩,
  ⟨4074933,4323811⟩,
  ⟨4074834,4323718⟩,
  ⟨4074735,4323624⟩,
  ⟨4074636,4323530⟩,
  ⟨4074538,4323437⟩,
  ⟨4074439,4323343⟩,
  ⟨4074340,4323250⟩,
  ⟨4074241,4323156⟩,
  ⟨4074143,4323062⟩,
  ⟨4074044,4322969⟩,
  ⟨4073945,4322875⟩,
  ⟨4073846,4322782⟩,
  ⟨4073748,4322688⟩,
  ⟨4073649,4322595⟩,
  ⟨4073551,4322502⟩,
  ⟨4073452,4322408⟩,
  ⟨4073353,4322315⟩,
  ⟨4073255,4322221⟩,
  ⟨4073156,4322128⟩,
  ⟨4073058,4322035⟩,
  ⟨4072959,4321941⟩,
  ⟨4072861,4321848⟩,
  ⟨4072762,4321755⟩,
  ⟨4072664,4321661⟩,
  ⟨4072565,4321568⟩,
  ⟨4072467,4321475⟩,
  ⟨4072369,4321382⟩,
  ⟨4072270,4321288⟩,
  ⟨4072172,4321195⟩
]

theorem screenA482200Block04704_04736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04704 screenA482200Boundary04736 screenA482200Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4704 screenA482200Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04736_04768 : List CellEndpoint := [
  ⟨4072074,4321102⟩,
  ⟨4071975,4321009⟩,
  ⟨4071877,4320916⟩,
  ⟨4071779,4320823⟩,
  ⟨4071681,4320729⟩,
  ⟨4071582,4320636⟩,
  ⟨4071484,4320543⟩,
  ⟨4071386,4320450⟩,
  ⟨4071288,4320357⟩,
  ⟨4071190,4320264⟩,
  ⟨4071091,4320171⟩,
  ⟨4070993,4320078⟩,
  ⟨4070895,4319985⟩,
  ⟨4070797,4319892⟩,
  ⟨4070699,4319799⟩,
  ⟨4070601,4319706⟩,
  ⟨4070503,4319614⟩,
  ⟨4070405,4319521⟩,
  ⟨4070307,4319428⟩,
  ⟨4070209,4319335⟩,
  ⟨4070111,4319242⟩,
  ⟨4070013,4319149⟩,
  ⟨4069915,4319057⟩,
  ⟨4069817,4318964⟩,
  ⟨4069719,4318871⟩,
  ⟨4069621,4318778⟩,
  ⟨4069524,4318686⟩,
  ⟨4069426,4318593⟩,
  ⟨4069328,4318500⟩,
  ⟨4069230,4318408⟩,
  ⟨4069132,4318315⟩,
  ⟨4069035,4318222⟩
]

theorem screenA482200Block04736_04768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04736 screenA482200Boundary04768 screenA482200Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4736 screenA482200Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04768_04800 : List CellEndpoint := [
  ⟨4068937,4318130⟩,
  ⟨4068839,4318037⟩,
  ⟨4068741,4317945⟩,
  ⟨4068644,4317852⟩,
  ⟨4068546,4317759⟩,
  ⟨4068448,4317667⟩,
  ⟨4068351,4317574⟩,
  ⟨4068253,4317482⟩,
  ⟨4068156,4317389⟩,
  ⟨4068058,4317297⟩,
  ⟨4067960,4317205⟩,
  ⟨4067863,4317112⟩,
  ⟨4067765,4317020⟩,
  ⟨4067668,4316927⟩,
  ⟨4067570,4316835⟩,
  ⟨4067473,4316743⟩,
  ⟨4067375,4316650⟩,
  ⟨4067278,4316558⟩,
  ⟨4067181,4316466⟩,
  ⟨4067083,4316373⟩,
  ⟨4066986,4316281⟩,
  ⟨4066889,4316189⟩,
  ⟨4066791,4316097⟩,
  ⟨4066694,4316004⟩,
  ⟨4066597,4315912⟩,
  ⟨4066499,4315820⟩,
  ⟨4066402,4315728⟩,
  ⟨4066305,4315636⟩,
  ⟨4066208,4315544⟩,
  ⟨4066110,4315452⟩,
  ⟨4066013,4315360⟩,
  ⟨4065916,4315267⟩
]

theorem screenA482200Block04768_04800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04768 screenA482200Boundary04800 screenA482200Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4768 screenA482200Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04800_04832 : List CellEndpoint := [
  ⟨4065819,4315175⟩,
  ⟨4065722,4315083⟩,
  ⟨4065625,4314991⟩,
  ⟨4065527,4314899⟩,
  ⟨4065430,4314807⟩,
  ⟨4065333,4314715⟩,
  ⟨4065236,4314623⟩,
  ⟨4065139,4314532⟩,
  ⟨4065042,4314440⟩,
  ⟨4064945,4314348⟩,
  ⟨4064848,4314256⟩,
  ⟨4064751,4314164⟩,
  ⟨4064654,4314072⟩,
  ⟨4064557,4313980⟩,
  ⟨4064461,4313889⟩,
  ⟨4064364,4313797⟩,
  ⟨4064267,4313705⟩,
  ⟨4064170,4313613⟩,
  ⟨4064073,4313521⟩,
  ⟨4063976,4313430⟩,
  ⟨4063880,4313338⟩,
  ⟨4063783,4313246⟩,
  ⟨4063686,4313155⟩,
  ⟨4063589,4313063⟩,
  ⟨4063493,4312971⟩,
  ⟨4063396,4312880⟩,
  ⟨4063299,4312788⟩,
  ⟨4063202,4312697⟩,
  ⟨4063106,4312605⟩,
  ⟨4063009,4312513⟩,
  ⟨4062913,4312422⟩,
  ⟨4062816,4312330⟩
]

theorem screenA482200Block04800_04832 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04800 screenA482200Boundary04832 screenA482200Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4800 screenA482200Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04832_04864 : List CellEndpoint := [
  ⟨4062719,4312239⟩,
  ⟨4062623,4312147⟩,
  ⟨4062526,4312056⟩,
  ⟨4062430,4311965⟩,
  ⟨4062333,4311873⟩,
  ⟨4062237,4311782⟩,
  ⟨4062140,4311690⟩,
  ⟨4062044,4311599⟩,
  ⟨4061947,4311508⟩,
  ⟨4061851,4311416⟩,
  ⟨4061755,4311325⟩,
  ⟨4061658,4311234⟩,
  ⟨4061562,4311142⟩,
  ⟨4061465,4311051⟩,
  ⟨4061369,4310960⟩,
  ⟨4061273,4310868⟩,
  ⟨4061177,4310777⟩,
  ⟨4061080,4310686⟩,
  ⟨4060984,4310595⟩,
  ⟨4060888,4310504⟩,
  ⟨4060792,4310413⟩,
  ⟨4060695,4310321⟩,
  ⟨4060599,4310230⟩,
  ⟨4060503,4310139⟩,
  ⟨4060407,4310048⟩,
  ⟨4060311,4309957⟩,
  ⟨4060215,4309866⟩,
  ⟨4060118,4309775⟩,
  ⟨4060022,4309684⟩,
  ⟨4059926,4309593⟩,
  ⟨4059830,4309502⟩,
  ⟨4059734,4309411⟩
]

theorem screenA482200Block04832_04864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04832 screenA482200Boundary04864 screenA482200Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4832 screenA482200Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04864_04896 : List CellEndpoint := [
  ⟨4059638,4309320⟩,
  ⟨4059542,4309229⟩,
  ⟨4059446,4309138⟩,
  ⟨4059350,4309047⟩,
  ⟨4059254,4308956⟩,
  ⟨4059158,4308865⟩,
  ⟨4059063,4308775⟩,
  ⟨4058967,4308684⟩,
  ⟨4058871,4308593⟩,
  ⟨4058775,4308502⟩,
  ⟨4058679,4308411⟩,
  ⟨4058583,4308321⟩,
  ⟨4058487,4308230⟩,
  ⟨4058392,4308139⟩,
  ⟨4058296,4308048⟩,
  ⟨4058200,4307958⟩,
  ⟨4058104,4307867⟩,
  ⟨4058009,4307776⟩,
  ⟨4057913,4307686⟩,
  ⟨4057817,4307595⟩,
  ⟨4057722,4307505⟩,
  ⟨4057626,4307414⟩,
  ⟨4057530,4307323⟩,
  ⟨4057435,4307233⟩,
  ⟨4057339,4307142⟩,
  ⟨4057244,4307052⟩,
  ⟨4057148,4306961⟩,
  ⟨4057053,4306871⟩,
  ⟨4056957,4306780⟩,
  ⟨4056862,4306690⟩,
  ⟨4056766,4306599⟩,
  ⟨4056671,4306509⟩
]

theorem screenA482200Block04864_04896 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04864 screenA482200Boundary04896 screenA482200Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4864 screenA482200Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04896_04928 : List CellEndpoint := [
  ⟨4056575,4306418⟩,
  ⟨4056480,4306328⟩,
  ⟨4056384,4306238⟩,
  ⟨4056289,4306147⟩,
  ⟨4056194,4306057⟩,
  ⟨4056098,4305967⟩,
  ⟨4056003,4305876⟩,
  ⟨4055908,4305786⟩,
  ⟨4055812,4305696⟩,
  ⟨4055717,4305605⟩,
  ⟨4055622,4305515⟩,
  ⟨4055526,4305425⟩,
  ⟨4055431,4305335⟩,
  ⟨4055336,4305245⟩,
  ⟨4055241,4305154⟩,
  ⟨4055146,4305064⟩,
  ⟨4055050,4304974⟩,
  ⟨4054955,4304884⟩,
  ⟨4054860,4304794⟩,
  ⟨4054765,4304704⟩,
  ⟨4054670,4304614⟩,
  ⟨4054575,4304524⟩,
  ⟨4054480,4304434⟩,
  ⟨4054385,4304344⟩,
  ⟨4054290,4304254⟩,
  ⟨4054195,4304164⟩,
  ⟨4054100,4304074⟩,
  ⟨4054005,4303984⟩,
  ⟨4053910,4303894⟩,
  ⟨4053815,4303804⟩,
  ⟨4053720,4303714⟩,
  ⟨4053625,4303624⟩
]

theorem screenA482200Block04896_04928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04896 screenA482200Boundary04928 screenA482200Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4896 screenA482200Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04928_04960 : List CellEndpoint := [
  ⟨4053530,4303534⟩,
  ⟨4053435,4303444⟩,
  ⟨4053340,4303354⟩,
  ⟨4053245,4303264⟩,
  ⟨4053151,4303175⟩,
  ⟨4053056,4303085⟩,
  ⟨4052961,4302995⟩,
  ⟨4052866,4302905⟩,
  ⟨4052771,4302816⟩,
  ⟨4052677,4302726⟩,
  ⟨4052582,4302636⟩,
  ⟨4052487,4302546⟩,
  ⟨4052393,4302457⟩,
  ⟨4052298,4302367⟩,
  ⟨4052203,4302277⟩,
  ⟨4052109,4302188⟩,
  ⟨4052014,4302098⟩,
  ⟨4051919,4302009⟩,
  ⟨4051825,4301919⟩,
  ⟨4051730,4301829⟩,
  ⟨4051636,4301740⟩,
  ⟨4051541,4301650⟩,
  ⟨4051447,4301561⟩,
  ⟨4051352,4301471⟩,
  ⟨4051258,4301382⟩,
  ⟨4051163,4301292⟩,
  ⟨4051069,4301203⟩,
  ⟨4050974,4301113⟩,
  ⟨4050880,4301024⟩,
  ⟨4050786,4300935⟩,
  ⟨4050691,4300845⟩,
  ⟨4050597,4300756⟩
]

theorem screenA482200Block04928_04960 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04928 screenA482200Boundary04960 screenA482200Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4928 screenA482200Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04960_04992 : List CellEndpoint := [
  ⟨4050502,4300666⟩,
  ⟨4050408,4300577⟩,
  ⟨4050314,4300488⟩,
  ⟨4050220,4300399⟩,
  ⟨4050125,4300309⟩,
  ⟨4050031,4300220⟩,
  ⟨4049937,4300131⟩,
  ⟨4049843,4300041⟩,
  ⟨4049748,4299952⟩,
  ⟨4049654,4299863⟩,
  ⟨4049560,4299774⟩,
  ⟨4049466,4299685⟩,
  ⟨4049372,4299595⟩,
  ⟨4049278,4299506⟩,
  ⟨4049183,4299417⟩,
  ⟨4049089,4299328⟩,
  ⟨4048995,4299239⟩,
  ⟨4048901,4299150⟩,
  ⟨4048807,4299061⟩,
  ⟨4048713,4298972⟩,
  ⟨4048619,4298883⟩,
  ⟨4048525,4298794⟩,
  ⟨4048431,4298705⟩,
  ⟨4048337,4298616⟩,
  ⟨4048243,4298527⟩,
  ⟨4048149,4298438⟩,
  ⟨4048055,4298349⟩,
  ⟨4047962,4298260⟩,
  ⟨4047868,4298171⟩,
  ⟨4047774,4298082⟩,
  ⟨4047680,4297993⟩,
  ⟨4047586,4297905⟩
]

theorem screenA482200Block04960_04992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04960 screenA482200Boundary04992 screenA482200Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4960 screenA482200Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04992_05024 : List CellEndpoint := [
  ⟨4047492,4297816⟩,
  ⟨4047399,4297727⟩,
  ⟨4047305,4297638⟩,
  ⟨4047211,4297549⟩,
  ⟨4047117,4297461⟩,
  ⟨4047024,4297372⟩,
  ⟨4046930,4297283⟩,
  ⟨4046836,4297194⟩,
  ⟨4046743,4297106⟩,
  ⟨4046649,4297017⟩,
  ⟨4046555,4296928⟩,
  ⟨4046462,4296840⟩,
  ⟨4046368,4296751⟩,
  ⟨4046274,4296662⟩,
  ⟨4046181,4296574⟩,
  ⟨4046087,4296485⟩,
  ⟨4045994,4296396⟩,
  ⟨4045900,4296308⟩,
  ⟨4045807,4296219⟩,
  ⟨4045713,4296131⟩,
  ⟨4045620,4296042⟩,
  ⟨4045526,4295954⟩,
  ⟨4045433,4295865⟩,
  ⟨4045339,4295777⟩,
  ⟨4045246,4295688⟩,
  ⟨4045153,4295600⟩,
  ⟨4045059,4295512⟩,
  ⟨4044966,4295423⟩,
  ⟨4044873,4295335⟩,
  ⟨4044779,4295246⟩,
  ⟨4044686,4295158⟩,
  ⟨4044593,4295070⟩
]

theorem screenA482200Block04992_05024 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04992 screenA482200Boundary05024 screenA482200Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 4992 screenA482200Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05024_05056 : List CellEndpoint := [
  ⟨4044499,4294981⟩,
  ⟨4044406,4294893⟩,
  ⟨4044313,4294805⟩,
  ⟨4044220,4294717⟩,
  ⟨4044127,4294628⟩,
  ⟨4044033,4294540⟩,
  ⟨4043940,4294452⟩,
  ⟨4043847,4294364⟩,
  ⟨4043754,4294275⟩,
  ⟨4043661,4294187⟩,
  ⟨4043568,4294099⟩,
  ⟨4043475,4294011⟩,
  ⟨4043382,4293923⟩,
  ⟨4043288,4293835⟩,
  ⟨4043195,4293747⟩,
  ⟨4043102,4293658⟩,
  ⟨4043009,4293570⟩,
  ⟨4042916,4293482⟩,
  ⟨4042823,4293394⟩,
  ⟨4042730,4293306⟩,
  ⟨4042638,4293218⟩,
  ⟨4042545,4293130⟩,
  ⟨4042452,4293042⟩,
  ⟨4042359,4292954⟩,
  ⟨4042266,4292866⟩,
  ⟨4042173,4292778⟩,
  ⟨4042080,4292691⟩,
  ⟨4041987,4292603⟩,
  ⟨4041895,4292515⟩,
  ⟨4041802,4292427⟩,
  ⟨4041709,4292339⟩,
  ⟨4041616,4292251⟩
]

theorem screenA482200Block05024_05056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05024 screenA482200Boundary05056 screenA482200Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5024 screenA482200Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05056_05088 : List CellEndpoint := [
  ⟨4041524,4292163⟩,
  ⟨4041431,4292076⟩,
  ⟨4041338,4291988⟩,
  ⟨4041245,4291900⟩,
  ⟨4041153,4291812⟩,
  ⟨4041060,4291725⟩,
  ⟨4040967,4291637⟩,
  ⟨4040875,4291549⟩,
  ⟨4040782,4291461⟩,
  ⟨4040690,4291374⟩,
  ⟨4040597,4291286⟩,
  ⟨4040504,4291198⟩,
  ⟨4040412,4291111⟩,
  ⟨4040319,4291023⟩,
  ⟨4040227,4290936⟩,
  ⟨4040134,4290848⟩,
  ⟨4040042,4290760⟩,
  ⟨4039949,4290673⟩,
  ⟨4039857,4290585⟩,
  ⟨4039765,4290498⟩,
  ⟨4039672,4290410⟩,
  ⟨4039580,4290323⟩,
  ⟨4039487,4290235⟩,
  ⟨4039395,4290148⟩,
  ⟨4039303,4290060⟩,
  ⟨4039210,4289973⟩,
  ⟨4039118,4289886⟩,
  ⟨4039026,4289798⟩,
  ⟨4038933,4289711⟩,
  ⟨4038841,4289624⟩,
  ⟨4038749,4289536⟩,
  ⟨4038657,4289449⟩
]

theorem screenA482200Block05056_05088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05056 screenA482200Boundary05088 screenA482200Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5056 screenA482200Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05088_05120 : List CellEndpoint := [
  ⟨4038564,4289362⟩,
  ⟨4038472,4289274⟩,
  ⟨4038380,4289187⟩,
  ⟨4038288,4289100⟩,
  ⟨4038196,4289012⟩,
  ⟨4038104,4288925⟩,
  ⟨4038011,4288838⟩,
  ⟨4037919,4288751⟩,
  ⟨4037827,4288664⟩,
  ⟨4037735,4288576⟩,
  ⟨4037643,4288489⟩,
  ⟨4037551,4288402⟩,
  ⟨4037459,4288315⟩,
  ⟨4037367,4288228⟩,
  ⟨4037275,4288141⟩,
  ⟨4037183,4288054⟩,
  ⟨4037091,4287967⟩,
  ⟨4036999,4287880⟩,
  ⟨4036907,4287792⟩,
  ⟨4036815,4287705⟩,
  ⟨4036723,4287618⟩,
  ⟨4036632,4287531⟩,
  ⟨4036540,4287444⟩,
  ⟨4036448,4287358⟩,
  ⟨4036356,4287271⟩,
  ⟨4036264,4287184⟩,
  ⟨4036172,4287097⟩,
  ⟨4036081,4287010⟩,
  ⟨4035989,4286923⟩,
  ⟨4035897,4286836⟩,
  ⟨4035805,4286749⟩,
  ⟨4035714,4286662⟩
]

theorem screenA482200Block05088_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05088 screenA482200Boundary05120 screenA482200Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5088 screenA482200Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows04608_04672 : List CellEndpoint := screenA482200Rows04608_04640++screenA482200Rows04640_04672
theorem screenA482200Block04608_04672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04608 screenA482200Boundary04672 screenA482200Rows04608_04672 :=
  screenA482200Block04608_04640.append screenA482200Block04640_04672

def screenA482200Rows04672_04736 : List CellEndpoint := screenA482200Rows04672_04704++screenA482200Rows04704_04736
theorem screenA482200Block04672_04736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04672 screenA482200Boundary04736 screenA482200Rows04672_04736 :=
  screenA482200Block04672_04704.append screenA482200Block04704_04736

def screenA482200Rows04608_04736 : List CellEndpoint := screenA482200Rows04608_04672++screenA482200Rows04672_04736
theorem screenA482200Block04608_04736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04608 screenA482200Boundary04736 screenA482200Rows04608_04736 :=
  screenA482200Block04608_04672.append screenA482200Block04672_04736

def screenA482200Rows04736_04800 : List CellEndpoint := screenA482200Rows04736_04768++screenA482200Rows04768_04800
theorem screenA482200Block04736_04800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04736 screenA482200Boundary04800 screenA482200Rows04736_04800 :=
  screenA482200Block04736_04768.append screenA482200Block04768_04800

def screenA482200Rows04800_04864 : List CellEndpoint := screenA482200Rows04800_04832++screenA482200Rows04832_04864
theorem screenA482200Block04800_04864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04800 screenA482200Boundary04864 screenA482200Rows04800_04864 :=
  screenA482200Block04800_04832.append screenA482200Block04832_04864

def screenA482200Rows04736_04864 : List CellEndpoint := screenA482200Rows04736_04800++screenA482200Rows04800_04864
theorem screenA482200Block04736_04864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04736 screenA482200Boundary04864 screenA482200Rows04736_04864 :=
  screenA482200Block04736_04800.append screenA482200Block04800_04864

def screenA482200Rows04608_04864 : List CellEndpoint := screenA482200Rows04608_04736++screenA482200Rows04736_04864
theorem screenA482200Block04608_04864 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04608 screenA482200Boundary04864 screenA482200Rows04608_04864 :=
  screenA482200Block04608_04736.append screenA482200Block04736_04864

def screenA482200Rows04864_04928 : List CellEndpoint := screenA482200Rows04864_04896++screenA482200Rows04896_04928
theorem screenA482200Block04864_04928 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04864 screenA482200Boundary04928 screenA482200Rows04864_04928 :=
  screenA482200Block04864_04896.append screenA482200Block04896_04928

def screenA482200Rows04928_04992 : List CellEndpoint := screenA482200Rows04928_04960++screenA482200Rows04960_04992
theorem screenA482200Block04928_04992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04928 screenA482200Boundary04992 screenA482200Rows04928_04992 :=
  screenA482200Block04928_04960.append screenA482200Block04960_04992

def screenA482200Rows04864_04992 : List CellEndpoint := screenA482200Rows04864_04928++screenA482200Rows04928_04992
theorem screenA482200Block04864_04992 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04864 screenA482200Boundary04992 screenA482200Rows04864_04992 :=
  screenA482200Block04864_04928.append screenA482200Block04928_04992

def screenA482200Rows04992_05056 : List CellEndpoint := screenA482200Rows04992_05024++screenA482200Rows05024_05056
theorem screenA482200Block04992_05056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04992 screenA482200Boundary05056 screenA482200Rows04992_05056 :=
  screenA482200Block04992_05024.append screenA482200Block05024_05056

def screenA482200Rows05056_05120 : List CellEndpoint := screenA482200Rows05056_05088++screenA482200Rows05088_05120
theorem screenA482200Block05056_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05056 screenA482200Boundary05120 screenA482200Rows05056_05120 :=
  screenA482200Block05056_05088.append screenA482200Block05088_05120

def screenA482200Rows04992_05120 : List CellEndpoint := screenA482200Rows04992_05056++screenA482200Rows05056_05120
theorem screenA482200Block04992_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04992 screenA482200Boundary05120 screenA482200Rows04992_05120 :=
  screenA482200Block04992_05056.append screenA482200Block05056_05120

def screenA482200Rows04864_05120 : List CellEndpoint := screenA482200Rows04864_04992++screenA482200Rows04992_05120
theorem screenA482200Block04864_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04864 screenA482200Boundary05120 screenA482200Rows04864_05120 :=
  screenA482200Block04864_04992.append screenA482200Block04992_05120

def screenA482200Rows04608_05120 : List CellEndpoint := screenA482200Rows04608_04864++screenA482200Rows04864_05120
theorem screenA482200Block04608_05120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary04608 screenA482200Boundary05120 screenA482200Rows04608_05120 :=
  screenA482200Block04608_04864.append screenA482200Block04864_05120

end V8.RealModel.ScreenGrid
