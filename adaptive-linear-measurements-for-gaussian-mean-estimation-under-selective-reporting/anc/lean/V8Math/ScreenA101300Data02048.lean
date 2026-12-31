import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows02048_02080 : List CellEndpoint := [
  ⟨4078462,4327275⟩,
  ⟨4078235,4327060⟩,
  ⟨4078008,4326845⟩,
  ⟨4077782,4326630⟩,
  ⟨4077555,4326415⟩,
  ⟨4077328,4326201⟩,
  ⟨4077102,4325986⟩,
  ⟨4076876,4325772⟩,
  ⟨4076649,4325557⟩,
  ⟨4076423,4325343⟩,
  ⟨4076197,4325128⟩,
  ⟨4075971,4324914⟩,
  ⟨4075746,4324700⟩,
  ⟨4075520,4324486⟩,
  ⟨4075294,4324272⟩,
  ⟨4075069,4324058⟩,
  ⟨4074843,4323845⟩,
  ⟨4074618,4323631⟩,
  ⟨4074393,4323418⟩,
  ⟨4074167,4323204⟩,
  ⟨4073942,4322991⟩,
  ⟨4073717,4322778⟩,
  ⟨4073493,4322565⟩,
  ⟨4073268,4322351⟩,
  ⟨4073043,4322138⟩,
  ⟨4072819,4321926⟩,
  ⟨4072594,4321713⟩,
  ⟨4072370,4321500⟩,
  ⟨4072145,4321288⟩,
  ⟨4071921,4321075⟩,
  ⟨4071697,4320863⟩,
  ⟨4071473,4320650⟩
]

theorem screenA101300Block02048_02080 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02048 screenA101300Boundary02080 screenA101300Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2048 screenA101300Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02080_02112 : List CellEndpoint := [
  ⟨4071249,4320438⟩,
  ⟨4071026,4320226⟩,
  ⟨4070802,4320014⟩,
  ⟨4070578,4319802⟩,
  ⟨4070355,4319590⟩,
  ⟨4070131,4319378⟩,
  ⟨4069908,4319167⟩,
  ⟨4069685,4318955⟩,
  ⟨4069462,4318744⟩,
  ⟨4069239,4318532⟩,
  ⟨4069016,4318321⟩,
  ⟨4068793,4318110⟩,
  ⟨4068570,4317899⟩,
  ⟨4068348,4317688⟩,
  ⟨4068125,4317477⟩,
  ⟨4067903,4317266⟩,
  ⟨4067680,4317055⟩,
  ⟨4067458,4316845⟩,
  ⟨4067236,4316634⟩,
  ⟨4067014,4316424⟩,
  ⟨4066792,4316213⟩,
  ⟨4066570,4316003⟩,
  ⟨4066348,4315793⟩,
  ⟨4066126,4315583⟩,
  ⟨4065905,4315373⟩,
  ⟨4065683,4315163⟩,
  ⟨4065462,4314953⟩,
  ⟨4065240,4314743⟩,
  ⟨4065019,4314533⟩,
  ⟨4064798,4314324⟩,
  ⟨4064577,4314114⟩,
  ⟨4064356,4313905⟩
]

theorem screenA101300Block02080_02112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02080 screenA101300Boundary02112 screenA101300Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2080 screenA101300Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02112_02144 : List CellEndpoint := [
  ⟨4064135,4313696⟩,
  ⟨4063915,4313486⟩,
  ⟨4063694,4313277⟩,
  ⟨4063473,4313068⟩,
  ⟨4063253,4312859⟩,
  ⟨4063032,4312651⟩,
  ⟨4062812,4312442⟩,
  ⟨4062592,4312233⟩,
  ⟨4062372,4312025⟩,
  ⟨4062152,4311816⟩,
  ⟨4061932,4311608⟩,
  ⟨4061712,4311399⟩,
  ⟨4061492,4311191⟩,
  ⟨4061273,4310983⟩,
  ⟨4061053,4310775⟩,
  ⟨4060834,4310567⟩,
  ⟨4060614,4310359⟩,
  ⟨4060395,4310151⟩,
  ⟨4060176,4309944⟩,
  ⟨4059957,4309736⟩,
  ⟨4059738,4309528⟩,
  ⟨4059519,4309321⟩,
  ⟨4059300,4309114⟩,
  ⟨4059082,4308906⟩,
  ⟨4058863,4308699⟩,
  ⟨4058644,4308492⟩,
  ⟨4058426,4308285⟩,
  ⟨4058208,4308078⟩,
  ⟨4057989,4307872⟩,
  ⟨4057771,4307665⟩,
  ⟨4057553,4307458⟩,
  ⟨4057335,4307252⟩
]

theorem screenA101300Block02112_02144 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02112 screenA101300Boundary02144 screenA101300Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2112 screenA101300Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02144_02176 : List CellEndpoint := [
  ⟨4057117,4307045⟩,
  ⟨4056899,4306839⟩,
  ⟨4056682,4306632⟩,
  ⟨4056464,4306426⟩,
  ⟨4056247,4306220⟩,
  ⟨4056029,4306014⟩,
  ⟨4055812,4305808⟩,
  ⟨4055595,4305602⟩,
  ⟨4055377,4305397⟩,
  ⟨4055160,4305191⟩,
  ⟨4054943,4304985⟩,
  ⟨4054726,4304780⟩,
  ⟨4054510,4304574⟩,
  ⟨4054293,4304369⟩,
  ⟨4054076,4304164⟩,
  ⟨4053860,4303959⟩,
  ⟨4053643,4303754⟩,
  ⟨4053427,4303549⟩,
  ⟨4053211,4303344⟩,
  ⟨4052994,4303139⟩,
  ⟨4052778,4302934⟩,
  ⟨4052562,4302729⟩,
  ⟨4052346,4302525⟩,
  ⟨4052131,4302320⟩,
  ⟨4051915,4302116⟩,
  ⟨4051699,4301912⟩,
  ⟨4051484,4301707⟩,
  ⟨4051268,4301503⟩,
  ⟨4051053,4301299⟩,
  ⟨4050838,4301095⟩,
  ⟨4050622,4300891⟩,
  ⟨4050407,4300688⟩
]

theorem screenA101300Block02144_02176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02144 screenA101300Boundary02176 screenA101300Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2144 screenA101300Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02176_02208 : List CellEndpoint := [
  ⟨4050192,4300484⟩,
  ⟨4049977,4300280⟩,
  ⟨4049762,4300077⟩,
  ⟨4049548,4299873⟩,
  ⟨4049333,4299670⟩,
  ⟨4049118,4299467⟩,
  ⟨4048904,4299263⟩,
  ⟨4048690,4299060⟩,
  ⟨4048475,4298857⟩,
  ⟨4048261,4298654⟩,
  ⟨4048047,4298452⟩,
  ⟨4047833,4298249⟩,
  ⟨4047619,4298046⟩,
  ⟨4047405,4297843⟩,
  ⟨4047191,4297641⟩,
  ⟨4046978,4297438⟩,
  ⟨4046764,4297236⟩,
  ⟨4046550,4297034⟩,
  ⟨4046337,4296832⟩,
  ⟨4046124,4296629⟩,
  ⟨4045910,4296427⟩,
  ⟨4045697,4296226⟩,
  ⟨4045484,4296024⟩,
  ⟨4045271,4295822⟩,
  ⟨4045058,4295620⟩,
  ⟨4044845,4295419⟩,
  ⟨4044633,4295217⟩,
  ⟨4044420,4295016⟩,
  ⟨4044207,4294814⟩,
  ⟨4043995,4294613⟩,
  ⟨4043782,4294412⟩,
  ⟨4043570,4294211⟩
]

theorem screenA101300Block02176_02208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02176 screenA101300Boundary02208 screenA101300Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2176 screenA101300Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02208_02240 : List CellEndpoint := [
  ⟨4043358,4294010⟩,
  ⟨4043146,4293809⟩,
  ⟨4042934,4293608⟩,
  ⟨4042722,4293407⟩,
  ⟨4042510,4293206⟩,
  ⟨4042298,4293006⟩,
  ⟨4042086,4292805⟩,
  ⟨4041875,4292605⟩,
  ⟨4041663,4292404⟩,
  ⟨4041452,4292204⟩,
  ⟨4041240,4292004⟩,
  ⟨4041029,4291804⟩,
  ⟨4040818,4291604⟩,
  ⟨4040607,4291404⟩,
  ⟨4040396,4291204⟩,
  ⟨4040185,4291004⟩,
  ⟨4039974,4290804⟩,
  ⟨4039763,4290605⟩,
  ⟨4039552,4290405⟩,
  ⟨4039342,4290206⟩,
  ⟨4039131,4290006⟩,
  ⟨4038921,4289807⟩,
  ⟨4038710,4289608⟩,
  ⟨4038500,4289408⟩,
  ⟨4038290,4289209⟩,
  ⟨4038080,4289010⟩,
  ⟨4037870,4288811⟩,
  ⟨4037660,4288613⟩,
  ⟨4037450,4288414⟩,
  ⟨4037240,4288215⟩,
  ⟨4037031,4288017⟩,
  ⟨4036821,4287818⟩
]

theorem screenA101300Block02208_02240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02208 screenA101300Boundary02240 screenA101300Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2208 screenA101300Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02240_02272 : List CellEndpoint := [
  ⟨4036612,4287620⟩,
  ⟨4036402,4287421⟩,
  ⟨4036193,4287223⟩,
  ⟨4035984,4287025⟩,
  ⟨4035774,4286827⟩,
  ⟨4035565,4286629⟩,
  ⟨4035356,4286431⟩,
  ⟨4035147,4286233⟩,
  ⟨4034938,4286035⟩,
  ⟨4034730,4285837⟩,
  ⟨4034521,4285640⟩,
  ⟨4034312,4285442⟩,
  ⟨4034104,4285245⟩,
  ⟨4033895,4285047⟩,
  ⟨4033687,4284850⟩,
  ⟨4033479,4284653⟩,
  ⟨4033271,4284456⟩,
  ⟨4033063,4284259⟩,
  ⟨4032855,4284062⟩,
  ⟨4032647,4283865⟩,
  ⟨4032439,4283668⟩,
  ⟨4032231,4283471⟩,
  ⟨4032023,4283274⟩,
  ⟨4031816,4283078⟩,
  ⟨4031608,4282881⟩,
  ⟨4031401,4282685⟩,
  ⟨4031193,4282488⟩,
  ⟨4030986,4282292⟩,
  ⟨4030779,4282096⟩,
  ⟨4030572,4281900⟩,
  ⟨4030365,4281704⟩,
  ⟨4030158,4281508⟩
]

theorem screenA101300Block02240_02272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02240 screenA101300Boundary02272 screenA101300Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2240 screenA101300Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02272_02304 : List CellEndpoint := [
  ⟨4029951,4281312⟩,
  ⟨4029744,4281116⟩,
  ⟨4029537,4280920⟩,
  ⟨4029331,4280725⟩,
  ⟨4029124,4280529⟩,
  ⟨4028918,4280334⟩,
  ⟨4028711,4280138⟩,
  ⟨4028505,4279943⟩,
  ⟨4028299,4279747⟩,
  ⟨4028093,4279552⟩,
  ⟨4027887,4279357⟩,
  ⟨4027681,4279162⟩,
  ⟨4027475,4278967⟩,
  ⟨4027269,4278772⟩,
  ⟨4027063,4278577⟩,
  ⟨4026858,4278383⟩,
  ⟨4026652,4278188⟩,
  ⟨4026446,4277993⟩,
  ⟨4026241,4277799⟩,
  ⟨4026036,4277605⟩,
  ⟨4025830,4277410⟩,
  ⟨4025625,4277216⟩,
  ⟨4025420,4277022⟩,
  ⟨4025215,4276828⟩,
  ⟨4025010,4276634⟩,
  ⟨4024805,4276440⟩,
  ⟨4024601,4276246⟩,
  ⟨4024396,4276052⟩,
  ⟨4024191,4275858⟩,
  ⟨4023987,4275664⟩,
  ⟨4023782,4275471⟩,
  ⟨4023578,4275277⟩
]

theorem screenA101300Block02272_02304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02272 screenA101300Boundary02304 screenA101300Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2272 screenA101300Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02304_02336 : List CellEndpoint := [
  ⟨4023374,4275084⟩,
  ⟨4023169,4274891⟩,
  ⟨4022965,4274697⟩,
  ⟨4022761,4274504⟩,
  ⟨4022557,4274311⟩,
  ⟨4022353,4274118⟩,
  ⟨4022149,4273925⟩,
  ⟨4021946,4273732⟩,
  ⟨4021742,4273539⟩,
  ⟨4021538,4273346⟩,
  ⟨4021335,4273154⟩,
  ⟨4021131,4272961⟩,
  ⟨4020928,4272769⟩,
  ⟨4020725,4272576⟩,
  ⟨4020522,4272384⟩,
  ⟨4020319,4272192⟩,
  ⟨4020116,4271999⟩,
  ⟨4019913,4271807⟩,
  ⟨4019710,4271615⟩,
  ⟨4019507,4271423⟩,
  ⟨4019304,4271231⟩,
  ⟨4019101,4271039⟩,
  ⟨4018899,4270848⟩,
  ⟨4018696,4270656⟩,
  ⟨4018494,4270464⟩,
  ⟨4018292,4270273⟩,
  ⟨4018089,4270081⟩,
  ⟨4017887,4269890⟩,
  ⟨4017685,4269698⟩,
  ⟨4017483,4269507⟩,
  ⟨4017281,4269316⟩,
  ⟨4017079,4269125⟩
]

theorem screenA101300Block02304_02336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02304 screenA101300Boundary02336 screenA101300Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2304 screenA101300Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02336_02368 : List CellEndpoint := [
  ⟨4016877,4268934⟩,
  ⟨4016676,4268743⟩,
  ⟨4016474,4268552⟩,
  ⟨4016273,4268361⟩,
  ⟨4016071,4268170⟩,
  ⟨4015870,4267980⟩,
  ⟨4015668,4267789⟩,
  ⟨4015467,4267599⟩,
  ⟨4015266,4267408⟩,
  ⟨4015065,4267218⟩,
  ⟨4014864,4267028⟩,
  ⟨4014663,4266837⟩,
  ⟨4014462,4266647⟩,
  ⟨4014261,4266457⟩,
  ⟨4014060,4266267⟩,
  ⟨4013860,4266077⟩,
  ⟨4013659,4265887⟩,
  ⟨4013459,4265698⟩,
  ⟨4013258,4265508⟩,
  ⟨4013058,4265318⟩,
  ⟨4012858,4265129⟩,
  ⟨4012657,4264939⟩,
  ⟨4012457,4264750⟩,
  ⟨4012257,4264560⟩,
  ⟨4012057,4264371⟩,
  ⟨4011857,4264182⟩,
  ⟨4011658,4263993⟩,
  ⟨4011458,4263804⟩,
  ⟨4011258,4263615⟩,
  ⟨4011059,4263426⟩,
  ⟨4010859,4263237⟩,
  ⟨4010660,4263048⟩
]

theorem screenA101300Block02336_02368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02336 screenA101300Boundary02368 screenA101300Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2336 screenA101300Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02368_02400 : List CellEndpoint := [
  ⟨4010460,4262859⟩,
  ⟨4010261,4262671⟩,
  ⟨4010062,4262482⟩,
  ⟨4009863,4262294⟩,
  ⟨4009664,4262105⟩,
  ⟨4009465,4261917⟩,
  ⟨4009266,4261729⟩,
  ⟨4009067,4261541⟩,
  ⟨4008868,4261352⟩,
  ⟨4008669,4261164⟩,
  ⟨4008471,4260976⟩,
  ⟨4008272,4260789⟩,
  ⟨4008074,4260601⟩,
  ⟨4007875,4260413⟩,
  ⟨4007677,4260225⟩,
  ⟨4007479,4260038⟩,
  ⟨4007281,4259850⟩,
  ⟨4007083,4259663⟩,
  ⟨4006885,4259475⟩,
  ⟨4006687,4259288⟩,
  ⟨4006489,4259101⟩,
  ⟨4006291,4258913⟩,
  ⟨4006093,4258726⟩,
  ⟨4005896,4258539⟩,
  ⟨4005698,4258352⟩,
  ⟨4005501,4258165⟩,
  ⟨4005303,4257978⟩,
  ⟨4005106,4257792⟩,
  ⟨4004909,4257605⟩,
  ⟨4004711,4257418⟩,
  ⟨4004514,4257232⟩,
  ⟨4004317,4257045⟩
]

theorem screenA101300Block02368_02400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02368 screenA101300Boundary02400 screenA101300Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2368 screenA101300Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02400_02432 : List CellEndpoint := [
  ⟨4004120,4256859⟩,
  ⟨4003923,4256673⟩,
  ⟨4003726,4256486⟩,
  ⟨4003530,4256300⟩,
  ⟨4003333,4256114⟩,
  ⟨4003136,4255928⟩,
  ⟨4002940,4255742⟩,
  ⟨4002743,4255556⟩,
  ⟨4002547,4255370⟩,
  ⟨4002351,4255184⟩,
  ⟨4002154,4254999⟩,
  ⟨4001958,4254813⟩,
  ⟨4001762,4254627⟩,
  ⟨4001566,4254442⟩,
  ⟨4001370,4254256⟩,
  ⟨4001174,4254071⟩,
  ⟨4000978,4253886⟩,
  ⟨4000783,4253700⟩,
  ⟨4000587,4253515⟩,
  ⟨4000391,4253330⟩,
  ⟨4000196,4253145⟩,
  ⟨4000000,4252960⟩,
  ⟨3999805,4252775⟩,
  ⟨3999610,4252591⟩,
  ⟨3999414,4252406⟩,
  ⟨3999219,4252221⟩,
  ⟨3999024,4252036⟩,
  ⟨3998829,4251852⟩,
  ⟨3998634,4251667⟩,
  ⟨3998439,4251483⟩,
  ⟨3998245,4251299⟩,
  ⟨3998050,4251114⟩
]

theorem screenA101300Block02400_02432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02400 screenA101300Boundary02432 screenA101300Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2400 screenA101300Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02432_02464 : List CellEndpoint := [
  ⟨3997855,4250930⟩,
  ⟨3997661,4250746⟩,
  ⟨3997466,4250562⟩,
  ⟨3997272,4250378⟩,
  ⟨3997077,4250194⟩,
  ⟨3996883,4250010⟩,
  ⟨3996689,4249826⟩,
  ⟨3996494,4249643⟩,
  ⟨3996300,4249459⟩,
  ⟨3996106,4249276⟩,
  ⟨3995912,4249092⟩,
  ⟨3995719,4248909⟩,
  ⟨3995525,4248725⟩,
  ⟨3995331,4248542⟩,
  ⟨3995137,4248359⟩,
  ⟨3994944,4248175⟩,
  ⟨3994750,4247992⟩,
  ⟨3994557,4247809⟩,
  ⟨3994363,4247626⟩,
  ⟨3994170,4247443⟩,
  ⟨3993977,4247261⟩,
  ⟨3993784,4247078⟩,
  ⟨3993590,4246895⟩,
  ⟨3993397,4246712⟩,
  ⟨3993204,4246530⟩,
  ⟨3993012,4246347⟩,
  ⟨3992819,4246165⟩,
  ⟨3992626,4245983⟩,
  ⟨3992433,4245800⟩,
  ⟨3992241,4245618⟩,
  ⟨3992048,4245436⟩,
  ⟨3991856,4245254⟩
]

theorem screenA101300Block02432_02464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02432 screenA101300Boundary02464 screenA101300Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2432 screenA101300Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02464_02496 : List CellEndpoint := [
  ⟨3991663,4245072⟩,
  ⟨3991471,4244890⟩,
  ⟨3991279,4244708⟩,
  ⟨3991086,4244526⟩,
  ⟨3990894,4244344⟩,
  ⟨3990702,4244162⟩,
  ⟨3990510,4243981⟩,
  ⟨3990318,4243799⟩,
  ⟨3990127,4243618⟩,
  ⟨3989935,4243436⟩,
  ⟨3989743,4243255⟩,
  ⟨3989551,4243074⟩,
  ⟨3989360,4242892⟩,
  ⟨3989168,4242711⟩,
  ⟨3988977,4242530⟩,
  ⟨3988785,4242349⟩,
  ⟨3988594,4242168⟩,
  ⟨3988403,4241987⟩,
  ⟨3988212,4241806⟩,
  ⟨3988021,4241626⟩,
  ⟨3987830,4241445⟩,
  ⟨3987639,4241264⟩,
  ⟨3987448,4241084⟩,
  ⟨3987257,4240903⟩,
  ⟨3987066,4240723⟩,
  ⟨3986876,4240542⟩,
  ⟨3986685,4240362⟩,
  ⟨3986494,4240182⟩,
  ⟨3986304,4240002⟩,
  ⟨3986114,4239821⟩,
  ⟨3985923,4239641⟩,
  ⟨3985733,4239461⟩
]

theorem screenA101300Block02464_02496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02464 screenA101300Boundary02496 screenA101300Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2464 screenA101300Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02496_02528 : List CellEndpoint := [
  ⟨3985543,4239281⟩,
  ⟨3985353,4239102⟩,
  ⟨3985163,4238922⟩,
  ⟨3984973,4238742⟩,
  ⟨3984783,4238562⟩,
  ⟨3984593,4238383⟩,
  ⟨3984403,4238203⟩,
  ⟨3984213,4238024⟩,
  ⟨3984024,4237844⟩,
  ⟨3983834,4237665⟩,
  ⟨3983644,4237486⟩,
  ⟨3983455,4237307⟩,
  ⟨3983266,4237127⟩,
  ⟨3983076,4236948⟩,
  ⟨3982887,4236769⟩,
  ⟨3982698,4236590⟩,
  ⟨3982509,4236411⟩,
  ⟨3982320,4236233⟩,
  ⟨3982131,4236054⟩,
  ⟨3981942,4235875⟩,
  ⟨3981753,4235697⟩,
  ⟨3981564,4235518⟩,
  ⟨3981375,4235339⟩,
  ⟨3981187,4235161⟩,
  ⟨3980998,4234983⟩,
  ⟨3980810,4234804⟩,
  ⟨3980621,4234626⟩,
  ⟨3980433,4234448⟩,
  ⟨3980244,4234270⟩,
  ⟨3980056,4234092⟩,
  ⟨3979868,4233914⟩,
  ⟨3979680,4233736⟩
]

theorem screenA101300Block02496_02528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02496 screenA101300Boundary02528 screenA101300Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2496 screenA101300Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02528_02560 : List CellEndpoint := [
  ⟨3979492,4233558⟩,
  ⟨3979304,4233380⟩,
  ⟨3979116,4233202⟩,
  ⟨3978928,4233025⟩,
  ⟨3978740,4232847⟩,
  ⟨3978553,4232670⟩,
  ⟨3978365,4232492⟩,
  ⟨3978177,4232315⟩,
  ⟨3977990,4232137⟩,
  ⟨3977802,4231960⟩,
  ⟨3977615,4231783⟩,
  ⟨3977428,4231606⟩,
  ⟨3977240,4231428⟩,
  ⟨3977053,4231251⟩,
  ⟨3976866,4231074⟩,
  ⟨3976679,4230898⟩,
  ⟨3976492,4230721⟩,
  ⟨3976305,4230544⟩,
  ⟨3976118,4230367⟩,
  ⟨3975931,4230191⟩,
  ⟨3975745,4230014⟩,
  ⟨3975558,4229837⟩,
  ⟨3975371,4229661⟩,
  ⟨3975185,4229484⟩,
  ⟨3974998,4229308⟩,
  ⟨3974812,4229132⟩,
  ⟨3974625,4228956⟩,
  ⟨3974439,4228779⟩,
  ⟨3974253,4228603⟩,
  ⟨3974067,4228427⟩,
  ⟨3973881,4228251⟩,
  ⟨3973695,4228075⟩
]

theorem screenA101300Block02528_02560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02528 screenA101300Boundary02560 screenA101300Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 2528 screenA101300Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows02048_02112 : List CellEndpoint := screenA101300Rows02048_02080++screenA101300Rows02080_02112
theorem screenA101300Block02048_02112 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02048 screenA101300Boundary02112 screenA101300Rows02048_02112 :=
  screenA101300Block02048_02080.append screenA101300Block02080_02112

def screenA101300Rows02112_02176 : List CellEndpoint := screenA101300Rows02112_02144++screenA101300Rows02144_02176
theorem screenA101300Block02112_02176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02112 screenA101300Boundary02176 screenA101300Rows02112_02176 :=
  screenA101300Block02112_02144.append screenA101300Block02144_02176

def screenA101300Rows02048_02176 : List CellEndpoint := screenA101300Rows02048_02112++screenA101300Rows02112_02176
theorem screenA101300Block02048_02176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02048 screenA101300Boundary02176 screenA101300Rows02048_02176 :=
  screenA101300Block02048_02112.append screenA101300Block02112_02176

def screenA101300Rows02176_02240 : List CellEndpoint := screenA101300Rows02176_02208++screenA101300Rows02208_02240
theorem screenA101300Block02176_02240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02176 screenA101300Boundary02240 screenA101300Rows02176_02240 :=
  screenA101300Block02176_02208.append screenA101300Block02208_02240

def screenA101300Rows02240_02304 : List CellEndpoint := screenA101300Rows02240_02272++screenA101300Rows02272_02304
theorem screenA101300Block02240_02304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02240 screenA101300Boundary02304 screenA101300Rows02240_02304 :=
  screenA101300Block02240_02272.append screenA101300Block02272_02304

def screenA101300Rows02176_02304 : List CellEndpoint := screenA101300Rows02176_02240++screenA101300Rows02240_02304
theorem screenA101300Block02176_02304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02176 screenA101300Boundary02304 screenA101300Rows02176_02304 :=
  screenA101300Block02176_02240.append screenA101300Block02240_02304

def screenA101300Rows02048_02304 : List CellEndpoint := screenA101300Rows02048_02176++screenA101300Rows02176_02304
theorem screenA101300Block02048_02304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02048 screenA101300Boundary02304 screenA101300Rows02048_02304 :=
  screenA101300Block02048_02176.append screenA101300Block02176_02304

def screenA101300Rows02304_02368 : List CellEndpoint := screenA101300Rows02304_02336++screenA101300Rows02336_02368
theorem screenA101300Block02304_02368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02304 screenA101300Boundary02368 screenA101300Rows02304_02368 :=
  screenA101300Block02304_02336.append screenA101300Block02336_02368

def screenA101300Rows02368_02432 : List CellEndpoint := screenA101300Rows02368_02400++screenA101300Rows02400_02432
theorem screenA101300Block02368_02432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02368 screenA101300Boundary02432 screenA101300Rows02368_02432 :=
  screenA101300Block02368_02400.append screenA101300Block02400_02432

def screenA101300Rows02304_02432 : List CellEndpoint := screenA101300Rows02304_02368++screenA101300Rows02368_02432
theorem screenA101300Block02304_02432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02304 screenA101300Boundary02432 screenA101300Rows02304_02432 :=
  screenA101300Block02304_02368.append screenA101300Block02368_02432

def screenA101300Rows02432_02496 : List CellEndpoint := screenA101300Rows02432_02464++screenA101300Rows02464_02496
theorem screenA101300Block02432_02496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02432 screenA101300Boundary02496 screenA101300Rows02432_02496 :=
  screenA101300Block02432_02464.append screenA101300Block02464_02496

def screenA101300Rows02496_02560 : List CellEndpoint := screenA101300Rows02496_02528++screenA101300Rows02528_02560
theorem screenA101300Block02496_02560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02496 screenA101300Boundary02560 screenA101300Rows02496_02560 :=
  screenA101300Block02496_02528.append screenA101300Block02528_02560

def screenA101300Rows02432_02560 : List CellEndpoint := screenA101300Rows02432_02496++screenA101300Rows02496_02560
theorem screenA101300Block02432_02560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02432 screenA101300Boundary02560 screenA101300Rows02432_02560 :=
  screenA101300Block02432_02496.append screenA101300Block02496_02560

def screenA101300Rows02304_02560 : List CellEndpoint := screenA101300Rows02304_02432++screenA101300Rows02432_02560
theorem screenA101300Block02304_02560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02304 screenA101300Boundary02560 screenA101300Rows02304_02560 :=
  screenA101300Block02304_02432.append screenA101300Block02432_02560

def screenA101300Rows02048_02560 : List CellEndpoint := screenA101300Rows02048_02304++screenA101300Rows02304_02560
theorem screenA101300Block02048_02560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary02048 screenA101300Boundary02560 screenA101300Rows02048_02560 :=
  screenA101300Block02048_02304.append screenA101300Block02304_02560

end V8.RealModel.ScreenGrid
