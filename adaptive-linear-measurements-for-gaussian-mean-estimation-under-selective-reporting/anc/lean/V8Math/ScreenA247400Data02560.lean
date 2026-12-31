import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows02560_02592 : List CellEndpoint := [
  ⟨4193063,4435956⟩,
  ⟨4192886,4435788⟩,
  ⟨4192709,4435620⟩,
  ⟨4192532,4435452⟩,
  ⟨4192355,4435284⟩,
  ⟨4192178,4435116⟩,
  ⟨4192002,4434948⟩,
  ⟨4191825,4434780⟩,
  ⟨4191648,4434612⟩,
  ⟨4191472,4434444⟩,
  ⟨4191295,4434277⟩,
  ⟨4191119,4434109⟩,
  ⟨4190942,4433941⟩,
  ⟨4190766,4433774⟩,
  ⟨4190590,4433606⟩,
  ⟨4190414,4433439⟩,
  ⟨4190238,4433272⟩,
  ⟨4190061,4433104⟩,
  ⟨4189885,4432937⟩,
  ⟨4189710,4432770⟩,
  ⟨4189534,4432603⟩,
  ⟨4189358,4432436⟩,
  ⟨4189182,4432269⟩,
  ⟨4189006,4432102⟩,
  ⟨4188831,4431935⟩,
  ⟨4188655,4431768⟩,
  ⟨4188480,4431601⟩,
  ⟨4188304,4431435⟩,
  ⟨4188129,4431268⟩,
  ⟨4187954,4431102⟩,
  ⟨4187778,4430935⟩,
  ⟨4187603,4430769⟩
]

theorem screenA247400Block02560_02592 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02560 screenA247400Boundary02592 screenA247400Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2560 screenA247400Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02592_02624 : List CellEndpoint := [
  ⟨4187428,4430602⟩,
  ⟨4187253,4430436⟩,
  ⟨4187078,4430270⟩,
  ⟨4186903,4430103⟩,
  ⟨4186728,4429937⟩,
  ⟨4186553,4429771⟩,
  ⟨4186378,4429605⟩,
  ⟨4186204,4429439⟩,
  ⟨4186029,4429273⟩,
  ⟨4185854,4429107⟩,
  ⟨4185680,4428941⟩,
  ⟨4185505,4428776⟩,
  ⟨4185331,4428610⟩,
  ⟨4185157,4428444⟩,
  ⟨4184982,4428279⟩,
  ⟨4184808,4428113⟩,
  ⟨4184634,4427948⟩,
  ⟨4184460,4427782⟩,
  ⟨4184286,4427617⟩,
  ⟨4184112,4427451⟩,
  ⟨4183938,4427286⟩,
  ⟨4183764,4427121⟩,
  ⟨4183590,4426956⟩,
  ⟨4183416,4426791⟩,
  ⟨4183243,4426626⟩,
  ⟨4183069,4426461⟩,
  ⟨4182895,4426296⟩,
  ⟨4182722,4426131⟩,
  ⟨4182548,4425966⟩,
  ⟨4182375,4425802⟩,
  ⟨4182202,4425637⟩,
  ⟨4182028,4425472⟩
]

theorem screenA247400Block02592_02624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02592 screenA247400Boundary02624 screenA247400Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2592 screenA247400Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02624_02656 : List CellEndpoint := [
  ⟨4181855,4425308⟩,
  ⟨4181682,4425143⟩,
  ⟨4181509,4424979⟩,
  ⟨4181336,4424814⟩,
  ⟨4181163,4424650⟩,
  ⟨4180990,4424486⟩,
  ⟨4180817,4424322⟩,
  ⟨4180644,4424157⟩,
  ⟨4180472,4423993⟩,
  ⟨4180299,4423829⟩,
  ⟨4180126,4423665⟩,
  ⟨4179954,4423501⟩,
  ⟨4179781,4423337⟩,
  ⟨4179609,4423174⟩,
  ⟨4179436,4423010⟩,
  ⟨4179264,4422846⟩,
  ⟨4179092,4422683⟩,
  ⟨4178920,4422519⟩,
  ⟨4178747,4422355⟩,
  ⟨4178575,4422192⟩,
  ⟨4178403,4422029⟩,
  ⟨4178231,4421865⟩,
  ⟨4178059,4421702⟩,
  ⟨4177887,4421539⟩,
  ⟨4177716,4421375⟩,
  ⟨4177544,4421212⟩,
  ⟨4177372,4421049⟩,
  ⟨4177201,4420886⟩,
  ⟨4177029,4420723⟩,
  ⟨4176857,4420560⟩,
  ⟨4176686,4420397⟩,
  ⟨4176515,4420235⟩
]

theorem screenA247400Block02624_02656 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02624 screenA247400Boundary02656 screenA247400Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2624 screenA247400Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02656_02688 : List CellEndpoint := [
  ⟨4176343,4420072⟩,
  ⟨4176172,4419909⟩,
  ⟨4176001,4419746⟩,
  ⟨4175830,4419584⟩,
  ⟨4175659,4419421⟩,
  ⟨4175487,4419259⟩,
  ⟨4175317,4419096⟩,
  ⟨4175146,4418934⟩,
  ⟨4174975,4418772⟩,
  ⟨4174804,4418610⟩,
  ⟨4174633,4418447⟩,
  ⟨4174462,4418285⟩,
  ⟨4174292,4418123⟩,
  ⟨4174121,4417961⟩,
  ⟨4173951,4417799⟩,
  ⟨4173780,4417637⟩,
  ⟨4173610,4417475⟩,
  ⟨4173439,4417314⟩,
  ⟨4173269,4417152⟩,
  ⟨4173099,4416990⟩,
  ⟨4172929,4416828⟩,
  ⟨4172759,4416667⟩,
  ⟨4172589,4416505⟩,
  ⟨4172418,4416344⟩,
  ⟨4172249,4416182⟩,
  ⟨4172079,4416021⟩,
  ⟨4171909,4415860⟩,
  ⟨4171739,4415698⟩,
  ⟨4171569,4415537⟩,
  ⟨4171400,4415376⟩,
  ⟨4171230,4415215⟩,
  ⟨4171060,4415054⟩
]

theorem screenA247400Block02656_02688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02656 screenA247400Boundary02688 screenA247400Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2656 screenA247400Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02688_02720 : List CellEndpoint := [
  ⟨4170891,4414893⟩,
  ⟨4170722,4414732⟩,
  ⟨4170552,4414571⟩,
  ⟨4170383,4414410⟩,
  ⟨4170214,4414250⟩,
  ⟨4170044,4414089⟩,
  ⟨4169875,4413928⟩,
  ⟨4169706,4413768⟩,
  ⟨4169537,4413607⟩,
  ⟨4169368,4413447⟩,
  ⟨4169199,4413286⟩,
  ⟨4169030,4413126⟩,
  ⟨4168861,4412965⟩,
  ⟨4168693,4412805⟩,
  ⟨4168524,4412645⟩,
  ⟨4168355,4412485⟩,
  ⟨4168187,4412325⟩,
  ⟨4168018,4412164⟩,
  ⟨4167850,4412004⟩,
  ⟨4167681,4411845⟩,
  ⟨4167513,4411685⟩,
  ⟨4167345,4411525⟩,
  ⟨4167176,4411365⟩,
  ⟨4167008,4411205⟩,
  ⟨4166840,4411046⟩,
  ⟨4166672,4410886⟩,
  ⟨4166504,4410726⟩,
  ⟨4166336,4410567⟩,
  ⟨4166168,4410407⟩,
  ⟨4166000,4410248⟩,
  ⟨4165832,4410089⟩,
  ⟨4165664,4409929⟩
]

theorem screenA247400Block02688_02720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02688 screenA247400Boundary02720 screenA247400Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2688 screenA247400Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02720_02752 : List CellEndpoint := [
  ⟨4165497,4409770⟩,
  ⟨4165329,4409611⟩,
  ⟨4165161,4409452⟩,
  ⟨4164994,4409292⟩,
  ⟨4164826,4409133⟩,
  ⟨4164659,4408974⟩,
  ⟨4164492,4408815⟩,
  ⟨4164324,4408657⟩,
  ⟨4164157,4408498⟩,
  ⟨4163990,4408339⟩,
  ⟨4163823,4408180⟩,
  ⟨4163656,4408022⟩,
  ⟨4163489,4407863⟩,
  ⟨4163322,4407704⟩,
  ⟨4163155,4407546⟩,
  ⟨4162988,4407387⟩,
  ⟨4162821,4407229⟩,
  ⟨4162654,4407071⟩,
  ⟨4162488,4406912⟩,
  ⟨4162321,4406754⟩,
  ⟨4162154,4406596⟩,
  ⟨4161988,4406438⟩,
  ⟨4161821,4406280⟩,
  ⟨4161655,4406122⟩,
  ⟨4161488,4405964⟩,
  ⟨4161322,4405806⟩,
  ⟨4161156,4405648⟩,
  ⟨4160990,4405490⟩,
  ⟨4160823,4405332⟩,
  ⟨4160657,4405174⟩,
  ⟨4160491,4405017⟩,
  ⟨4160325,4404859⟩
]

theorem screenA247400Block02720_02752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02720 screenA247400Boundary02752 screenA247400Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2720 screenA247400Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02752_02784 : List CellEndpoint := [
  ⟨4160159,4404701⟩,
  ⟨4159993,4404544⟩,
  ⟨4159828,4404386⟩,
  ⟨4159662,4404229⟩,
  ⟨4159496,4404072⟩,
  ⟨4159330,4403914⟩,
  ⟨4159165,4403757⟩,
  ⟨4158999,4403600⟩,
  ⟨4158834,4403443⟩,
  ⟨4158668,4403286⟩,
  ⟨4158503,4403129⟩,
  ⟨4158337,4402972⟩,
  ⟨4158172,4402815⟩,
  ⟨4158007,4402658⟩,
  ⟨4157842,4402501⟩,
  ⟨4157677,4402344⟩,
  ⟨4157512,4402187⟩,
  ⟨4157346,4402031⟩,
  ⟨4157182,4401874⟩,
  ⟨4157017,4401717⟩,
  ⟨4156852,4401561⟩,
  ⟨4156687,4401404⟩,
  ⟨4156522,4401248⟩,
  ⟨4156357,4401092⟩,
  ⟨4156193,4400935⟩,
  ⟨4156028,4400779⟩,
  ⟨4155864,4400623⟩,
  ⟨4155699,4400466⟩,
  ⟨4155535,4400310⟩,
  ⟨4155370,4400154⟩,
  ⟨4155206,4399998⟩,
  ⟨4155042,4399842⟩
]

theorem screenA247400Block02752_02784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02752 screenA247400Boundary02784 screenA247400Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2752 screenA247400Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02784_02816 : List CellEndpoint := [
  ⟨4154877,4399686⟩,
  ⟨4154713,4399530⟩,
  ⟨4154549,4399375⟩,
  ⟨4154385,4399219⟩,
  ⟨4154221,4399063⟩,
  ⟨4154057,4398907⟩,
  ⟨4153893,4398752⟩,
  ⟨4153729,4398596⟩,
  ⟨4153566,4398441⟩,
  ⟨4153402,4398285⟩,
  ⟨4153238,4398130⟩,
  ⟨4153074,4397974⟩,
  ⟨4152911,4397819⟩,
  ⟨4152747,4397664⟩,
  ⟨4152584,4397509⟩,
  ⟨4152420,4397354⟩,
  ⟨4152257,4397198⟩,
  ⟨4152094,4397043⟩,
  ⟨4151930,4396888⟩,
  ⟨4151767,4396733⟩,
  ⟨4151604,4396578⟩,
  ⟨4151441,4396424⟩,
  ⟨4151278,4396269⟩,
  ⟨4151115,4396114⟩,
  ⟨4150952,4395959⟩,
  ⟨4150789,4395805⟩,
  ⟨4150626,4395650⟩,
  ⟨4150463,4395495⟩,
  ⟨4150300,4395341⟩,
  ⟨4150138,4395186⟩,
  ⟨4149975,4395032⟩,
  ⟨4149813,4394878⟩
]

theorem screenA247400Block02784_02816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02784 screenA247400Boundary02816 screenA247400Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2784 screenA247400Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02816_02848 : List CellEndpoint := [
  ⟨4149650,4394723⟩,
  ⟨4149487,4394569⟩,
  ⟨4149325,4394415⟩,
  ⟨4149163,4394261⟩,
  ⟨4149000,4394107⟩,
  ⟨4148838,4393953⟩,
  ⟨4148676,4393799⟩,
  ⟨4148514,4393645⟩,
  ⟨4148351,4393491⟩,
  ⟨4148189,4393337⟩,
  ⟨4148027,4393183⟩,
  ⟨4147865,4393029⟩,
  ⟨4147703,4392875⟩,
  ⟨4147542,4392722⟩,
  ⟨4147380,4392568⟩,
  ⟨4147218,4392415⟩,
  ⟨4147056,4392261⟩,
  ⟨4146895,4392108⟩,
  ⟨4146733,4391954⟩,
  ⟨4146571,4391801⟩,
  ⟨4146410,4391647⟩,
  ⟨4146248,4391494⟩,
  ⟨4146087,4391341⟩,
  ⟨4145926,4391188⟩,
  ⟨4145764,4391035⟩,
  ⟨4145603,4390882⟩,
  ⟨4145442,4390729⟩,
  ⟨4145281,4390576⟩,
  ⟨4145120,4390423⟩,
  ⟨4144958,4390270⟩,
  ⟨4144797,4390117⟩,
  ⟨4144637,4389964⟩
]

theorem screenA247400Block02816_02848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02816 screenA247400Boundary02848 screenA247400Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2816 screenA247400Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02848_02880 : List CellEndpoint := [
  ⟨4144476,4389811⟩,
  ⟨4144315,4389659⟩,
  ⟨4144154,4389506⟩,
  ⟨4143993,4389353⟩,
  ⟨4143833,4389201⟩,
  ⟨4143672,4389048⟩,
  ⟨4143511,4388896⟩,
  ⟨4143351,4388744⟩,
  ⟨4143190,4388591⟩,
  ⟨4143030,4388439⟩,
  ⟨4142869,4388287⟩,
  ⟨4142709,4388135⟩,
  ⟨4142549,4387982⟩,
  ⟨4142388,4387830⟩,
  ⟨4142228,4387678⟩,
  ⟨4142068,4387526⟩,
  ⟨4141908,4387374⟩,
  ⟨4141748,4387222⟩,
  ⟨4141588,4387070⟩,
  ⟨4141428,4386919⟩,
  ⟨4141268,4386767⟩,
  ⟨4141108,4386615⟩,
  ⟨4140948,4386463⟩,
  ⟨4140789,4386312⟩,
  ⟨4140629,4386160⟩,
  ⟨4140469,4386009⟩,
  ⟨4140310,4385857⟩,
  ⟨4140150,4385706⟩,
  ⟨4139991,4385554⟩,
  ⟨4139831,4385403⟩,
  ⟨4139672,4385252⟩,
  ⟨4139513,4385101⟩
]

theorem screenA247400Block02848_02880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02848 screenA247400Boundary02880 screenA247400Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2848 screenA247400Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02880_02912 : List CellEndpoint := [
  ⟨4139353,4384949⟩,
  ⟨4139194,4384798⟩,
  ⟨4139035,4384647⟩,
  ⟨4138876,4384496⟩,
  ⟨4138717,4384345⟩,
  ⟨4138558,4384194⟩,
  ⟨4138399,4384043⟩,
  ⟨4138240,4383892⟩,
  ⟨4138081,4383742⟩,
  ⟨4137922,4383591⟩,
  ⟨4137763,4383440⟩,
  ⟨4137604,4383289⟩,
  ⟨4137446,4383139⟩,
  ⟨4137287,4382988⟩,
  ⟨4137128,4382838⟩,
  ⟨4136970,4382687⟩,
  ⟨4136811,4382537⟩,
  ⟨4136653,4382386⟩,
  ⟨4136494,4382236⟩,
  ⟨4136336,4382086⟩,
  ⟨4136178,4381936⟩,
  ⟨4136020,4381785⟩,
  ⟨4135861,4381635⟩,
  ⟨4135703,4381485⟩,
  ⟨4135545,4381335⟩,
  ⟨4135387,4381185⟩,
  ⟨4135229,4381035⟩,
  ⟨4135071,4380885⟩,
  ⟨4134913,4380735⟩,
  ⟨4134755,4380585⟩,
  ⟨4134597,4380436⟩,
  ⟨4134440,4380286⟩
]

theorem screenA247400Block02880_02912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02880 screenA247400Boundary02912 screenA247400Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2880 screenA247400Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02912_02944 : List CellEndpoint := [
  ⟨4134282,4380136⟩,
  ⟨4134124,4379987⟩,
  ⟨4133967,4379837⟩,
  ⟨4133809,4379687⟩,
  ⟨4133651,4379538⟩,
  ⟨4133494,4379389⟩,
  ⟨4133337,4379239⟩,
  ⟨4133179,4379090⟩,
  ⟨4133022,4378940⟩,
  ⟨4132865,4378791⟩,
  ⟨4132707,4378642⟩,
  ⟨4132550,4378493⟩,
  ⟨4132393,4378344⟩,
  ⟨4132236,4378195⟩,
  ⟨4132079,4378046⟩,
  ⟨4131922,4377897⟩,
  ⟨4131765,4377748⟩,
  ⟨4131608,4377599⟩,
  ⟨4131451,4377450⟩,
  ⟨4131294,4377301⟩,
  ⟨4131138,4377152⟩,
  ⟨4130981,4377004⟩,
  ⟨4130824,4376855⟩,
  ⟨4130668,4376706⟩,
  ⟨4130511,4376558⟩,
  ⟨4130355,4376409⟩,
  ⟨4130198,4376261⟩,
  ⟨4130042,4376112⟩,
  ⟨4129885,4375964⟩,
  ⟨4129729,4375816⟩,
  ⟨4129573,4375667⟩,
  ⟨4129417,4375519⟩
]

theorem screenA247400Block02912_02944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02912 screenA247400Boundary02944 screenA247400Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2912 screenA247400Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02944_02976 : List CellEndpoint := [
  ⟨4129260,4375371⟩,
  ⟨4129104,4375223⟩,
  ⟨4128948,4375075⟩,
  ⟨4128792,4374927⟩,
  ⟨4128636,4374779⟩,
  ⟨4128480,4374631⟩,
  ⟨4128324,4374483⟩,
  ⟨4128168,4374335⟩,
  ⟨4128013,4374187⟩,
  ⟨4127857,4374039⟩,
  ⟨4127701,4373891⟩,
  ⟨4127546,4373744⟩,
  ⟨4127390,4373596⟩,
  ⟨4127234,4373448⟩,
  ⟨4127079,4373301⟩,
  ⟨4126923,4373153⟩,
  ⟨4126768,4373006⟩,
  ⟨4126613,4372858⟩,
  ⟨4126457,4372711⟩,
  ⟨4126302,4372564⟩,
  ⟨4126147,4372416⟩,
  ⟨4125992,4372269⟩,
  ⟨4125836,4372122⟩,
  ⟨4125681,4371975⟩,
  ⟨4125526,4371828⟩,
  ⟨4125371,4371681⟩,
  ⟨4125216,4371534⟩,
  ⟨4125061,4371387⟩,
  ⟨4124907,4371240⟩,
  ⟨4124752,4371093⟩,
  ⟨4124597,4370946⟩,
  ⟨4124442,4370799⟩
]

theorem screenA247400Block02944_02976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02944 screenA247400Boundary02976 screenA247400Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2944 screenA247400Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02976_03008 : List CellEndpoint := [
  ⟨4124288,4370652⟩,
  ⟨4124133,4370506⟩,
  ⟨4123978,4370359⟩,
  ⟨4123824,4370212⟩,
  ⟨4123669,4370066⟩,
  ⟨4123515,4369919⟩,
  ⟨4123361,4369773⟩,
  ⟨4123206,4369626⟩,
  ⟨4123052,4369480⟩,
  ⟨4122898,4369334⟩,
  ⟨4122743,4369187⟩,
  ⟨4122589,4369041⟩,
  ⟨4122435,4368895⟩,
  ⟨4122281,4368749⟩,
  ⟨4122127,4368603⟩,
  ⟨4121973,4368457⟩,
  ⟨4121819,4368310⟩,
  ⟨4121665,4368164⟩,
  ⟨4121511,4368019⟩,
  ⟨4121358,4367873⟩,
  ⟨4121204,4367727⟩,
  ⟨4121050,4367581⟩,
  ⟨4120897,4367435⟩,
  ⟨4120743,4367289⟩,
  ⟨4120589,4367144⟩,
  ⟨4120436,4366998⟩,
  ⟨4120282,4366852⟩,
  ⟨4120129,4366707⟩,
  ⟨4119976,4366561⟩,
  ⟨4119822,4366416⟩,
  ⟨4119669,4366271⟩,
  ⟨4119516,4366125⟩
]

theorem screenA247400Block02976_03008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02976 screenA247400Boundary03008 screenA247400Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2976 screenA247400Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03008_03040 : List CellEndpoint := [
  ⟨4119363,4365980⟩,
  ⟨4119210,4365835⟩,
  ⟨4119056,4365689⟩,
  ⟨4118903,4365544⟩,
  ⟨4118750,4365399⟩,
  ⟨4118597,4365254⟩,
  ⟨4118444,4365109⟩,
  ⟨4118292,4364964⟩,
  ⟨4118139,4364819⟩,
  ⟨4117986,4364674⟩,
  ⟨4117833,4364529⟩,
  ⟨4117681,4364384⟩,
  ⟨4117528,4364239⟩,
  ⟨4117375,4364094⟩,
  ⟨4117223,4363950⟩,
  ⟨4117070,4363805⟩,
  ⟨4116918,4363660⟩,
  ⟨4116765,4363516⟩,
  ⟨4116613,4363371⟩,
  ⟨4116461,4363227⟩,
  ⟨4116308,4363082⟩,
  ⟨4116156,4362938⟩,
  ⟨4116004,4362794⟩,
  ⟨4115852,4362649⟩,
  ⟨4115700,4362505⟩,
  ⟨4115548,4362361⟩,
  ⟨4115396,4362216⟩,
  ⟨4115244,4362072⟩,
  ⟨4115092,4361928⟩,
  ⟨4114940,4361784⟩,
  ⟨4114788,4361640⟩,
  ⟨4114636,4361496⟩
]

theorem screenA247400Block03008_03040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03008 screenA247400Boundary03040 screenA247400Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3008 screenA247400Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03040_03072 : List CellEndpoint := [
  ⟨4114485,4361352⟩,
  ⟨4114333,4361208⟩,
  ⟨4114181,4361064⟩,
  ⟨4114030,4360921⟩,
  ⟨4113878,4360777⟩,
  ⟨4113727,4360633⟩,
  ⟨4113575,4360489⟩,
  ⟨4113424,4360346⟩,
  ⟨4113272,4360202⟩,
  ⟨4113121,4360059⟩,
  ⟨4112970,4359915⟩,
  ⟨4112818,4359772⟩,
  ⟨4112667,4359628⟩,
  ⟨4112516,4359485⟩,
  ⟨4112365,4359341⟩,
  ⟨4112214,4359198⟩,
  ⟨4112063,4359055⟩,
  ⟨4111912,4358912⟩,
  ⟨4111761,4358769⟩,
  ⟨4111610,4358625⟩,
  ⟨4111459,4358482⟩,
  ⟨4111308,4358339⟩,
  ⟨4111158,4358196⟩,
  ⟨4111007,4358053⟩,
  ⟨4110856,4357910⟩,
  ⟨4110706,4357767⟩,
  ⟨4110555,4357625⟩,
  ⟨4110404,4357482⟩,
  ⟨4110254,4357339⟩,
  ⟨4110103,4357196⟩,
  ⟨4109953,4357054⟩,
  ⟨4109803,4356911⟩
]

theorem screenA247400Block03040_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03040 screenA247400Boundary03072 screenA247400Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3040 screenA247400Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02560_02624 : List CellEndpoint := screenA247400Rows02560_02592++screenA247400Rows02592_02624
theorem screenA247400Block02560_02624 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02560 screenA247400Boundary02624 screenA247400Rows02560_02624 :=
  screenA247400Block02560_02592.append screenA247400Block02592_02624

def screenA247400Rows02624_02688 : List CellEndpoint := screenA247400Rows02624_02656++screenA247400Rows02656_02688
theorem screenA247400Block02624_02688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02624 screenA247400Boundary02688 screenA247400Rows02624_02688 :=
  screenA247400Block02624_02656.append screenA247400Block02656_02688

def screenA247400Rows02560_02688 : List CellEndpoint := screenA247400Rows02560_02624++screenA247400Rows02624_02688
theorem screenA247400Block02560_02688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02560 screenA247400Boundary02688 screenA247400Rows02560_02688 :=
  screenA247400Block02560_02624.append screenA247400Block02624_02688

def screenA247400Rows02688_02752 : List CellEndpoint := screenA247400Rows02688_02720++screenA247400Rows02720_02752
theorem screenA247400Block02688_02752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02688 screenA247400Boundary02752 screenA247400Rows02688_02752 :=
  screenA247400Block02688_02720.append screenA247400Block02720_02752

def screenA247400Rows02752_02816 : List CellEndpoint := screenA247400Rows02752_02784++screenA247400Rows02784_02816
theorem screenA247400Block02752_02816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02752 screenA247400Boundary02816 screenA247400Rows02752_02816 :=
  screenA247400Block02752_02784.append screenA247400Block02784_02816

def screenA247400Rows02688_02816 : List CellEndpoint := screenA247400Rows02688_02752++screenA247400Rows02752_02816
theorem screenA247400Block02688_02816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02688 screenA247400Boundary02816 screenA247400Rows02688_02816 :=
  screenA247400Block02688_02752.append screenA247400Block02752_02816

def screenA247400Rows02560_02816 : List CellEndpoint := screenA247400Rows02560_02688++screenA247400Rows02688_02816
theorem screenA247400Block02560_02816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02560 screenA247400Boundary02816 screenA247400Rows02560_02816 :=
  screenA247400Block02560_02688.append screenA247400Block02688_02816

def screenA247400Rows02816_02880 : List CellEndpoint := screenA247400Rows02816_02848++screenA247400Rows02848_02880
theorem screenA247400Block02816_02880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02816 screenA247400Boundary02880 screenA247400Rows02816_02880 :=
  screenA247400Block02816_02848.append screenA247400Block02848_02880

def screenA247400Rows02880_02944 : List CellEndpoint := screenA247400Rows02880_02912++screenA247400Rows02912_02944
theorem screenA247400Block02880_02944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02880 screenA247400Boundary02944 screenA247400Rows02880_02944 :=
  screenA247400Block02880_02912.append screenA247400Block02912_02944

def screenA247400Rows02816_02944 : List CellEndpoint := screenA247400Rows02816_02880++screenA247400Rows02880_02944
theorem screenA247400Block02816_02944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02816 screenA247400Boundary02944 screenA247400Rows02816_02944 :=
  screenA247400Block02816_02880.append screenA247400Block02880_02944

def screenA247400Rows02944_03008 : List CellEndpoint := screenA247400Rows02944_02976++screenA247400Rows02976_03008
theorem screenA247400Block02944_03008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02944 screenA247400Boundary03008 screenA247400Rows02944_03008 :=
  screenA247400Block02944_02976.append screenA247400Block02976_03008

def screenA247400Rows03008_03072 : List CellEndpoint := screenA247400Rows03008_03040++screenA247400Rows03040_03072
theorem screenA247400Block03008_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03008 screenA247400Boundary03072 screenA247400Rows03008_03072 :=
  screenA247400Block03008_03040.append screenA247400Block03040_03072

def screenA247400Rows02944_03072 : List CellEndpoint := screenA247400Rows02944_03008++screenA247400Rows03008_03072
theorem screenA247400Block02944_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02944 screenA247400Boundary03072 screenA247400Rows02944_03072 :=
  screenA247400Block02944_03008.append screenA247400Block03008_03072

def screenA247400Rows02816_03072 : List CellEndpoint := screenA247400Rows02816_02944++screenA247400Rows02944_03072
theorem screenA247400Block02816_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02816 screenA247400Boundary03072 screenA247400Rows02816_03072 :=
  screenA247400Block02816_02944.append screenA247400Block02944_03072

def screenA247400Rows02560_03072 : List CellEndpoint := screenA247400Rows02560_02816++screenA247400Rows02816_03072
theorem screenA247400Block02560_03072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02560 screenA247400Boundary03072 screenA247400Rows02560_03072 :=
  screenA247400Block02560_02816.append screenA247400Block02816_03072

end V8.RealModel.ScreenGrid
