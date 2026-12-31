import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows02560_02592 : List CellEndpoint := [
  ⟨4276681,4515448⟩,
  ⟨4276507,4515283⟩,
  ⟨4276333,4515117⟩,
  ⟨4276159,4514952⟩,
  ⟨4275986,4514787⟩,
  ⟨4275812,4514621⟩,
  ⟨4275638,4514456⟩,
  ⟨4275465,4514291⟩,
  ⟨4275291,4514126⟩,
  ⟨4275118,4513961⟩,
  ⟨4274945,4513796⟩,
  ⟨4274771,4513631⟩,
  ⟨4274598,4513466⟩,
  ⟨4274425,4513301⟩,
  ⟨4274252,4513136⟩,
  ⟨4274079,4512972⟩,
  ⟨4273906,4512807⟩,
  ⟨4273733,4512643⟩,
  ⟨4273560,4512478⟩,
  ⟨4273387,4512314⟩,
  ⟨4273215,4512149⟩,
  ⟨4273042,4511985⟩,
  ⟨4272869,4511821⟩,
  ⟨4272697,4511656⟩,
  ⟨4272524,4511492⟩,
  ⟨4272352,4511328⟩,
  ⟨4272179,4511164⟩,
  ⟨4272007,4511000⟩,
  ⟨4271835,4510836⟩,
  ⟨4271663,4510672⟩,
  ⟨4271490,4510508⟩,
  ⟨4271318,4510345⟩
]

theorem screenA353500Block02560_02592 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02560 screenA353500Boundary02592 screenA353500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2560 screenA353500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02592_02624 : List CellEndpoint := [
  ⟨4271146,4510181⟩,
  ⟨4270974,4510017⟩,
  ⟨4270803,4509854⟩,
  ⟨4270631,4509690⟩,
  ⟨4270459,4509527⟩,
  ⟨4270287,4509363⟩,
  ⟨4270116,4509200⟩,
  ⟨4269944,4509036⟩,
  ⟨4269772,4508873⟩,
  ⟨4269601,4508710⟩,
  ⟨4269430,4508547⟩,
  ⟨4269258,4508384⟩,
  ⟨4269087,4508221⟩,
  ⟨4268916,4508058⟩,
  ⟨4268744,4507895⟩,
  ⟨4268573,4507732⟩,
  ⟨4268402,4507569⟩,
  ⟨4268231,4507407⟩,
  ⟨4268060,4507244⟩,
  ⟨4267889,4507081⟩,
  ⟨4267719,4506919⟩,
  ⟨4267548,4506756⟩,
  ⟨4267377,4506594⟩,
  ⟨4267207,4506431⟩,
  ⟨4267036,4506269⟩,
  ⟨4266865,4506107⟩,
  ⟨4266695,4505945⟩,
  ⟨4266525,4505782⟩,
  ⟨4266354,4505620⟩,
  ⟨4266184,4505458⟩,
  ⟨4266014,4505296⟩,
  ⟨4265843,4505134⟩
]

theorem screenA353500Block02592_02624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02592 screenA353500Boundary02624 screenA353500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2592 screenA353500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02624_02656 : List CellEndpoint := [
  ⟨4265673,4504972⟩,
  ⟨4265503,4504811⟩,
  ⟨4265333,4504649⟩,
  ⟨4265163,4504487⟩,
  ⟨4264993,4504325⟩,
  ⟨4264824,4504164⟩,
  ⟨4264654,4504002⟩,
  ⟨4264484,4503841⟩,
  ⟨4264315,4503679⟩,
  ⟨4264145,4503518⟩,
  ⟨4263975,4503357⟩,
  ⟨4263806,4503195⟩,
  ⟨4263636,4503034⟩,
  ⟨4263467,4502873⟩,
  ⟨4263298,4502712⟩,
  ⟨4263129,4502551⟩,
  ⟨4262959,4502390⟩,
  ⟨4262790,4502229⟩,
  ⟨4262621,4502068⟩,
  ⟨4262452,4501907⟩,
  ⟨4262283,4501746⟩,
  ⟨4262114,4501586⟩,
  ⟨4261946,4501425⟩,
  ⟨4261777,4501264⟩,
  ⟨4261608,4501104⟩,
  ⟨4261439,4500943⟩,
  ⟨4261271,4500783⟩,
  ⟨4261102,4500623⟩,
  ⟨4260934,4500462⟩,
  ⟨4260765,4500302⟩,
  ⟨4260597,4500142⟩,
  ⟨4260429,4499982⟩
]

theorem screenA353500Block02624_02656 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02624 screenA353500Boundary02656 screenA353500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2624 screenA353500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02656_02688 : List CellEndpoint := [
  ⟨4260260,4499822⟩,
  ⟨4260092,4499662⟩,
  ⟨4259924,4499502⟩,
  ⟨4259756,4499342⟩,
  ⟨4259588,4499182⟩,
  ⟨4259420,4499022⟩,
  ⟨4259252,4498862⟩,
  ⟨4259084,4498702⟩,
  ⟨4258916,4498543⟩,
  ⟨4258749,4498383⟩,
  ⟨4258581,4498224⟩,
  ⟨4258413,4498064⟩,
  ⟨4258246,4497905⟩,
  ⟨4258078,4497745⟩,
  ⟨4257911,4497586⟩,
  ⟨4257743,4497427⟩,
  ⟨4257576,4497267⟩,
  ⟨4257409,4497108⟩,
  ⟨4257241,4496949⟩,
  ⟨4257074,4496790⟩,
  ⟨4256907,4496631⟩,
  ⟨4256740,4496472⟩,
  ⟨4256573,4496313⟩,
  ⟨4256406,4496154⟩,
  ⟨4256239,4495996⟩,
  ⟨4256072,4495837⟩,
  ⟨4255905,4495678⟩,
  ⟨4255739,4495520⟩,
  ⟨4255572,4495361⟩,
  ⟨4255405,4495202⟩,
  ⟨4255239,4495044⟩,
  ⟨4255072,4494886⟩
]

theorem screenA353500Block02656_02688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02656 screenA353500Boundary02688 screenA353500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2656 screenA353500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02688_02720 : List CellEndpoint := [
  ⟨4254906,4494727⟩,
  ⟨4254740,4494569⟩,
  ⟨4254573,4494411⟩,
  ⟨4254407,4494252⟩,
  ⟨4254241,4494094⟩,
  ⟨4254075,4493936⟩,
  ⟨4253908,4493778⟩,
  ⟨4253742,4493620⟩,
  ⟨4253576,4493462⟩,
  ⟨4253410,4493304⟩,
  ⟨4253244,4493147⟩,
  ⟨4253079,4492989⟩,
  ⟨4252913,4492831⟩,
  ⟨4252747,4492673⟩,
  ⟨4252581,4492516⟩,
  ⟨4252416,4492358⟩,
  ⟨4252250,4492201⟩,
  ⟨4252085,4492043⟩,
  ⟨4251919,4491886⟩,
  ⟨4251754,4491729⟩,
  ⟨4251589,4491571⟩,
  ⟨4251423,4491414⟩,
  ⟨4251258,4491257⟩,
  ⟨4251093,4491100⟩,
  ⟨4250928,4490943⟩,
  ⟨4250763,4490786⟩,
  ⟨4250598,4490629⟩,
  ⟨4250433,4490472⟩,
  ⟨4250268,4490315⟩,
  ⟨4250103,4490158⟩,
  ⟨4249938,4490001⟩,
  ⟨4249774,4489845⟩
]

theorem screenA353500Block02688_02720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02688 screenA353500Boundary02720 screenA353500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2688 screenA353500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02720_02752 : List CellEndpoint := [
  ⟨4249609,4489688⟩,
  ⟨4249444,4489531⟩,
  ⟨4249280,4489375⟩,
  ⟨4249115,4489218⟩,
  ⟨4248951,4489062⟩,
  ⟨4248786,4488905⟩,
  ⟨4248622,4488749⟩,
  ⟨4248458,4488593⟩,
  ⟨4248293,4488436⟩,
  ⟨4248129,4488280⟩,
  ⟨4247965,4488124⟩,
  ⟨4247801,4487968⟩,
  ⟨4247637,4487812⟩,
  ⟨4247473,4487656⟩,
  ⟨4247309,4487500⟩,
  ⟨4247145,4487344⟩,
  ⟨4246981,4487188⟩,
  ⟨4246818,4487033⟩,
  ⟨4246654,4486877⟩,
  ⟨4246490,4486721⟩,
  ⟨4246327,4486566⟩,
  ⟨4246163,4486410⟩,
  ⟨4246000,4486255⟩,
  ⟨4245836,4486099⟩,
  ⟨4245673,4485944⟩,
  ⟨4245510,4485788⟩,
  ⟨4245346,4485633⟩,
  ⟨4245183,4485478⟩,
  ⟨4245020,4485323⟩,
  ⟨4244857,4485167⟩,
  ⟨4244694,4485012⟩,
  ⟨4244531,4484857⟩
]

theorem screenA353500Block02720_02752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02720 screenA353500Boundary02752 screenA353500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2720 screenA353500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02752_02784 : List CellEndpoint := [
  ⟨4244368,4484702⟩,
  ⟨4244205,4484547⟩,
  ⟨4244042,4484392⟩,
  ⟨4243879,4484238⟩,
  ⟨4243716,4484083⟩,
  ⟨4243554,4483928⟩,
  ⟨4243391,4483773⟩,
  ⟨4243229,4483619⟩,
  ⟨4243066,4483464⟩,
  ⟨4242904,4483310⟩,
  ⟨4242741,4483155⟩,
  ⟨4242579,4483001⟩,
  ⟨4242417,4482846⟩,
  ⟨4242254,4482692⟩,
  ⟨4242092,4482538⟩,
  ⟨4241930,4482384⟩,
  ⟨4241768,4482229⟩,
  ⟨4241606,4482075⟩,
  ⟨4241444,4481921⟩,
  ⟨4241282,4481767⟩,
  ⟨4241120,4481613⟩,
  ⟨4240958,4481459⟩,
  ⟨4240796,4481305⟩,
  ⟨4240635,4481152⟩,
  ⟨4240473,4480998⟩,
  ⟨4240311,4480844⟩,
  ⟨4240150,4480690⟩,
  ⟨4239988,4480537⟩,
  ⟨4239827,4480383⟩,
  ⟨4239665,4480230⟩,
  ⟨4239504,4480076⟩,
  ⟨4239343,4479923⟩
]

theorem screenA353500Block02752_02784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02752 screenA353500Boundary02784 screenA353500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2752 screenA353500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02784_02816 : List CellEndpoint := [
  ⟨4239181,4479769⟩,
  ⟨4239020,4479616⟩,
  ⟨4238859,4479463⟩,
  ⟨4238698,4479310⟩,
  ⟨4238537,4479156⟩,
  ⟨4238376,4479003⟩,
  ⟨4238215,4478850⟩,
  ⟨4238054,4478697⟩,
  ⟨4237893,4478544⟩,
  ⟨4237733,4478391⟩,
  ⟨4237572,4478239⟩,
  ⟨4237411,4478086⟩,
  ⟨4237250,4477933⟩,
  ⟨4237090,4477780⟩,
  ⟨4236929,4477628⟩,
  ⟨4236769,4477475⟩,
  ⟨4236608,4477322⟩,
  ⟨4236448,4477170⟩,
  ⟨4236288,4477017⟩,
  ⟨4236127,4476865⟩,
  ⟨4235967,4476713⟩,
  ⟨4235807,4476560⟩,
  ⟨4235647,4476408⟩,
  ⟨4235487,4476256⟩,
  ⟨4235327,4476104⟩,
  ⟨4235167,4475951⟩,
  ⟨4235007,4475799⟩,
  ⟨4234847,4475647⟩,
  ⟨4234687,4475495⟩,
  ⟨4234528,4475344⟩,
  ⟨4234368,4475192⟩,
  ⟨4234208,4475040⟩
]

theorem screenA353500Block02784_02816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02784 screenA353500Boundary02816 screenA353500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2784 screenA353500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02816_02848 : List CellEndpoint := [
  ⟨4234049,4474888⟩,
  ⟨4233889,4474736⟩,
  ⟨4233730,4474585⟩,
  ⟨4233570,4474433⟩,
  ⟨4233411,4474281⟩,
  ⟨4233251,4474130⟩,
  ⟨4233092,4473978⟩,
  ⟨4232933,4473827⟩,
  ⟨4232774,4473676⟩,
  ⟨4232615,4473524⟩,
  ⟨4232456,4473373⟩,
  ⟨4232296,4473222⟩,
  ⟨4232137,4473071⟩,
  ⟨4231979,4472919⟩,
  ⟨4231820,4472768⟩,
  ⟨4231661,4472617⟩,
  ⟨4231502,4472466⟩,
  ⟨4231343,4472315⟩,
  ⟨4231185,4472164⟩,
  ⟨4231026,4472014⟩,
  ⟨4230867,4471863⟩,
  ⟨4230709,4471712⟩,
  ⟨4230550,4471561⟩,
  ⟨4230392,4471411⟩,
  ⟨4230234,4471260⟩,
  ⟨4230075,4471110⟩,
  ⟨4229917,4470959⟩,
  ⟨4229759,4470809⟩,
  ⟨4229601,4470658⟩,
  ⟨4229442,4470508⟩,
  ⟨4229284,4470357⟩,
  ⟨4229126,4470207⟩
]

theorem screenA353500Block02816_02848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02816 screenA353500Boundary02848 screenA353500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2816 screenA353500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02848_02880 : List CellEndpoint := [
  ⟨4228968,4470057⟩,
  ⟨4228810,4469907⟩,
  ⟨4228653,4469757⟩,
  ⟨4228495,4469607⟩,
  ⟨4228337,4469457⟩,
  ⟨4228179,4469307⟩,
  ⟨4228022,4469157⟩,
  ⟨4227864,4469007⟩,
  ⟨4227706,4468857⟩,
  ⟨4227549,4468707⟩,
  ⟨4227391,4468557⟩,
  ⟨4227234,4468408⟩,
  ⟨4227077,4468258⟩,
  ⟨4226919,4468108⟩,
  ⟨4226762,4467959⟩,
  ⟨4226605,4467809⟩,
  ⟨4226447,4467660⟩,
  ⟨4226290,4467511⟩,
  ⟨4226133,4467361⟩,
  ⟨4225976,4467212⟩,
  ⟨4225819,4467063⟩,
  ⟨4225662,4466913⟩,
  ⟨4225505,4466764⟩,
  ⟨4225349,4466615⟩,
  ⟨4225192,4466466⟩,
  ⟨4225035,4466317⟩,
  ⟨4224878,4466168⟩,
  ⟨4224722,4466019⟩,
  ⟨4224565,4465870⟩,
  ⟨4224409,4465721⟩,
  ⟨4224252,4465573⟩,
  ⟨4224096,4465424⟩
]

theorem screenA353500Block02848_02880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02848 screenA353500Boundary02880 screenA353500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2848 screenA353500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02880_02912 : List CellEndpoint := [
  ⟨4223939,4465275⟩,
  ⟨4223783,4465126⟩,
  ⟨4223627,4464978⟩,
  ⟨4223470,4464829⟩,
  ⟨4223314,4464681⟩,
  ⟨4223158,4464532⟩,
  ⟨4223002,4464384⟩,
  ⟨4222846,4464236⟩,
  ⟨4222690,4464087⟩,
  ⟨4222534,4463939⟩,
  ⟨4222378,4463791⟩,
  ⟨4222222,4463643⟩,
  ⟨4222066,4463494⟩,
  ⟨4221911,4463346⟩,
  ⟨4221755,4463198⟩,
  ⟨4221599,4463050⟩,
  ⟨4221444,4462902⟩,
  ⟨4221288,4462754⟩,
  ⟨4221133,4462607⟩,
  ⟨4220977,4462459⟩,
  ⟨4220822,4462311⟩,
  ⟨4220666,4462163⟩,
  ⟨4220511,4462016⟩,
  ⟨4220356,4461868⟩,
  ⟨4220200,4461720⟩,
  ⟨4220045,4461573⟩,
  ⟨4219890,4461425⟩,
  ⟨4219735,4461278⟩,
  ⟨4219580,4461131⟩,
  ⟨4219425,4460983⟩,
  ⟨4219270,4460836⟩,
  ⟨4219115,4460689⟩
]

theorem screenA353500Block02880_02912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02880 screenA353500Boundary02912 screenA353500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2880 screenA353500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02912_02944 : List CellEndpoint := [
  ⟨4218960,4460542⟩,
  ⟨4218806,4460394⟩,
  ⟨4218651,4460247⟩,
  ⟨4218496,4460100⟩,
  ⟨4218342,4459953⟩,
  ⟨4218187,4459806⟩,
  ⟨4218032,4459659⟩,
  ⟨4217878,4459512⟩,
  ⟨4217723,4459366⟩,
  ⟨4217569,4459219⟩,
  ⟨4217415,4459072⟩,
  ⟨4217260,4458925⟩,
  ⟨4217106,4458779⟩,
  ⟨4216952,4458632⟩,
  ⟨4216798,4458485⟩,
  ⟨4216644,4458339⟩,
  ⟨4216489,4458192⟩,
  ⟨4216335,4458046⟩,
  ⟨4216181,4457900⟩,
  ⟨4216027,4457753⟩,
  ⟨4215874,4457607⟩,
  ⟨4215720,4457461⟩,
  ⟨4215566,4457315⟩,
  ⟨4215412,4457168⟩,
  ⟨4215259,4457022⟩,
  ⟨4215105,4456876⟩,
  ⟨4214951,4456730⟩,
  ⟨4214798,4456584⟩,
  ⟨4214644,4456438⟩,
  ⟨4214491,4456292⟩,
  ⟨4214337,4456147⟩,
  ⟨4214184,4456001⟩
]

theorem screenA353500Block02912_02944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02912 screenA353500Boundary02944 screenA353500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2912 screenA353500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02944_02976 : List CellEndpoint := [
  ⟨4214031,4455855⟩,
  ⟨4213877,4455709⟩,
  ⟨4213724,4455564⟩,
  ⟨4213571,4455418⟩,
  ⟨4213418,4455273⟩,
  ⟨4213265,4455127⟩,
  ⟨4213112,4454982⟩,
  ⟨4212959,4454836⟩,
  ⟨4212806,4454691⟩,
  ⟨4212653,4454545⟩,
  ⟨4212500,4454400⟩,
  ⟨4212347,4454255⟩,
  ⟨4212194,4454110⟩,
  ⟨4212042,4453965⟩,
  ⟨4211889,4453819⟩,
  ⟨4211736,4453674⟩,
  ⟨4211584,4453529⟩,
  ⟨4211431,4453384⟩,
  ⟨4211279,4453239⟩,
  ⟨4211126,4453094⟩,
  ⟨4210974,4452950⟩,
  ⟨4210822,4452805⟩,
  ⟨4210669,4452660⟩,
  ⟨4210517,4452515⟩,
  ⟨4210365,4452371⟩,
  ⟨4210213,4452226⟩,
  ⟨4210061,4452081⟩,
  ⟨4209909,4451937⟩,
  ⟨4209757,4451792⟩,
  ⟨4209605,4451648⟩,
  ⟨4209453,4451504⟩,
  ⟨4209301,4451359⟩
]

theorem screenA353500Block02944_02976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02944 screenA353500Boundary02976 screenA353500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2944 screenA353500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02976_03008 : List CellEndpoint := [
  ⟨4209149,4451215⟩,
  ⟨4208997,4451071⟩,
  ⟨4208845,4450926⟩,
  ⟨4208694,4450782⟩,
  ⟨4208542,4450638⟩,
  ⟨4208391,4450494⟩,
  ⟨4208239,4450350⟩,
  ⟨4208087,4450206⟩,
  ⟨4207936,4450062⟩,
  ⟨4207785,4449918⟩,
  ⟨4207633,4449774⟩,
  ⟨4207482,4449630⟩,
  ⟨4207331,4449487⟩,
  ⟨4207179,4449343⟩,
  ⟨4207028,4449199⟩,
  ⟨4206877,4449055⟩,
  ⟨4206726,4448912⟩,
  ⟨4206575,4448768⟩,
  ⟨4206424,4448625⟩,
  ⟨4206273,4448481⟩,
  ⟨4206122,4448338⟩,
  ⟨4205971,4448194⟩,
  ⟨4205820,4448051⟩,
  ⟨4205669,4447908⟩,
  ⟨4205519,4447765⟩,
  ⟨4205368,4447621⟩,
  ⟨4205217,4447478⟩,
  ⟨4205067,4447335⟩,
  ⟨4204916,4447192⟩,
  ⟨4204766,4447049⟩,
  ⟨4204615,4446906⟩,
  ⟨4204465,4446763⟩
]

theorem screenA353500Block02976_03008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02976 screenA353500Boundary03008 screenA353500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 2976 screenA353500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03008_03040 : List CellEndpoint := [
  ⟨4204314,4446620⟩,
  ⟨4204164,4446477⟩,
  ⟨4204014,4446334⟩,
  ⟨4203864,4446191⟩,
  ⟨4203713,4446049⟩,
  ⟨4203563,4445906⟩,
  ⟨4203413,4445763⟩,
  ⟨4203263,4445621⟩,
  ⟨4203113,4445478⟩,
  ⟨4202963,4445336⟩,
  ⟨4202813,4445193⟩,
  ⟨4202663,4445051⟩,
  ⟨4202513,4444908⟩,
  ⟨4202364,4444766⟩,
  ⟨4202214,4444624⟩,
  ⟨4202064,4444481⟩,
  ⟨4201915,4444339⟩,
  ⟨4201765,4444197⟩,
  ⟨4201615,4444055⟩,
  ⟨4201466,4443913⟩,
  ⟨4201316,4443771⟩,
  ⟨4201167,4443629⟩,
  ⟨4201018,4443487⟩,
  ⟨4200868,4443345⟩,
  ⟨4200719,4443203⟩,
  ⟨4200570,4443061⟩,
  ⟨4200420,4442919⟩,
  ⟨4200271,4442777⟩,
  ⟨4200122,4442636⟩,
  ⟨4199973,4442494⟩,
  ⟨4199824,4442352⟩,
  ⟨4199675,4442211⟩
]

theorem screenA353500Block03008_03040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03008 screenA353500Boundary03040 screenA353500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3008 screenA353500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows03040_03072 : List CellEndpoint := [
  ⟨4199526,4442069⟩,
  ⟨4199377,4441928⟩,
  ⟨4199228,4441786⟩,
  ⟨4199079,4441645⟩,
  ⟨4198931,4441504⟩,
  ⟨4198782,4441362⟩,
  ⟨4198633,4441221⟩,
  ⟨4198485,4441080⟩,
  ⟨4198336,4440939⟩,
  ⟨4198188,4440797⟩,
  ⟨4198039,4440656⟩,
  ⟨4197891,4440515⟩,
  ⟨4197742,4440374⟩,
  ⟨4197594,4440233⟩,
  ⟨4197445,4440092⟩,
  ⟨4197297,4439951⟩,
  ⟨4197149,4439810⟩,
  ⟨4197001,4439670⟩,
  ⟨4196853,4439529⟩,
  ⟨4196704,4439388⟩,
  ⟨4196556,4439247⟩,
  ⟨4196408,4439107⟩,
  ⟨4196260,4438966⟩,
  ⟨4196112,4438825⟩,
  ⟨4195965,4438685⟩,
  ⟨4195817,4438544⟩,
  ⟨4195669,4438404⟩,
  ⟨4195521,4438264⟩,
  ⟨4195373,4438123⟩,
  ⟨4195226,4437983⟩,
  ⟨4195078,4437843⟩,
  ⟨4194930,4437702⟩
]

theorem screenA353500Block03040_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03040 screenA353500Boundary03072 screenA353500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 3040 screenA353500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows02560_02624 : List CellEndpoint := screenA353500Rows02560_02592++screenA353500Rows02592_02624
theorem screenA353500Block02560_02624 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02560 screenA353500Boundary02624 screenA353500Rows02560_02624 :=
  screenA353500Block02560_02592.append screenA353500Block02592_02624

def screenA353500Rows02624_02688 : List CellEndpoint := screenA353500Rows02624_02656++screenA353500Rows02656_02688
theorem screenA353500Block02624_02688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02624 screenA353500Boundary02688 screenA353500Rows02624_02688 :=
  screenA353500Block02624_02656.append screenA353500Block02656_02688

def screenA353500Rows02560_02688 : List CellEndpoint := screenA353500Rows02560_02624++screenA353500Rows02624_02688
theorem screenA353500Block02560_02688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02560 screenA353500Boundary02688 screenA353500Rows02560_02688 :=
  screenA353500Block02560_02624.append screenA353500Block02624_02688

def screenA353500Rows02688_02752 : List CellEndpoint := screenA353500Rows02688_02720++screenA353500Rows02720_02752
theorem screenA353500Block02688_02752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02688 screenA353500Boundary02752 screenA353500Rows02688_02752 :=
  screenA353500Block02688_02720.append screenA353500Block02720_02752

def screenA353500Rows02752_02816 : List CellEndpoint := screenA353500Rows02752_02784++screenA353500Rows02784_02816
theorem screenA353500Block02752_02816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02752 screenA353500Boundary02816 screenA353500Rows02752_02816 :=
  screenA353500Block02752_02784.append screenA353500Block02784_02816

def screenA353500Rows02688_02816 : List CellEndpoint := screenA353500Rows02688_02752++screenA353500Rows02752_02816
theorem screenA353500Block02688_02816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02688 screenA353500Boundary02816 screenA353500Rows02688_02816 :=
  screenA353500Block02688_02752.append screenA353500Block02752_02816

def screenA353500Rows02560_02816 : List CellEndpoint := screenA353500Rows02560_02688++screenA353500Rows02688_02816
theorem screenA353500Block02560_02816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02560 screenA353500Boundary02816 screenA353500Rows02560_02816 :=
  screenA353500Block02560_02688.append screenA353500Block02688_02816

def screenA353500Rows02816_02880 : List CellEndpoint := screenA353500Rows02816_02848++screenA353500Rows02848_02880
theorem screenA353500Block02816_02880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02816 screenA353500Boundary02880 screenA353500Rows02816_02880 :=
  screenA353500Block02816_02848.append screenA353500Block02848_02880

def screenA353500Rows02880_02944 : List CellEndpoint := screenA353500Rows02880_02912++screenA353500Rows02912_02944
theorem screenA353500Block02880_02944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02880 screenA353500Boundary02944 screenA353500Rows02880_02944 :=
  screenA353500Block02880_02912.append screenA353500Block02912_02944

def screenA353500Rows02816_02944 : List CellEndpoint := screenA353500Rows02816_02880++screenA353500Rows02880_02944
theorem screenA353500Block02816_02944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02816 screenA353500Boundary02944 screenA353500Rows02816_02944 :=
  screenA353500Block02816_02880.append screenA353500Block02880_02944

def screenA353500Rows02944_03008 : List CellEndpoint := screenA353500Rows02944_02976++screenA353500Rows02976_03008
theorem screenA353500Block02944_03008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02944 screenA353500Boundary03008 screenA353500Rows02944_03008 :=
  screenA353500Block02944_02976.append screenA353500Block02976_03008

def screenA353500Rows03008_03072 : List CellEndpoint := screenA353500Rows03008_03040++screenA353500Rows03040_03072
theorem screenA353500Block03008_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary03008 screenA353500Boundary03072 screenA353500Rows03008_03072 :=
  screenA353500Block03008_03040.append screenA353500Block03040_03072

def screenA353500Rows02944_03072 : List CellEndpoint := screenA353500Rows02944_03008++screenA353500Rows03008_03072
theorem screenA353500Block02944_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02944 screenA353500Boundary03072 screenA353500Rows02944_03072 :=
  screenA353500Block02944_03008.append screenA353500Block03008_03072

def screenA353500Rows02816_03072 : List CellEndpoint := screenA353500Rows02816_02944++screenA353500Rows02944_03072
theorem screenA353500Block02816_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02816 screenA353500Boundary03072 screenA353500Rows02816_03072 :=
  screenA353500Block02816_02944.append screenA353500Block02944_03072

def screenA353500Rows02560_03072 : List CellEndpoint := screenA353500Rows02560_02816++screenA353500Rows02816_03072
theorem screenA353500Block02560_03072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary02560 screenA353500Boundary03072 screenA353500Rows02560_03072 :=
  screenA353500Block02560_02816.append screenA353500Block02816_03072

end V8.RealModel.ScreenGrid
