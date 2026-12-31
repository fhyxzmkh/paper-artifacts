import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows01536_01568 : List CellEndpoint := [
  ⟨4246221,4486587⟩,
  ⟨4245929,4486309⟩,
  ⟨4245638,4486032⟩,
  ⟨4245347,4485755⟩,
  ⟨4245055,4485478⟩,
  ⟨4244764,4485201⟩,
  ⟨4244474,4484925⟩,
  ⟨4244183,4484648⟩,
  ⟨4243893,4484372⟩,
  ⟨4243602,4484096⟩,
  ⟨4243312,4483820⟩,
  ⟨4243022,4483544⟩,
  ⟨4242733,4483268⟩,
  ⟨4242443,4482993⟩,
  ⟨4242154,4482717⟩,
  ⟨4241865,4482442⟩,
  ⟨4241575,4482167⟩,
  ⟨4241287,4481892⟩,
  ⟨4240998,4481618⟩,
  ⟨4240709,4481343⟩,
  ⟨4240421,4481069⟩,
  ⟨4240133,4480795⟩,
  ⟨4239845,4480520⟩,
  ⟨4239557,4480247⟩,
  ⟨4239269,4479973⟩,
  ⟨4238981,4479699⟩,
  ⟨4238694,4479426⟩,
  ⟨4238407,4479153⟩,
  ⟨4238120,4478880⟩,
  ⟨4237833,4478607⟩,
  ⟨4237546,4478334⟩,
  ⟨4237259,4478061⟩
]

theorem screenA118500Block01536_01568 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01536 screenA118500Boundary01568 screenA118500Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1536 screenA118500Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01568_01600 : List CellEndpoint := [
  ⟨4236973,4477789⟩,
  ⟨4236687,4477517⟩,
  ⟨4236401,4477244⟩,
  ⟨4236115,4476972⟩,
  ⟨4235829,4476701⟩,
  ⟨4235544,4476429⟩,
  ⟨4235258,4476157⟩,
  ⟨4234973,4475886⟩,
  ⟨4234688,4475615⟩,
  ⟨4234403,4475344⟩,
  ⟨4234118,4475073⟩,
  ⟨4233834,4474802⟩,
  ⟨4233549,4474532⟩,
  ⟨4233265,4474261⟩,
  ⟨4232981,4473991⟩,
  ⟨4232697,4473721⟩,
  ⟨4232413,4473451⟩,
  ⟨4232129,4473181⟩,
  ⟨4231846,4472912⟩,
  ⟨4231563,4472642⟩,
  ⟨4231279,4472373⟩,
  ⟨4230996,4472104⟩,
  ⟨4230714,4471835⟩,
  ⟨4230431,4471566⟩,
  ⟨4230148,4471297⟩,
  ⟨4229866,4471029⟩,
  ⟨4229584,4470760⟩,
  ⟨4229302,4470492⟩,
  ⟨4229020,4470224⟩,
  ⟨4228738,4469956⟩,
  ⟨4228457,4469688⟩,
  ⟨4228175,4469420⟩
]

theorem screenA118500Block01568_01600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01568 screenA118500Boundary01600 screenA118500Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1568 screenA118500Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01600_01632 : List CellEndpoint := [
  ⟨4227894,4469153⟩,
  ⟨4227613,4468886⟩,
  ⟨4227332,4468619⟩,
  ⟨4227051,4468351⟩,
  ⟨4226771,4468085⟩,
  ⟨4226490,4467818⟩,
  ⟨4226210,4467551⟩,
  ⟨4225930,4467285⟩,
  ⟨4225650,4467019⟩,
  ⟨4225370,4466753⟩,
  ⟨4225091,4466487⟩,
  ⟨4224811,4466221⟩,
  ⟨4224532,4465955⟩,
  ⟨4224253,4465690⟩,
  ⟨4223974,4465424⟩,
  ⟨4223695,4465159⟩,
  ⟨4223416,4464894⟩,
  ⟨4223137,4464629⟩,
  ⟨4222859,4464364⟩,
  ⟨4222581,4464100⟩,
  ⟨4222303,4463835⟩,
  ⟨4222025,4463571⟩,
  ⟨4221747,4463307⟩,
  ⟨4221469,4463043⟩,
  ⟨4221192,4462779⟩,
  ⟨4220915,4462515⟩,
  ⟨4220637,4462252⟩,
  ⟨4220360,4461988⟩,
  ⟨4220084,4461725⟩,
  ⟨4219807,4461462⟩,
  ⟨4219530,4461199⟩,
  ⟨4219254,4460936⟩
]

theorem screenA118500Block01600_01632 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01600 screenA118500Boundary01632 screenA118500Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1600 screenA118500Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01632_01664 : List CellEndpoint := [
  ⟨4218978,4460673⟩,
  ⟨4218702,4460411⟩,
  ⟨4218426,4460148⟩,
  ⟨4218150,4459886⟩,
  ⟨4217874,4459624⟩,
  ⟨4217599,4459362⟩,
  ⟨4217323,4459100⟩,
  ⟨4217048,4458839⟩,
  ⟨4216773,4458577⟩,
  ⟨4216498,4458316⟩,
  ⟨4216224,4458054⟩,
  ⟨4215949,4457793⟩,
  ⟨4215675,4457532⟩,
  ⟨4215400,4457272⟩,
  ⟨4215126,4457011⟩,
  ⟨4214852,4456751⟩,
  ⟨4214578,4456490⟩,
  ⟨4214305,4456230⟩,
  ⟨4214031,4455970⟩,
  ⟨4213758,4455710⟩,
  ⟨4213485,4455450⟩,
  ⟨4213212,4455191⟩,
  ⟨4212939,4454931⟩,
  ⟨4212666,4454672⟩,
  ⟨4212393,4454412⟩,
  ⟨4212121,4454153⟩,
  ⟨4211848,4453894⟩,
  ⟨4211576,4453636⟩,
  ⟨4211304,4453377⟩,
  ⟨4211032,4453119⟩,
  ⟨4210761,4452860⟩,
  ⟨4210489,4452602⟩
]

theorem screenA118500Block01632_01664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01632 screenA118500Boundary01664 screenA118500Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1632 screenA118500Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01664_01696 : List CellEndpoint := [
  ⟨4210218,4452344⟩,
  ⟨4209946,4452086⟩,
  ⟨4209675,4451828⟩,
  ⟨4209404,4451571⟩,
  ⟨4209133,4451313⟩,
  ⟨4208862,4451056⟩,
  ⟨4208592,4450798⟩,
  ⟨4208322,4450541⟩,
  ⟨4208051,4450284⟩,
  ⟨4207781,4450028⟩,
  ⟨4207511,4449771⟩,
  ⟨4207241,4449514⟩,
  ⟨4206972,4449258⟩,
  ⟨4206702,4449002⟩,
  ⟨4206433,4448746⟩,
  ⟨4206163,4448490⟩,
  ⟨4205894,4448234⟩,
  ⟨4205625,4447978⟩,
  ⟨4205356,4447723⟩,
  ⟨4205088,4447467⟩,
  ⟨4204819,4447212⟩,
  ⟨4204551,4446957⟩,
  ⟨4204283,4446702⟩,
  ⟨4204015,4446447⟩,
  ⟨4203747,4446192⟩,
  ⟨4203479,4445938⟩,
  ⟨4203211,4445683⟩,
  ⟨4202944,4445429⟩,
  ⟨4202676,4445175⟩,
  ⟨4202409,4444921⟩,
  ⟨4202142,4444667⟩,
  ⟨4201875,4444413⟩
]

theorem screenA118500Block01664_01696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01664 screenA118500Boundary01696 screenA118500Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1664 screenA118500Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01696_01728 : List CellEndpoint := [
  ⟨4201608,4444159⟩,
  ⟨4201341,4443906⟩,
  ⟨4201075,4443652⟩,
  ⟨4200808,4443399⟩,
  ⟨4200542,4443146⟩,
  ⟨4200276,4442893⟩,
  ⟨4200010,4442640⟩,
  ⟨4199744,4442388⟩,
  ⟨4199479,4442135⟩,
  ⟨4199213,4441883⟩,
  ⟨4198948,4441630⟩,
  ⟨4198682,4441378⟩,
  ⟨4198417,4441126⟩,
  ⟨4198152,4440874⟩,
  ⟨4197887,4440623⟩,
  ⟨4197623,4440371⟩,
  ⟨4197358,4440120⟩,
  ⟨4197094,4439868⟩,
  ⟨4196829,4439617⟩,
  ⟨4196565,4439366⟩,
  ⟨4196301,4439115⟩,
  ⟨4196037,4438864⟩,
  ⟨4195773,4438613⟩,
  ⟨4195510,4438363⟩,
  ⟨4195246,4438113⟩,
  ⟨4194983,4437862⟩,
  ⟨4194720,4437612⟩,
  ⟨4194457,4437362⟩,
  ⟨4194194,4437112⟩,
  ⟨4193931,4436862⟩,
  ⟨4193669,4436613⟩,
  ⟨4193406,4436363⟩
]

theorem screenA118500Block01696_01728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01696 screenA118500Boundary01728 screenA118500Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1696 screenA118500Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01728_01760 : List CellEndpoint := [
  ⟨4193144,4436114⟩,
  ⟨4192881,4435865⟩,
  ⟨4192619,4435616⟩,
  ⟨4192357,4435367⟩,
  ⟨4192096,4435118⟩,
  ⟨4191834,4434869⟩,
  ⟨4191572,4434621⟩,
  ⟨4191311,4434372⟩,
  ⟨4191050,4434124⟩,
  ⟨4190789,4433876⟩,
  ⟨4190528,4433628⟩,
  ⟨4190267,4433380⟩,
  ⟨4190006,4433132⟩,
  ⟨4189745,4432884⟩,
  ⟨4189485,4432637⟩,
  ⟨4189225,4432390⟩,
  ⟨4188964,4432142⟩,
  ⟨4188704,4431895⟩,
  ⟨4188444,4431648⟩,
  ⟨4188185,4431401⟩,
  ⟨4187925,4431154⟩,
  ⟨4187665,4430908⟩,
  ⟨4187406,4430661⟩,
  ⟨4187147,4430415⟩,
  ⟨4186888,4430169⟩,
  ⟨4186629,4429923⟩,
  ⟨4186370,4429677⟩,
  ⟨4186111,4429431⟩,
  ⟨4185852,4429185⟩,
  ⟨4185594,4428940⟩,
  ⟨4185336,4428694⟩,
  ⟨4185077,4428449⟩
]

theorem screenA118500Block01728_01760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01728 screenA118500Boundary01760 screenA118500Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1728 screenA118500Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01760_01792 : List CellEndpoint := [
  ⟨4184819,4428203⟩,
  ⟨4184562,4427958⟩,
  ⟨4184304,4427713⟩,
  ⟨4184046,4427469⟩,
  ⟨4183789,4427224⟩,
  ⟨4183531,4426979⟩,
  ⟨4183274,4426735⟩,
  ⟨4183017,4426491⟩,
  ⟨4182760,4426246⟩,
  ⟨4182503,4426002⟩,
  ⟨4182246,4425758⟩,
  ⟨4181989,4425514⟩,
  ⟨4181733,4425271⟩,
  ⟨4181477,4425027⟩,
  ⟨4181220,4424784⟩,
  ⟨4180964,4424540⟩,
  ⟨4180708,4424297⟩,
  ⟨4180452,4424054⟩,
  ⟨4180197,4423811⟩,
  ⟨4179941,4423568⟩,
  ⟨4179686,4423326⟩,
  ⟨4179430,4423083⟩,
  ⟨4179175,4422841⟩,
  ⟨4178920,4422598⟩,
  ⟨4178665,4422356⟩,
  ⟨4178410,4422114⟩,
  ⟨4178156,4421872⟩,
  ⟨4177901,4421630⟩,
  ⟨4177647,4421388⟩,
  ⟨4177393,4421147⟩,
  ⟨4177138,4420905⟩,
  ⟨4176884,4420664⟩
]

theorem screenA118500Block01760_01792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01760 screenA118500Boundary01792 screenA118500Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1760 screenA118500Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01792_01824 : List CellEndpoint := [
  ⟨4176630,4420423⟩,
  ⟨4176377,4420182⟩,
  ⟨4176123,4419941⟩,
  ⟨4175869,4419700⟩,
  ⟨4175616,4419459⟩,
  ⟨4175363,4419219⟩,
  ⟨4175110,4418978⟩,
  ⟨4174857,4418738⟩,
  ⟨4174604,4418497⟩,
  ⟨4174351,4418257⟩,
  ⟨4174098,4418017⟩,
  ⟨4173846,4417777⟩,
  ⟨4173593,4417538⟩,
  ⟨4173341,4417298⟩,
  ⟨4173089,4417058⟩,
  ⟨4172837,4416819⟩,
  ⟨4172585,4416580⟩,
  ⟨4172333,4416341⟩,
  ⟨4172082,4416102⟩,
  ⟨4171830,4415863⟩,
  ⟨4171579,4415624⟩,
  ⟨4171328,4415385⟩,
  ⟨4171077,4415147⟩,
  ⟨4170826,4414908⟩,
  ⟨4170575,4414670⟩,
  ⟨4170324,4414432⟩,
  ⟨4170073,4414194⟩,
  ⟨4169823,4413956⟩,
  ⟨4169572,4413718⟩,
  ⟨4169322,4413480⟩,
  ⟨4169072,4413242⟩,
  ⟨4168822,4413005⟩
]

theorem screenA118500Block01792_01824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01792 screenA118500Boundary01824 screenA118500Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1792 screenA118500Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01824_01856 : List CellEndpoint := [
  ⟨4168572,4412768⟩,
  ⟨4168322,4412530⟩,
  ⟨4168073,4412293⟩,
  ⟨4167823,4412056⟩,
  ⟨4167574,4411819⟩,
  ⟨4167324,4411583⟩,
  ⟨4167075,4411346⟩,
  ⟨4166826,4411109⟩,
  ⟨4166577,4410873⟩,
  ⟨4166329,4410637⟩,
  ⟨4166080,4410400⟩,
  ⟨4165831,4410164⟩,
  ⟨4165583,4409928⟩,
  ⟨4165335,4409693⟩,
  ⟨4165086,4409457⟩,
  ⟨4164838,4409221⟩,
  ⟨4164590,4408986⟩,
  ⟨4164343,4408750⟩,
  ⟨4164095,4408515⟩,
  ⟨4163847,4408280⟩,
  ⟨4163600,4408045⟩,
  ⟨4163353,4407810⟩,
  ⟨4163105,4407575⟩,
  ⟨4162858,4407341⟩,
  ⟨4162611,4407106⟩,
  ⟨4162365,4406872⟩,
  ⟨4162118,4406637⟩,
  ⟨4161871,4406403⟩,
  ⟨4161625,4406169⟩,
  ⟨4161378,4405935⟩,
  ⟨4161132,4405701⟩,
  ⟨4160886,4405467⟩
]

theorem screenA118500Block01824_01856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01824 screenA118500Boundary01856 screenA118500Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1824 screenA118500Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01856_01888 : List CellEndpoint := [
  ⟨4160640,4405234⟩,
  ⟨4160394,4405000⟩,
  ⟨4160148,4404767⟩,
  ⟨4159903,4404533⟩,
  ⟨4159657,4404300⟩,
  ⟨4159412,4404067⟩,
  ⟨4159166,4403834⟩,
  ⟨4158921,4403601⟩,
  ⟨4158676,4403369⟩,
  ⟨4158431,4403136⟩,
  ⟨4158186,4402904⟩,
  ⟨4157942,4402671⟩,
  ⟨4157697,4402439⟩,
  ⟨4157453,4402207⟩,
  ⟨4157208,4401975⟩,
  ⟨4156964,4401743⟩,
  ⟨4156720,4401511⟩,
  ⟨4156476,4401279⟩,
  ⟨4156232,4401048⟩,
  ⟨4155988,4400816⟩,
  ⟨4155745,4400585⟩,
  ⟨4155501,4400354⟩,
  ⟨4155258,4400122⟩,
  ⟨4155014,4399891⟩,
  ⟨4154771,4399660⟩,
  ⟨4154528,4399430⟩,
  ⟨4154285,4399199⟩,
  ⟨4154042,4398968⟩,
  ⟨4153800,4398738⟩,
  ⟨4153557,4398507⟩,
  ⟨4153315,4398277⟩,
  ⟨4153072,4398047⟩
]

theorem screenA118500Block01856_01888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01856 screenA118500Boundary01888 screenA118500Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1856 screenA118500Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01888_01920 : List CellEndpoint := [
  ⟨4152830,4397817⟩,
  ⟨4152588,4397587⟩,
  ⟨4152346,4397357⟩,
  ⟨4152104,4397128⟩,
  ⟨4151862,4396898⟩,
  ⟨4151620,4396669⟩,
  ⟨4151379,4396439⟩,
  ⟨4151137,4396210⟩,
  ⟨4150896,4395981⟩,
  ⟨4150655,4395752⟩,
  ⟨4150414,4395523⟩,
  ⟨4150173,4395294⟩,
  ⟨4149932,4395065⟩,
  ⟨4149691,4394837⟩,
  ⟨4149450,4394608⟩,
  ⟨4149210,4394380⟩,
  ⟨4148970,4394151⟩,
  ⟨4148729,4393923⟩,
  ⟨4148489,4393695⟩,
  ⟨4148249,4393467⟩,
  ⟨4148009,4393239⟩,
  ⟨4147769,4393012⟩,
  ⟨4147529,4392784⟩,
  ⟨4147290,4392557⟩,
  ⟨4147050,4392329⟩,
  ⟨4146811,4392102⟩,
  ⟨4146572,4391875⟩,
  ⟨4146332,4391648⟩,
  ⟨4146093,4391421⟩,
  ⟨4145854,4391194⟩,
  ⟨4145615,4390967⟩,
  ⟨4145377,4390740⟩
]

theorem screenA118500Block01888_01920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01888 screenA118500Boundary01920 screenA118500Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1888 screenA118500Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01920_01952 : List CellEndpoint := [
  ⟨4145138,4390514⟩,
  ⟨4144900,4390287⟩,
  ⟨4144661,4390061⟩,
  ⟨4144423,4389835⟩,
  ⟨4144185,4389609⟩,
  ⟨4143947,4389383⟩,
  ⟨4143709,4389157⟩,
  ⟨4143471,4388931⟩,
  ⟨4143233,4388705⟩,
  ⟨4142996,4388480⟩,
  ⟨4142758,4388254⟩,
  ⟨4142521,4388029⟩,
  ⟨4142283,4387804⟩,
  ⟨4142046,4387578⟩,
  ⟨4141809,4387353⟩,
  ⟨4141572,4387128⟩,
  ⟨4141335,4386904⟩,
  ⟨4141099,4386679⟩,
  ⟨4140862,4386454⟩,
  ⟨4140625,4386230⟩,
  ⟨4140389,4386005⟩,
  ⟨4140153,4385781⟩,
  ⟨4139917,4385557⟩,
  ⟨4139681,4385333⟩,
  ⟨4139445,4385109⟩,
  ⟨4139209,4384885⟩,
  ⟨4138973,4384661⟩,
  ⟨4138737,4384437⟩,
  ⟨4138502,4384214⟩,
  ⟨4138266,4383990⟩,
  ⟨4138031,4383767⟩,
  ⟨4137796,4383544⟩
]

theorem screenA118500Block01920_01952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01920 screenA118500Boundary01952 screenA118500Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1920 screenA118500Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01952_01984 : List CellEndpoint := [
  ⟨4137561,4383320⟩,
  ⟨4137326,4383097⟩,
  ⟨4137091,4382874⟩,
  ⟨4136856,4382652⟩,
  ⟨4136621,4382429⟩,
  ⟨4136387,4382206⟩,
  ⟨4136152,4381984⟩,
  ⟨4135918,4381761⟩,
  ⟨4135684,4381539⟩,
  ⟨4135450,4381317⟩,
  ⟨4135216,4381095⟩,
  ⟨4134982,4380872⟩,
  ⟨4134748,4380651⟩,
  ⟨4134514,4380429⟩,
  ⟨4134281,4380207⟩,
  ⟨4134047,4379985⟩,
  ⟨4133814,4379764⟩,
  ⟨4133581,4379542⟩,
  ⟨4133347,4379321⟩,
  ⟨4133114,4379100⟩,
  ⟨4132881,4378879⟩,
  ⟨4132649,4378658⟩,
  ⟨4132416,4378437⟩,
  ⟨4132183,4378216⟩,
  ⟨4131951,4377995⟩,
  ⟨4131718,4377775⟩,
  ⟨4131486,4377554⟩,
  ⟨4131254,4377334⟩,
  ⟨4131022,4377114⟩,
  ⟨4130790,4376893⟩,
  ⟨4130558,4376673⟩,
  ⟨4130326,4376453⟩
]

theorem screenA118500Block01952_01984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01952 screenA118500Boundary01984 screenA118500Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1952 screenA118500Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01984_02016 : List CellEndpoint := [
  ⟨4130094,4376234⟩,
  ⟨4129863,4376014⟩,
  ⟨4129631,4375794⟩,
  ⟨4129400,4375574⟩,
  ⟨4129168,4375355⟩,
  ⟨4128937,4375136⟩,
  ⟨4128706,4374916⟩,
  ⟨4128475,4374697⟩,
  ⟨4128244,4374478⟩,
  ⟨4128014,4374259⟩,
  ⟨4127783,4374040⟩,
  ⟨4127553,4373821⟩,
  ⟨4127322,4373603⟩,
  ⟨4127092,4373384⟩,
  ⟨4126862,4373166⟩,
  ⟨4126631,4372947⟩,
  ⟨4126401,4372729⟩,
  ⟨4126171,4372511⟩,
  ⟨4125942,4372293⟩,
  ⟨4125712,4372075⟩,
  ⟨4125482,4371857⟩,
  ⟨4125253,4371639⟩,
  ⟨4125023,4371421⟩,
  ⟨4124794,4371204⟩,
  ⟨4124565,4370986⟩,
  ⟨4124336,4370769⟩,
  ⟨4124107,4370551⟩,
  ⟨4123878,4370334⟩,
  ⟨4123649,4370117⟩,
  ⟨4123420,4369900⟩,
  ⟨4123192,4369683⟩,
  ⟨4122963,4369466⟩
]

theorem screenA118500Block01984_02016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01984 screenA118500Boundary02016 screenA118500Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 1984 screenA118500Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows02016_02048 : List CellEndpoint := [
  ⟨4122735,4369250⟩,
  ⟨4122507,4369033⟩,
  ⟨4122279,4368817⟩,
  ⟨4122051,4368600⟩,
  ⟨4121823,4368384⟩,
  ⟨4121595,4368168⟩,
  ⟨4121367,4367951⟩,
  ⟨4121139,4367735⟩,
  ⟨4120912,4367519⟩,
  ⟨4120684,4367304⟩,
  ⟨4120457,4367088⟩,
  ⟨4120230,4366872⟩,
  ⟨4120002,4366657⟩,
  ⟨4119775,4366441⟩,
  ⟨4119548,4366226⟩,
  ⟨4119322,4366011⟩,
  ⟨4119095,4365795⟩,
  ⟨4118868,4365580⟩,
  ⟨4118642,4365365⟩,
  ⟨4118415,4365151⟩,
  ⟨4118189,4364936⟩,
  ⟨4117962,4364721⟩,
  ⟨4117736,4364506⟩,
  ⟨4117510,4364292⟩,
  ⟨4117284,4364078⟩,
  ⟨4117058,4363863⟩,
  ⟨4116833,4363649⟩,
  ⟨4116607,4363435⟩,
  ⟨4116381,4363221⟩,
  ⟨4116156,4363007⟩,
  ⟨4115931,4362793⟩,
  ⟨4115705,4362579⟩
]

theorem screenA118500Block02016_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary02016 screenA118500Boundary02048 screenA118500Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 2016 screenA118500Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows01536_01600 : List CellEndpoint := screenA118500Rows01536_01568++screenA118500Rows01568_01600
theorem screenA118500Block01536_01600 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01536 screenA118500Boundary01600 screenA118500Rows01536_01600 :=
  screenA118500Block01536_01568.append screenA118500Block01568_01600

def screenA118500Rows01600_01664 : List CellEndpoint := screenA118500Rows01600_01632++screenA118500Rows01632_01664
theorem screenA118500Block01600_01664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01600 screenA118500Boundary01664 screenA118500Rows01600_01664 :=
  screenA118500Block01600_01632.append screenA118500Block01632_01664

def screenA118500Rows01536_01664 : List CellEndpoint := screenA118500Rows01536_01600++screenA118500Rows01600_01664
theorem screenA118500Block01536_01664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01536 screenA118500Boundary01664 screenA118500Rows01536_01664 :=
  screenA118500Block01536_01600.append screenA118500Block01600_01664

def screenA118500Rows01664_01728 : List CellEndpoint := screenA118500Rows01664_01696++screenA118500Rows01696_01728
theorem screenA118500Block01664_01728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01664 screenA118500Boundary01728 screenA118500Rows01664_01728 :=
  screenA118500Block01664_01696.append screenA118500Block01696_01728

def screenA118500Rows01728_01792 : List CellEndpoint := screenA118500Rows01728_01760++screenA118500Rows01760_01792
theorem screenA118500Block01728_01792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01728 screenA118500Boundary01792 screenA118500Rows01728_01792 :=
  screenA118500Block01728_01760.append screenA118500Block01760_01792

def screenA118500Rows01664_01792 : List CellEndpoint := screenA118500Rows01664_01728++screenA118500Rows01728_01792
theorem screenA118500Block01664_01792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01664 screenA118500Boundary01792 screenA118500Rows01664_01792 :=
  screenA118500Block01664_01728.append screenA118500Block01728_01792

def screenA118500Rows01536_01792 : List CellEndpoint := screenA118500Rows01536_01664++screenA118500Rows01664_01792
theorem screenA118500Block01536_01792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01536 screenA118500Boundary01792 screenA118500Rows01536_01792 :=
  screenA118500Block01536_01664.append screenA118500Block01664_01792

def screenA118500Rows01792_01856 : List CellEndpoint := screenA118500Rows01792_01824++screenA118500Rows01824_01856
theorem screenA118500Block01792_01856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01792 screenA118500Boundary01856 screenA118500Rows01792_01856 :=
  screenA118500Block01792_01824.append screenA118500Block01824_01856

def screenA118500Rows01856_01920 : List CellEndpoint := screenA118500Rows01856_01888++screenA118500Rows01888_01920
theorem screenA118500Block01856_01920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01856 screenA118500Boundary01920 screenA118500Rows01856_01920 :=
  screenA118500Block01856_01888.append screenA118500Block01888_01920

def screenA118500Rows01792_01920 : List CellEndpoint := screenA118500Rows01792_01856++screenA118500Rows01856_01920
theorem screenA118500Block01792_01920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01792 screenA118500Boundary01920 screenA118500Rows01792_01920 :=
  screenA118500Block01792_01856.append screenA118500Block01856_01920

def screenA118500Rows01920_01984 : List CellEndpoint := screenA118500Rows01920_01952++screenA118500Rows01952_01984
theorem screenA118500Block01920_01984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01920 screenA118500Boundary01984 screenA118500Rows01920_01984 :=
  screenA118500Block01920_01952.append screenA118500Block01952_01984

def screenA118500Rows01984_02048 : List CellEndpoint := screenA118500Rows01984_02016++screenA118500Rows02016_02048
theorem screenA118500Block01984_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01984 screenA118500Boundary02048 screenA118500Rows01984_02048 :=
  screenA118500Block01984_02016.append screenA118500Block02016_02048

def screenA118500Rows01920_02048 : List CellEndpoint := screenA118500Rows01920_01984++screenA118500Rows01984_02048
theorem screenA118500Block01920_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01920 screenA118500Boundary02048 screenA118500Rows01920_02048 :=
  screenA118500Block01920_01984.append screenA118500Block01984_02048

def screenA118500Rows01792_02048 : List CellEndpoint := screenA118500Rows01792_01920++screenA118500Rows01920_02048
theorem screenA118500Block01792_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01792 screenA118500Boundary02048 screenA118500Rows01792_02048 :=
  screenA118500Block01792_01920.append screenA118500Block01920_02048

def screenA118500Rows01536_02048 : List CellEndpoint := screenA118500Rows01536_01792++screenA118500Rows01792_02048
theorem screenA118500Block01536_02048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary01536 screenA118500Boundary02048 screenA118500Rows01536_02048 :=
  screenA118500Block01536_01792.append screenA118500Block01792_02048

end V8.RealModel.ScreenGrid
