import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows01536_01568 : List CellEndpoint := [
  ⟨4520426,4747992⟩,
  ⟨4520150,4747728⟩,
  ⟨4519875,4747465⟩,
  ⟨4519600,4747202⟩,
  ⟨4519325,4746939⟩,
  ⟨4519051,4746677⟩,
  ⟨4518776,4746414⟩,
  ⟨4518502,4746152⟩,
  ⟨4518227,4745889⟩,
  ⟨4517953,4745627⟩,
  ⟨4517679,4745365⟩,
  ⟨4517406,4745104⟩,
  ⟨4517132,4744842⟩,
  ⟨4516859,4744581⟩,
  ⟨4516585,4744319⟩,
  ⟨4516312,4744058⟩,
  ⟨4516039,4743797⟩,
  ⟨4515767,4743536⟩,
  ⟨4515494,4743276⟩,
  ⟨4515221,4743015⟩,
  ⟨4514949,4742755⟩,
  ⟨4514677,4742495⟩,
  ⟨4514405,4742235⟩,
  ⟨4514133,4741975⟩,
  ⟨4513862,4741715⟩,
  ⟨4513590,4741455⟩,
  ⟨4513319,4741196⟩,
  ⟨4513048,4740936⟩,
  ⟨4512776,4740677⟩,
  ⟨4512506,4740418⟩,
  ⟨4512235,4740160⟩,
  ⟨4511964,4739901⟩
]

theorem screenA387000Block01536_01568 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01536 screenA387000Boundary01568 screenA387000Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1536 screenA387000Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01568_01600 : List CellEndpoint := [
  ⟨4511694,4739642⟩,
  ⟨4511424,4739384⟩,
  ⟨4511154,4739126⟩,
  ⟨4510884,4738868⟩,
  ⟨4510614,4738610⟩,
  ⟨4510344,4738352⟩,
  ⟨4510075,4738094⟩,
  ⟨4509806,4737837⟩,
  ⟨4509536,4737579⟩,
  ⟨4509267,4737322⟩,
  ⟨4508999,4737065⟩,
  ⟨4508730,4736808⟩,
  ⟨4508461,4736552⟩,
  ⟨4508193,4736295⟩,
  ⟨4507925,4736039⟩,
  ⟨4507657,4735782⟩,
  ⟨4507389,4735526⟩,
  ⟨4507121,4735270⟩,
  ⟨4506854,4735014⟩,
  ⟨4506586,4734759⟩,
  ⟨4506319,4734503⟩,
  ⟨4506052,4734248⟩,
  ⟨4505785,4733993⟩,
  ⟨4505518,4733737⟩,
  ⟨4505251,4733483⟩,
  ⟨4504985,4733228⟩,
  ⟨4504718,4732973⟩,
  ⟨4504452,4732719⟩,
  ⟨4504186,4732464⟩,
  ⟨4503920,4732210⟩,
  ⟨4503654,4731956⟩,
  ⟨4503389,4731702⟩
]

theorem screenA387000Block01568_01600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01568 screenA387000Boundary01600 screenA387000Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1568 screenA387000Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01600_01632 : List CellEndpoint := [
  ⟨4503123,4731448⟩,
  ⟨4502858,4731195⟩,
  ⟨4502593,4730941⟩,
  ⟨4502328,4730688⟩,
  ⟨4502063,4730435⟩,
  ⟨4501798,4730182⟩,
  ⟨4501534,4729929⟩,
  ⟨4501269,4729676⟩,
  ⟨4501005,4729423⟩,
  ⟨4500741,4729171⟩,
  ⟨4500477,4728919⟩,
  ⟨4500213,4728666⟩,
  ⟨4499950,4728414⟩,
  ⟨4499686,4728162⟩,
  ⟨4499423,4727911⟩,
  ⟨4499160,4727659⟩,
  ⟨4498897,4727408⟩,
  ⟨4498634,4727156⟩,
  ⟨4498371,4726905⟩,
  ⟨4498108,4726654⟩,
  ⟨4497846,4726403⟩,
  ⟨4497584,4726153⟩,
  ⟨4497321,4725902⟩,
  ⟨4497059,4725651⟩,
  ⟨4496797,4725401⟩,
  ⟨4496536,4725151⟩,
  ⟨4496274,4724901⟩,
  ⟨4496013,4724651⟩,
  ⟨4495751,4724401⟩,
  ⟨4495490,4724152⟩,
  ⟨4495229,4723902⟩,
  ⟨4494968,4723653⟩
]

theorem screenA387000Block01600_01632 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01600 screenA387000Boundary01632 screenA387000Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1600 screenA387000Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01632_01664 : List CellEndpoint := [
  ⟨4494708,4723404⟩,
  ⟨4494447,4723155⟩,
  ⟨4494187,4722906⟩,
  ⟨4493927,4722657⟩,
  ⟨4493666,4722408⟩,
  ⟨4493406,4722160⟩,
  ⟨4493147,4721912⟩,
  ⟨4492887,4721663⟩,
  ⟨4492627,4721415⟩,
  ⟨4492368,4721167⟩,
  ⟨4492109,4720920⟩,
  ⟨4491850,4720672⟩,
  ⟨4491591,4720424⟩,
  ⟨4491332,4720177⟩,
  ⟨4491073,4719930⟩,
  ⟨4490815,4719683⟩,
  ⟨4490556,4719436⟩,
  ⟨4490298,4719189⟩,
  ⟨4490040,4718942⟩,
  ⟨4489782,4718696⟩,
  ⟨4489524,4718449⟩,
  ⟨4489267,4718203⟩,
  ⟨4489009,4717957⟩,
  ⟨4488752,4717711⟩,
  ⟨4488494,4717465⟩,
  ⟨4488237,4717219⟩,
  ⟨4487980,4716974⟩,
  ⟨4487723,4716728⟩,
  ⟨4487467,4716483⟩,
  ⟨4487210,4716238⟩,
  ⟨4486954,4715993⟩,
  ⟨4486698,4715748⟩
]

theorem screenA387000Block01632_01664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01632 screenA387000Boundary01664 screenA387000Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1632 screenA387000Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01664_01696 : List CellEndpoint := [
  ⟨4486441,4715503⟩,
  ⟨4486185,4715258⟩,
  ⟨4485930,4715014⟩,
  ⟨4485674,4714770⟩,
  ⟨4485418,4714525⟩,
  ⟨4485163,4714281⟩,
  ⟨4484908,4714037⟩,
  ⟨4484653,4713794⟩,
  ⟨4484398,4713550⟩,
  ⟨4484143,4713306⟩,
  ⟨4483888,4713063⟩,
  ⟨4483633,4712820⟩,
  ⟨4483379,4712576⟩,
  ⟨4483125,4712333⟩,
  ⟨4482870,4712090⟩,
  ⟨4482616,4711848⟩,
  ⟨4482363,4711605⟩,
  ⟨4482109,4711363⟩,
  ⟨4481855,4711120⟩,
  ⟨4481602,4710878⟩,
  ⟨4481348,4710636⟩,
  ⟨4481095,4710394⟩,
  ⟨4480842,4710152⟩,
  ⟨4480589,4709910⟩,
  ⟨4480336,4709669⟩,
  ⟨4480084,4709427⟩,
  ⟨4479831,4709186⟩,
  ⟨4479579,4708945⟩,
  ⟨4479327,4708704⟩,
  ⟨4479074,4708463⟩,
  ⟨4478822,4708222⟩,
  ⟨4478571,4707982⟩
]

theorem screenA387000Block01664_01696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01664 screenA387000Boundary01696 screenA387000Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1664 screenA387000Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01696_01728 : List CellEndpoint := [
  ⟨4478319,4707741⟩,
  ⟨4478067,4707501⟩,
  ⟨4477816,4707260⟩,
  ⟨4477565,4707020⟩,
  ⟨4477313,4706780⟩,
  ⟨4477062,4706540⟩,
  ⟨4476811,4706301⟩,
  ⟨4476561,4706061⟩,
  ⟨4476310,4705822⟩,
  ⟨4476060,4705582⟩,
  ⟨4475809,4705343⟩,
  ⟨4475559,4705104⟩,
  ⟨4475309,4704865⟩,
  ⟨4475059,4704626⟩,
  ⟨4474809,4704387⟩,
  ⟨4474559,4704149⟩,
  ⟨4474310,4703910⟩,
  ⟨4474060,4703672⟩,
  ⟨4473811,4703434⟩,
  ⟨4473562,4703196⟩,
  ⟨4473313,4702958⟩,
  ⟨4473064,4702720⟩,
  ⟨4472815,4702482⟩,
  ⟨4472567,4702245⟩,
  ⟨4472318,4702007⟩,
  ⟨4472070,4701770⟩,
  ⟨4471822,4701533⟩,
  ⟨4471573,4701296⟩,
  ⟨4471325,4701059⟩,
  ⟨4471078,4700822⟩,
  ⟨4470830,4700586⟩,
  ⟨4470582,4700349⟩
]

theorem screenA387000Block01696_01728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01696 screenA387000Boundary01728 screenA387000Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1696 screenA387000Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01728_01760 : List CellEndpoint := [
  ⟨4470335,4700113⟩,
  ⟨4470088,4699876⟩,
  ⟨4469840,4699640⟩,
  ⟨4469593,4699404⟩,
  ⟨4469346,4699168⟩,
  ⟨4469100,4698932⟩,
  ⟨4468853,4698697⟩,
  ⟨4468606,4698461⟩,
  ⟨4468360,4698226⟩,
  ⟨4468114,4697990⟩,
  ⟨4467867,4697755⟩,
  ⟨4467621,4697520⟩,
  ⟨4467376,4697285⟩,
  ⟨4467130,4697051⟩,
  ⟨4466884,4696816⟩,
  ⟨4466639,4696581⟩,
  ⟨4466393,4696347⟩,
  ⟨4466148,4696113⟩,
  ⟨4465903,4695878⟩,
  ⟨4465658,4695644⟩,
  ⟨4465413,4695410⟩,
  ⟨4465168,4695177⟩,
  ⟨4464924,4694943⟩,
  ⟨4464679,4694709⟩,
  ⟨4464435,4694476⟩,
  ⟨4464191,4694243⟩,
  ⟨4463946,4694009⟩,
  ⟨4463702,4693776⟩,
  ⟨4463459,4693543⟩,
  ⟨4463215,4693311⟩,
  ⟨4462971,4693078⟩,
  ⟨4462728,4692845⟩
]

theorem screenA387000Block01728_01760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01728 screenA387000Boundary01760 screenA387000Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1728 screenA387000Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01760_01792 : List CellEndpoint := [
  ⟨4462484,4692613⟩,
  ⟨4462241,4692381⟩,
  ⟨4461998,4692148⟩,
  ⟨4461755,4691916⟩,
  ⟨4461512,4691684⟩,
  ⟨4461270,4691452⟩,
  ⟨4461027,4691221⟩,
  ⟨4460785,4690989⟩,
  ⟨4460542,4690758⟩,
  ⟨4460300,4690526⟩,
  ⟨4460058,4690295⟩,
  ⟨4459816,4690064⟩,
  ⟨4459574,4689833⟩,
  ⟨4459332,4689602⟩,
  ⟨4459091,4689371⟩,
  ⟨4458849,4689140⟩,
  ⟨4458608,4688910⟩,
  ⟨4458367,4688680⟩,
  ⟨4458126,4688449⟩,
  ⟨4457885,4688219⟩,
  ⟨4457644,4687989⟩,
  ⟨4457403,4687759⟩,
  ⟨4457162,4687529⟩,
  ⟨4456922,4687300⟩,
  ⟨4456682,4687070⟩,
  ⟨4456441,4686841⟩,
  ⟨4456201,4686611⟩,
  ⟨4455961,4686382⟩,
  ⟨4455721,4686153⟩,
  ⟨4455482,4685924⟩,
  ⟨4455242,4685695⟩,
  ⟨4455003,4685466⟩
]

theorem screenA387000Block01760_01792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01760 screenA387000Boundary01792 screenA387000Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1760 screenA387000Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01792_01824 : List CellEndpoint := [
  ⟨4454763,4685238⟩,
  ⟨4454524,4685009⟩,
  ⟨4454285,4684781⟩,
  ⟨4454046,4684552⟩,
  ⟨4453807,4684324⟩,
  ⟨4453568,4684096⟩,
  ⟨4453329,4683868⟩,
  ⟨4453091,4683640⟩,
  ⟨4452852,4683413⟩,
  ⟨4452614,4683185⟩,
  ⟨4452376,4682958⟩,
  ⟨4452138,4682730⟩,
  ⟨4451900,4682503⟩,
  ⟨4451662,4682276⟩,
  ⟨4451424,4682049⟩,
  ⟨4451187,4681822⟩,
  ⟨4450949,4681595⟩,
  ⟨4450712,4681369⟩,
  ⟨4450475,4681142⟩,
  ⟨4450238,4680916⟩,
  ⟨4450001,4680689⟩,
  ⟨4449764,4680463⟩,
  ⟨4449527,4680237⟩,
  ⟨4449291,4680011⟩,
  ⟨4449054,4679785⟩,
  ⟨4448818,4679559⟩,
  ⟨4448581,4679334⟩,
  ⟨4448345,4679108⟩,
  ⟨4448109,4678883⟩,
  ⟨4447873,4678657⟩,
  ⟨4447638,4678432⟩,
  ⟨4447402,4678207⟩
]

theorem screenA387000Block01792_01824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01792 screenA387000Boundary01824 screenA387000Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1792 screenA387000Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01824_01856 : List CellEndpoint := [
  ⟨4447166,4677982⟩,
  ⟨4446931,4677757⟩,
  ⟨4446696,4677533⟩,
  ⟨4446460,4677308⟩,
  ⟨4446225,4677084⟩,
  ⟨4445990,4676859⟩,
  ⟨4445756,4676635⟩,
  ⟨4445521,4676411⟩,
  ⟨4445286,4676187⟩,
  ⟨4445052,4675963⟩,
  ⟨4444817,4675739⟩,
  ⟨4444583,4675515⟩,
  ⟨4444349,4675292⟩,
  ⟨4444115,4675068⟩,
  ⟨4443881,4674845⟩,
  ⟨4443647,4674622⟩,
  ⟨4443413,4674398⟩,
  ⟨4443180,4674175⟩,
  ⟨4442946,4673952⟩,
  ⟨4442713,4673730⟩,
  ⟨4442480,4673507⟩,
  ⟨4442247,4673284⟩,
  ⟨4442014,4673062⟩,
  ⟨4441781,4672839⟩,
  ⟨4441548,4672617⟩,
  ⟨4441315,4672395⟩,
  ⟨4441083,4672173⟩,
  ⟨4440850,4671951⟩,
  ⟨4440618,4671729⟩,
  ⟨4440386,4671508⟩,
  ⟨4440154,4671286⟩,
  ⟨4439922,4671064⟩
]

theorem screenA387000Block01824_01856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01824 screenA387000Boundary01856 screenA387000Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1824 screenA387000Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01856_01888 : List CellEndpoint := [
  ⟨4439690,4670843⟩,
  ⟨4439458,4670622⟩,
  ⟨4439227,4670401⟩,
  ⟨4438995,4670180⟩,
  ⟨4438764,4669959⟩,
  ⟨4438533,4669738⟩,
  ⟨4438301,4669517⟩,
  ⟨4438070,4669296⟩,
  ⟨4437839,4669076⟩,
  ⟨4437609,4668856⟩,
  ⟨4437378,4668635⟩,
  ⟨4437147,4668415⟩,
  ⟨4436917,4668195⟩,
  ⟨4436686,4667975⟩,
  ⟨4436456,4667755⟩,
  ⟨4436226,4667535⟩,
  ⟨4435996,4667316⟩,
  ⟨4435766,4667096⟩,
  ⟨4435536,4666877⟩,
  ⟨4435306,4666657⟩,
  ⟨4435077,4666438⟩,
  ⟨4434847,4666219⟩,
  ⟨4434618,4666000⟩,
  ⟨4434389,4665781⟩,
  ⟨4434159,4665562⟩,
  ⟨4433930,4665344⟩,
  ⟨4433702,4665125⟩,
  ⟨4433473,4664907⟩,
  ⟨4433244,4664688⟩,
  ⟨4433015,4664470⟩,
  ⟨4432787,4664252⟩,
  ⟨4432558,4664034⟩
]

theorem screenA387000Block01856_01888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01856 screenA387000Boundary01888 screenA387000Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1856 screenA387000Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01888_01920 : List CellEndpoint := [
  ⟨4432330,4663816⟩,
  ⟨4432102,4663598⟩,
  ⟨4431874,4663380⟩,
  ⟨4431646,4663163⟩,
  ⟨4431418,4662945⟩,
  ⟨4431191,4662728⟩,
  ⟨4430963,4662511⟩,
  ⟨4430735,4662293⟩,
  ⟨4430508,4662076⟩,
  ⟨4430281,4661859⟩,
  ⟨4430054,4661643⟩,
  ⟨4429826,4661426⟩,
  ⟨4429600,4661209⟩,
  ⟨4429373,4660993⟩,
  ⟨4429146,4660776⟩,
  ⟨4428919,4660560⟩,
  ⟨4428693,4660343⟩,
  ⟨4428466,4660127⟩,
  ⟨4428240,4659911⟩,
  ⟨4428014,4659695⟩,
  ⟨4427788,4659479⟩,
  ⟨4427562,4659264⟩,
  ⟨4427336,4659048⟩,
  ⟨4427110,4658833⟩,
  ⟨4426884,4658617⟩,
  ⟨4426659,4658402⟩,
  ⟨4426434,4658187⟩,
  ⟨4426208,4657972⟩,
  ⟨4425983,4657757⟩,
  ⟨4425758,4657542⟩,
  ⟨4425533,4657327⟩,
  ⟨4425308,4657112⟩
]

theorem screenA387000Block01888_01920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01888 screenA387000Boundary01920 screenA387000Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1888 screenA387000Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01920_01952 : List CellEndpoint := [
  ⟨4425083,4656898⟩,
  ⟨4424858,4656683⟩,
  ⟨4424634,4656469⟩,
  ⟨4424409,4656254⟩,
  ⟨4424185,4656040⟩,
  ⟨4423961,4655826⟩,
  ⟨4423736,4655612⟩,
  ⟨4423512,4655398⟩,
  ⟨4423288,4655185⟩,
  ⟨4423065,4654971⟩,
  ⟨4422841,4654757⟩,
  ⟨4422617,4654544⟩,
  ⟨4422394,4654330⟩,
  ⟨4422170,4654117⟩,
  ⟨4421947,4653904⟩,
  ⟨4421724,4653691⟩,
  ⟨4421501,4653478⟩,
  ⟨4421278,4653265⟩,
  ⟨4421055,4653052⟩,
  ⟨4420832,4652840⟩,
  ⟨4420609,4652627⟩,
  ⟨4420387,4652415⟩,
  ⟨4420164,4652202⟩,
  ⟨4419942,4651990⟩,
  ⟨4419719,4651778⟩,
  ⟨4419497,4651566⟩,
  ⟨4419275,4651354⟩,
  ⟨4419053,4651142⟩,
  ⟨4418831,4650930⟩,
  ⟨4418610,4650719⟩,
  ⟨4418388,4650507⟩,
  ⟨4418166,4650296⟩
]

theorem screenA387000Block01920_01952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01920 screenA387000Boundary01952 screenA387000Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1920 screenA387000Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01952_01984 : List CellEndpoint := [
  ⟨4417945,4650084⟩,
  ⟨4417724,4649873⟩,
  ⟨4417502,4649662⟩,
  ⟨4417281,4649451⟩,
  ⟨4417060,4649240⟩,
  ⟨4416839,4649029⟩,
  ⟨4416618,4648818⟩,
  ⟨4416398,4648607⟩,
  ⟨4416177,4648397⟩,
  ⟨4415957,4648186⟩,
  ⟨4415736,4647976⟩,
  ⟨4415516,4647766⟩,
  ⟨4415296,4647556⟩,
  ⟨4415076,4647346⟩,
  ⟨4414856,4647136⟩,
  ⟨4414636,4646926⟩,
  ⟨4414416,4646716⟩,
  ⟨4414196,4646506⟩,
  ⟨4413977,4646297⟩,
  ⟨4413757,4646087⟩,
  ⟨4413538,4645878⟩,
  ⟨4413318,4645668⟩,
  ⟨4413099,4645459⟩,
  ⟨4412880,4645250⟩,
  ⟨4412661,4645041⟩,
  ⟨4412442,4644832⟩,
  ⟨4412223,4644623⟩,
  ⟨4412005,4644415⟩,
  ⟨4411786,4644206⟩,
  ⟨4411568,4643998⟩,
  ⟨4411349,4643789⟩,
  ⟨4411131,4643581⟩
]

theorem screenA387000Block01952_01984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01952 screenA387000Boundary01984 screenA387000Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1952 screenA387000Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01984_02016 : List CellEndpoint := [
  ⟨4410913,4643373⟩,
  ⟨4410695,4643164⟩,
  ⟨4410477,4642956⟩,
  ⟨4410259,4642748⟩,
  ⟨4410041,4642541⟩,
  ⟨4409823,4642333⟩,
  ⟨4409606,4642125⟩,
  ⟨4409388,4641918⟩,
  ⟨4409171,4641710⟩,
  ⟨4408953,4641503⟩,
  ⟨4408736,4641296⟩,
  ⟨4408519,4641088⟩,
  ⟨4408302,4640881⟩,
  ⟨4408085,4640674⟩,
  ⟨4407868,4640467⟩,
  ⟨4407652,4640261⟩,
  ⟨4407435,4640054⟩,
  ⟨4407219,4639847⟩,
  ⟨4407002,4639641⟩,
  ⟨4406786,4639434⟩,
  ⟨4406570,4639228⟩,
  ⟨4406353,4639022⟩,
  ⟨4406137,4638816⟩,
  ⟨4405922,4638610⟩,
  ⟨4405706,4638404⟩,
  ⟨4405490,4638198⟩,
  ⟨4405274,4637992⟩,
  ⟨4405059,4637787⟩,
  ⟨4404843,4637581⟩,
  ⟨4404628,4637375⟩,
  ⟨4404413,4637170⟩,
  ⟨4404198,4636965⟩
]

theorem screenA387000Block01984_02016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01984 screenA387000Boundary02016 screenA387000Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 1984 screenA387000Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows02016_02048 : List CellEndpoint := [
  ⟨4403983,4636760⟩,
  ⟨4403768,4636555⟩,
  ⟨4403553,4636350⟩,
  ⟨4403338,4636145⟩,
  ⟨4403123,4635940⟩,
  ⟨4402909,4635735⟩,
  ⟨4402694,4635530⟩,
  ⟨4402480,4635326⟩,
  ⟨4402266,4635121⟩,
  ⟨4402052,4634917⟩,
  ⟨4401838,4634713⟩,
  ⟨4401624,4634509⟩,
  ⟨4401410,4634305⟩,
  ⟨4401196,4634101⟩,
  ⟨4400982,4633897⟩,
  ⟨4400769,4633693⟩,
  ⟨4400555,4633489⟩,
  ⟨4400342,4633286⟩,
  ⟨4400128,4633082⟩,
  ⟨4399915,4632879⟩,
  ⟨4399702,4632675⟩,
  ⟨4399489,4632472⟩,
  ⟨4399276,4632269⟩,
  ⟨4399063,4632066⟩,
  ⟨4398851,4631863⟩,
  ⟨4398638,4631660⟩,
  ⟨4398425,4631457⟩,
  ⟨4398213,4631254⟩,
  ⟨4398001,4631052⟩,
  ⟨4397788,4630849⟩,
  ⟨4397576,4630647⟩,
  ⟨4397364,4630445⟩
]

theorem screenA387000Block02016_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary02016 screenA387000Boundary02048 screenA387000Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 2016 screenA387000Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows01536_01600 : List CellEndpoint := screenA387000Rows01536_01568++screenA387000Rows01568_01600
theorem screenA387000Block01536_01600 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01536 screenA387000Boundary01600 screenA387000Rows01536_01600 :=
  screenA387000Block01536_01568.append screenA387000Block01568_01600

def screenA387000Rows01600_01664 : List CellEndpoint := screenA387000Rows01600_01632++screenA387000Rows01632_01664
theorem screenA387000Block01600_01664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01600 screenA387000Boundary01664 screenA387000Rows01600_01664 :=
  screenA387000Block01600_01632.append screenA387000Block01632_01664

def screenA387000Rows01536_01664 : List CellEndpoint := screenA387000Rows01536_01600++screenA387000Rows01600_01664
theorem screenA387000Block01536_01664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01536 screenA387000Boundary01664 screenA387000Rows01536_01664 :=
  screenA387000Block01536_01600.append screenA387000Block01600_01664

def screenA387000Rows01664_01728 : List CellEndpoint := screenA387000Rows01664_01696++screenA387000Rows01696_01728
theorem screenA387000Block01664_01728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01664 screenA387000Boundary01728 screenA387000Rows01664_01728 :=
  screenA387000Block01664_01696.append screenA387000Block01696_01728

def screenA387000Rows01728_01792 : List CellEndpoint := screenA387000Rows01728_01760++screenA387000Rows01760_01792
theorem screenA387000Block01728_01792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01728 screenA387000Boundary01792 screenA387000Rows01728_01792 :=
  screenA387000Block01728_01760.append screenA387000Block01760_01792

def screenA387000Rows01664_01792 : List CellEndpoint := screenA387000Rows01664_01728++screenA387000Rows01728_01792
theorem screenA387000Block01664_01792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01664 screenA387000Boundary01792 screenA387000Rows01664_01792 :=
  screenA387000Block01664_01728.append screenA387000Block01728_01792

def screenA387000Rows01536_01792 : List CellEndpoint := screenA387000Rows01536_01664++screenA387000Rows01664_01792
theorem screenA387000Block01536_01792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01536 screenA387000Boundary01792 screenA387000Rows01536_01792 :=
  screenA387000Block01536_01664.append screenA387000Block01664_01792

def screenA387000Rows01792_01856 : List CellEndpoint := screenA387000Rows01792_01824++screenA387000Rows01824_01856
theorem screenA387000Block01792_01856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01792 screenA387000Boundary01856 screenA387000Rows01792_01856 :=
  screenA387000Block01792_01824.append screenA387000Block01824_01856

def screenA387000Rows01856_01920 : List CellEndpoint := screenA387000Rows01856_01888++screenA387000Rows01888_01920
theorem screenA387000Block01856_01920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01856 screenA387000Boundary01920 screenA387000Rows01856_01920 :=
  screenA387000Block01856_01888.append screenA387000Block01888_01920

def screenA387000Rows01792_01920 : List CellEndpoint := screenA387000Rows01792_01856++screenA387000Rows01856_01920
theorem screenA387000Block01792_01920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01792 screenA387000Boundary01920 screenA387000Rows01792_01920 :=
  screenA387000Block01792_01856.append screenA387000Block01856_01920

def screenA387000Rows01920_01984 : List CellEndpoint := screenA387000Rows01920_01952++screenA387000Rows01952_01984
theorem screenA387000Block01920_01984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01920 screenA387000Boundary01984 screenA387000Rows01920_01984 :=
  screenA387000Block01920_01952.append screenA387000Block01952_01984

def screenA387000Rows01984_02048 : List CellEndpoint := screenA387000Rows01984_02016++screenA387000Rows02016_02048
theorem screenA387000Block01984_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01984 screenA387000Boundary02048 screenA387000Rows01984_02048 :=
  screenA387000Block01984_02016.append screenA387000Block02016_02048

def screenA387000Rows01920_02048 : List CellEndpoint := screenA387000Rows01920_01984++screenA387000Rows01984_02048
theorem screenA387000Block01920_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01920 screenA387000Boundary02048 screenA387000Rows01920_02048 :=
  screenA387000Block01920_01984.append screenA387000Block01984_02048

def screenA387000Rows01792_02048 : List CellEndpoint := screenA387000Rows01792_01920++screenA387000Rows01920_02048
theorem screenA387000Block01792_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01792 screenA387000Boundary02048 screenA387000Rows01792_02048 :=
  screenA387000Block01792_01920.append screenA387000Block01920_02048

def screenA387000Rows01536_02048 : List CellEndpoint := screenA387000Rows01536_01792++screenA387000Rows01792_02048
theorem screenA387000Block01536_02048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary01536 screenA387000Boundary02048 screenA387000Rows01536_02048 :=
  screenA387000Block01536_01792.append screenA387000Block01792_02048

end V8.RealModel.ScreenGrid
