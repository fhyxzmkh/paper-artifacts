import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows03072_03104 : List CellEndpoint := [
  ⟨4312135,4549165⟩,
  ⟨4311991,4549028⟩,
  ⟨4311848,4548891⟩,
  ⟨4311704,4548754⟩,
  ⟨4311560,4548618⟩,
  ⟨4311416,4548481⟩,
  ⟨4311273,4548344⟩,
  ⟨4311129,4548207⟩,
  ⟨4310986,4548071⟩,
  ⟨4310842,4547934⟩,
  ⟨4310699,4547797⟩,
  ⟨4310555,4547661⟩,
  ⟨4310412,4547524⟩,
  ⟨4310269,4547388⟩,
  ⟨4310125,4547251⟩,
  ⟨4309982,4547115⟩,
  ⟨4309839,4546978⟩,
  ⟨4309696,4546842⟩,
  ⟨4309552,4546706⟩,
  ⟨4309409,4546569⟩,
  ⟨4309266,4546433⟩,
  ⟨4309123,4546297⟩,
  ⟨4308980,4546161⟩,
  ⟨4308838,4546025⟩,
  ⟨4308695,4545889⟩,
  ⟨4308552,4545753⟩,
  ⟨4308409,4545617⟩,
  ⟨4308266,4545481⟩,
  ⟨4308124,4545345⟩,
  ⟨4307981,4545209⟩,
  ⟨4307838,4545073⟩,
  ⟨4307696,4544937⟩
]

theorem screenB577900Block03072_03104 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary03104 screenB577900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3072 screenB577900Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03104_03136 : List CellEndpoint := [
  ⟨4307553,4544802⟩,
  ⟨4307411,4544666⟩,
  ⟨4307268,4544530⟩,
  ⟨4307126,4544395⟩,
  ⟨4306983,4544259⟩,
  ⟨4306841,4544123⟩,
  ⟨4306699,4543988⟩,
  ⟨4306557,4543853⟩,
  ⟨4306414,4543717⟩,
  ⟨4306272,4543582⟩,
  ⟨4306130,4543446⟩,
  ⟨4305988,4543311⟩,
  ⟨4305846,4543176⟩,
  ⟨4305704,4543041⟩,
  ⟨4305562,4542905⟩,
  ⟨4305420,4542770⟩,
  ⟨4305278,4542635⟩,
  ⟨4305136,4542500⟩,
  ⟨4304995,4542365⟩,
  ⟨4304853,4542230⟩,
  ⟨4304711,4542095⟩,
  ⟨4304569,4541960⟩,
  ⟨4304428,4541825⟩,
  ⟨4304286,4541690⟩,
  ⟨4304145,4541556⟩,
  ⟨4304003,4541421⟩,
  ⟨4303862,4541286⟩,
  ⟨4303720,4541152⟩,
  ⟨4303579,4541017⟩,
  ⟨4303438,4540882⟩,
  ⟨4303296,4540748⟩,
  ⟨4303155,4540613⟩
]

theorem screenB577900Block03104_03136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03104 screenB577900Boundary03136 screenB577900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3104 screenB577900Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03136_03168 : List CellEndpoint := [
  ⟨4303014,4540479⟩,
  ⟨4302873,4540344⟩,
  ⟨4302731,4540210⟩,
  ⟨4302590,4540076⟩,
  ⟨4302449,4539941⟩,
  ⟨4302308,4539807⟩,
  ⟨4302167,4539673⟩,
  ⟨4302026,4539539⟩,
  ⟨4301885,4539404⟩,
  ⟨4301745,4539270⟩,
  ⟨4301604,4539136⟩,
  ⟨4301463,4539002⟩,
  ⟨4301322,4538868⟩,
  ⟨4301182,4538734⟩,
  ⟨4301041,4538600⟩,
  ⟨4300900,4538466⟩,
  ⟨4300760,4538333⟩,
  ⟨4300619,4538199⟩,
  ⟨4300479,4538065⟩,
  ⟨4300338,4537931⟩,
  ⟨4300198,4537797⟩,
  ⟨4300058,4537664⟩,
  ⟨4299917,4537530⟩,
  ⟨4299777,4537397⟩,
  ⟨4299637,4537263⟩,
  ⟨4299496,4537130⟩,
  ⟨4299356,4536996⟩,
  ⟨4299216,4536863⟩,
  ⟨4299076,4536729⟩,
  ⟨4298936,4536596⟩,
  ⟨4298796,4536463⟩,
  ⟨4298656,4536329⟩
]

theorem screenB577900Block03136_03168 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03136 screenB577900Boundary03168 screenB577900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3136 screenB577900Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03168_03200 : List CellEndpoint := [
  ⟨4298516,4536196⟩,
  ⟨4298376,4536063⟩,
  ⟨4298236,4535930⟩,
  ⟨4298097,4535797⟩,
  ⟨4297957,4535664⟩,
  ⟨4297817,4535531⟩,
  ⟨4297677,4535398⟩,
  ⟨4297538,4535265⟩,
  ⟨4297398,4535132⟩,
  ⟨4297259,4534999⟩,
  ⟨4297119,4534866⟩,
  ⟨4296980,4534733⟩,
  ⟨4296840,4534600⟩,
  ⟨4296701,4534468⟩,
  ⟨4296561,4534335⟩,
  ⟨4296422,4534202⟩,
  ⟨4296283,4534070⟩,
  ⟨4296143,4533937⟩,
  ⟨4296004,4533805⟩,
  ⟨4295865,4533672⟩,
  ⟨4295726,4533540⟩,
  ⟨4295587,4533407⟩,
  ⟨4295448,4533275⟩,
  ⟨4295309,4533142⟩,
  ⟨4295170,4533010⟩,
  ⟨4295031,4532878⟩,
  ⟨4294892,4532746⟩,
  ⟨4294753,4532613⟩,
  ⟨4294614,4532481⟩,
  ⟨4294476,4532349⟩,
  ⟨4294337,4532217⟩,
  ⟨4294198,4532085⟩
]

theorem screenB577900Block03168_03200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03168 screenB577900Boundary03200 screenB577900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3168 screenB577900Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03200_03232 : List CellEndpoint := [
  ⟨4294059,4531953⟩,
  ⟨4293921,4531821⟩,
  ⟨4293782,4531689⟩,
  ⟨4293644,4531557⟩,
  ⟨4293505,4531425⟩,
  ⟨4293367,4531293⟩,
  ⟨4293228,4531162⟩,
  ⟨4293090,4531030⟩,
  ⟨4292952,4530898⟩,
  ⟨4292813,4530766⟩,
  ⟨4292675,4530635⟩,
  ⟨4292537,4530503⟩,
  ⟨4292399,4530372⟩,
  ⟨4292260,4530240⟩,
  ⟨4292122,4530109⟩,
  ⟨4291984,4529977⟩,
  ⟨4291846,4529846⟩,
  ⟨4291708,4529714⟩,
  ⟨4291570,4529583⟩,
  ⟨4291432,4529452⟩,
  ⟨4291294,4529321⟩,
  ⟨4291157,4529189⟩,
  ⟨4291019,4529058⟩,
  ⟨4290881,4528927⟩,
  ⟨4290743,4528796⟩,
  ⟨4290606,4528665⟩,
  ⟨4290468,4528534⟩,
  ⟨4290330,4528403⟩,
  ⟨4290193,4528272⟩,
  ⟨4290055,4528141⟩,
  ⟨4289918,4528010⟩,
  ⟨4289780,4527879⟩
]

theorem screenB577900Block03200_03232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03200 screenB577900Boundary03232 screenB577900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3200 screenB577900Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03232_03264 : List CellEndpoint := [
  ⟨4289643,4527748⟩,
  ⟨4289506,4527617⟩,
  ⟨4289368,4527487⟩,
  ⟨4289231,4527356⟩,
  ⟨4289094,4527225⟩,
  ⟨4288956,4527095⟩,
  ⟨4288819,4526964⟩,
  ⟨4288682,4526834⟩,
  ⟨4288545,4526703⟩,
  ⟨4288408,4526573⟩,
  ⟨4288271,4526442⟩,
  ⟨4288134,4526312⟩,
  ⟨4287997,4526181⟩,
  ⟨4287860,4526051⟩,
  ⟨4287723,4525921⟩,
  ⟨4287586,4525790⟩,
  ⟨4287449,4525660⟩,
  ⟨4287313,4525530⟩,
  ⟨4287176,4525400⟩,
  ⟨4287039,4525270⟩,
  ⟨4286903,4525140⟩,
  ⟨4286766,4525010⟩,
  ⟨4286629,4524880⟩,
  ⟨4286493,4524750⟩,
  ⟨4286356,4524620⟩,
  ⟨4286220,4524490⟩,
  ⟨4286084,4524360⟩,
  ⟨4285947,4524230⟩,
  ⟨4285811,4524100⟩,
  ⟨4285675,4523971⟩,
  ⟨4285538,4523841⟩,
  ⟨4285402,4523711⟩
]

theorem screenB577900Block03232_03264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03232 screenB577900Boundary03264 screenB577900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3232 screenB577900Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03264_03296 : List CellEndpoint := [
  ⟨4285266,4523581⟩,
  ⟨4285130,4523452⟩,
  ⟨4284994,4523322⟩,
  ⟨4284857,4523193⟩,
  ⟨4284721,4523063⟩,
  ⟨4284585,4522934⟩,
  ⟨4284449,4522804⟩,
  ⟨4284313,4522675⟩,
  ⟨4284178,4522546⟩,
  ⟨4284042,4522416⟩,
  ⟨4283906,4522287⟩,
  ⟨4283770,4522158⟩,
  ⟨4283634,4522029⟩,
  ⟨4283499,4521899⟩,
  ⟨4283363,4521770⟩,
  ⟨4283227,4521641⟩,
  ⟨4283092,4521512⟩,
  ⟨4282956,4521383⟩,
  ⟨4282821,4521254⟩,
  ⟨4282685,4521125⟩,
  ⟨4282550,4520996⟩,
  ⟨4282414,4520867⟩,
  ⟨4282279,4520738⟩,
  ⟨4282144,4520610⟩,
  ⟨4282008,4520481⟩,
  ⟨4281873,4520352⟩,
  ⟨4281738,4520223⟩,
  ⟨4281603,4520095⟩,
  ⟨4281468,4519966⟩,
  ⟨4281332,4519837⟩,
  ⟨4281197,4519709⟩,
  ⟨4281062,4519580⟩
]

theorem screenB577900Block03264_03296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03264 screenB577900Boundary03296 screenB577900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3264 screenB577900Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03296_03328 : List CellEndpoint := [
  ⟨4280927,4519452⟩,
  ⟨4280792,4519323⟩,
  ⟨4280657,4519195⟩,
  ⟨4280523,4519067⟩,
  ⟨4280388,4518938⟩,
  ⟨4280253,4518810⟩,
  ⟨4280118,4518682⟩,
  ⟨4279983,4518553⟩,
  ⟨4279849,4518425⟩,
  ⟨4279714,4518297⟩,
  ⟨4279579,4518169⟩,
  ⟨4279445,4518041⟩,
  ⟨4279310,4517913⟩,
  ⟨4279176,4517785⟩,
  ⟨4279041,4517657⟩,
  ⟨4278907,4517529⟩,
  ⟨4278772,4517401⟩,
  ⟨4278638,4517273⟩,
  ⟨4278504,4517145⟩,
  ⟨4278369,4517017⟩,
  ⟨4278235,4516889⟩,
  ⟨4278101,4516762⟩,
  ⟨4277967,4516634⟩,
  ⟨4277833,4516506⟩,
  ⟨4277698,4516379⟩,
  ⟨4277564,4516251⟩,
  ⟨4277430,4516123⟩,
  ⟨4277296,4515996⟩,
  ⟨4277162,4515868⟩,
  ⟨4277028,4515741⟩,
  ⟨4276895,4515614⟩,
  ⟨4276761,4515486⟩
]

theorem screenB577900Block03296_03328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03296 screenB577900Boundary03328 screenB577900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3296 screenB577900Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03328_03360 : List CellEndpoint := [
  ⟨4276627,4515359⟩,
  ⟨4276493,4515231⟩,
  ⟨4276359,4515104⟩,
  ⟨4276226,4514977⟩,
  ⟨4276092,4514850⟩,
  ⟨4275958,4514722⟩,
  ⟨4275825,4514595⟩,
  ⟨4275691,4514468⟩,
  ⟨4275558,4514341⟩,
  ⟨4275424,4514214⟩,
  ⟨4275291,4514087⟩,
  ⟨4275157,4513960⟩,
  ⟨4275024,4513833⟩,
  ⟨4274890,4513706⟩,
  ⟨4274757,4513579⟩,
  ⟨4274624,4513452⟩,
  ⟨4274491,4513326⟩,
  ⟨4274357,4513199⟩,
  ⟨4274224,4513072⟩,
  ⟨4274091,4512945⟩,
  ⟨4273958,4512819⟩,
  ⟨4273825,4512692⟩,
  ⟨4273692,4512566⟩,
  ⟨4273559,4512439⟩,
  ⟨4273426,4512312⟩,
  ⟨4273293,4512186⟩,
  ⟨4273160,4512060⟩,
  ⟨4273027,4511933⟩,
  ⟨4272894,4511807⟩,
  ⟨4272762,4511680⟩,
  ⟨4272629,4511554⟩,
  ⟨4272496,4511428⟩
]

theorem screenB577900Block03328_03360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03328 screenB577900Boundary03360 screenB577900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3328 screenB577900Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03360_03392 : List CellEndpoint := [
  ⟨4272364,4511301⟩,
  ⟨4272231,4511175⟩,
  ⟨4272098,4511049⟩,
  ⟨4271966,4510923⟩,
  ⟨4271833,4510797⟩,
  ⟨4271701,4510671⟩,
  ⟨4271568,4510545⟩,
  ⟨4271436,4510419⟩,
  ⟨4271304,4510293⟩,
  ⟨4271171,4510167⟩,
  ⟨4271039,4510041⟩,
  ⟨4270907,4509915⟩,
  ⟨4270774,4509789⟩,
  ⟨4270642,4509663⟩,
  ⟨4270510,4509537⟩,
  ⟨4270378,4509412⟩,
  ⟨4270246,4509286⟩,
  ⟨4270114,4509160⟩,
  ⟨4269982,4509035⟩,
  ⟨4269850,4508909⟩,
  ⟨4269718,4508784⟩,
  ⟨4269586,4508658⟩,
  ⟨4269454,4508532⟩,
  ⟨4269322,4508407⟩,
  ⟨4269190,4508282⟩,
  ⟨4269058,4508156⟩,
  ⟨4268927,4508031⟩,
  ⟨4268795,4507905⟩,
  ⟨4268663,4507780⟩,
  ⟨4268532,4507655⟩,
  ⟨4268400,4507530⟩,
  ⟨4268268,4507404⟩
]

theorem screenB577900Block03360_03392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03360 screenB577900Boundary03392 screenB577900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3360 screenB577900Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03392_03424 : List CellEndpoint := [
  ⟨4268137,4507279⟩,
  ⟨4268005,4507154⟩,
  ⟨4267874,4507029⟩,
  ⟨4267743,4506904⟩,
  ⟨4267611,4506779⟩,
  ⟨4267480,4506654⟩,
  ⟨4267348,4506529⟩,
  ⟨4267217,4506404⟩,
  ⟨4267086,4506279⟩,
  ⟨4266955,4506154⟩,
  ⟨4266823,4506029⟩,
  ⟨4266692,4505905⟩,
  ⟨4266561,4505780⟩,
  ⟨4266430,4505655⟩,
  ⟨4266299,4505530⟩,
  ⟨4266168,4505406⟩,
  ⟨4266037,4505281⟩,
  ⟨4265906,4505157⟩,
  ⟨4265775,4505032⟩,
  ⟨4265644,4504907⟩,
  ⟨4265514,4504783⟩,
  ⟨4265383,4504659⟩,
  ⟨4265252,4504534⟩,
  ⟨4265121,4504410⟩,
  ⟨4264991,4504285⟩,
  ⟨4264860,4504161⟩,
  ⟨4264729,4504037⟩,
  ⟨4264599,4503912⟩,
  ⟨4264468,4503788⟩,
  ⟨4264338,4503664⟩,
  ⟨4264207,4503540⟩,
  ⟨4264077,4503416⟩
]

theorem screenB577900Block03392_03424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03392 screenB577900Boundary03424 screenB577900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3392 screenB577900Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03424_03456 : List CellEndpoint := [
  ⟨4263946,4503292⟩,
  ⟨4263816,4503168⟩,
  ⟨4263685,4503044⟩,
  ⟨4263555,4502920⟩,
  ⟨4263425,4502796⟩,
  ⟨4263295,4502672⟩,
  ⟨4263164,4502548⟩,
  ⟨4263034,4502424⟩,
  ⟨4262904,4502300⟩,
  ⟨4262774,4502176⟩,
  ⟨4262644,4502052⟩,
  ⟨4262514,4501929⟩,
  ⟨4262384,4501805⟩,
  ⟨4262254,4501681⟩,
  ⟨4262124,4501558⟩,
  ⟨4261994,4501434⟩,
  ⟨4261864,4501311⟩,
  ⟨4261734,4501187⟩,
  ⟨4261604,4501063⟩,
  ⟨4261475,4500940⟩,
  ⟨4261345,4500817⟩,
  ⟨4261215,4500693⟩,
  ⟨4261085,4500570⟩,
  ⟨4260956,4500446⟩,
  ⟨4260826,4500323⟩,
  ⟨4260697,4500200⟩,
  ⟨4260567,4500077⟩,
  ⟨4260438,4499953⟩,
  ⟨4260308,4499830⟩,
  ⟨4260179,4499707⟩,
  ⟨4260049,4499584⟩,
  ⟨4259920,4499461⟩
]

theorem screenB577900Block03424_03456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03424 screenB577900Boundary03456 screenB577900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3424 screenB577900Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03456_03488 : List CellEndpoint := [
  ⟨4259791,4499338⟩,
  ⟨4259661,4499215⟩,
  ⟨4259532,4499092⟩,
  ⟨4259403,4498969⟩,
  ⟨4259274,4498846⟩,
  ⟨4259144,4498723⟩,
  ⟨4259015,4498600⟩,
  ⟨4258886,4498477⟩,
  ⟨4258757,4498355⟩,
  ⟨4258628,4498232⟩,
  ⟨4258499,4498109⟩,
  ⟨4258370,4497986⟩,
  ⟨4258241,4497864⟩,
  ⟨4258112,4497741⟩,
  ⟨4257984,4497619⟩,
  ⟨4257855,4497496⟩,
  ⟨4257726,4497373⟩,
  ⟨4257597,4497251⟩,
  ⟨4257468,4497129⟩,
  ⟨4257340,4497006⟩,
  ⟨4257211,4496884⟩,
  ⟨4257082,4496761⟩,
  ⟨4256954,4496639⟩,
  ⟨4256825,4496517⟩,
  ⟨4256697,4496394⟩,
  ⟨4256568,4496272⟩,
  ⟨4256440,4496150⟩,
  ⟨4256311,4496028⟩,
  ⟨4256183,4495906⟩,
  ⟨4256055,4495784⟩,
  ⟨4255926,4495661⟩,
  ⟨4255798,4495539⟩
]

theorem screenB577900Block03456_03488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03456 screenB577900Boundary03488 screenB577900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3456 screenB577900Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03488_03520 : List CellEndpoint := [
  ⟨4255670,4495417⟩,
  ⟨4255542,4495295⟩,
  ⟨4255413,4495173⟩,
  ⟨4255285,4495052⟩,
  ⟨4255157,4494930⟩,
  ⟨4255029,4494808⟩,
  ⟨4254901,4494686⟩,
  ⟨4254773,4494564⟩,
  ⟨4254645,4494442⟩,
  ⟨4254517,4494321⟩,
  ⟨4254389,4494199⟩,
  ⟨4254261,4494077⟩,
  ⟨4254133,4493956⟩,
  ⟨4254005,4493834⟩,
  ⟨4253878,4493712⟩,
  ⟨4253750,4493591⟩,
  ⟨4253622,4493469⟩,
  ⟨4253494,4493348⟩,
  ⟨4253367,4493227⟩,
  ⟨4253239,4493105⟩,
  ⟨4253112,4492984⟩,
  ⟨4252984,4492862⟩,
  ⟨4252856,4492741⟩,
  ⟨4252729,4492620⟩,
  ⟨4252601,4492499⟩,
  ⟨4252474,4492377⟩,
  ⟨4252347,4492256⟩,
  ⟨4252219,4492135⟩,
  ⟨4252092,4492014⟩,
  ⟨4251965,4491893⟩,
  ⟨4251837,4491772⟩,
  ⟨4251710,4491651⟩
]

theorem screenB577900Block03488_03520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03488 screenB577900Boundary03520 screenB577900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3488 screenB577900Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03520_03552 : List CellEndpoint := [
  ⟨4251583,4491530⟩,
  ⟨4251456,4491409⟩,
  ⟨4251329,4491288⟩,
  ⟨4251202,4491167⟩,
  ⟨4251074,4491046⟩,
  ⟨4250947,4490925⟩,
  ⟨4250820,4490804⟩,
  ⟨4250693,4490683⟩,
  ⟨4250566,4490563⟩,
  ⟨4250440,4490442⟩,
  ⟨4250313,4490321⟩,
  ⟨4250186,4490201⟩,
  ⟨4250059,4490080⟩,
  ⟨4249932,4489959⟩,
  ⟨4249805,4489839⟩,
  ⟨4249679,4489718⟩,
  ⟨4249552,4489598⟩,
  ⟨4249425,4489477⟩,
  ⟨4249299,4489357⟩,
  ⟨4249172,4489236⟩,
  ⟨4249046,4489116⟩,
  ⟨4248919,4488996⟩,
  ⟨4248793,4488875⟩,
  ⟨4248666,4488755⟩,
  ⟨4248540,4488635⟩,
  ⟨4248413,4488515⟩,
  ⟨4248287,4488394⟩,
  ⟨4248161,4488274⟩,
  ⟨4248034,4488154⟩,
  ⟨4247908,4488034⟩,
  ⟨4247782,4487914⟩,
  ⟨4247656,4487794⟩
]

theorem screenB577900Block03520_03552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03520 screenB577900Boundary03552 screenB577900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3520 screenB577900Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03552_03584 : List CellEndpoint := [
  ⟨4247530,4487674⟩,
  ⟨4247403,4487554⟩,
  ⟨4247277,4487434⟩,
  ⟨4247151,4487314⟩,
  ⟨4247025,4487194⟩,
  ⟨4246899,4487074⟩,
  ⟨4246773,4486955⟩,
  ⟨4246647,4486835⟩,
  ⟨4246521,4486715⟩,
  ⟨4246395,4486595⟩,
  ⟨4246270,4486476⟩,
  ⟨4246144,4486356⟩,
  ⟨4246018,4486236⟩,
  ⟨4245892,4486117⟩,
  ⟨4245767,4485997⟩,
  ⟨4245641,4485878⟩,
  ⟨4245515,4485758⟩,
  ⟨4245390,4485639⟩,
  ⟨4245264,4485519⟩,
  ⟨4245138,4485400⟩,
  ⟨4245013,4485280⟩,
  ⟨4244887,4485161⟩,
  ⟨4244762,4485042⟩,
  ⟨4244636,4484922⟩,
  ⟨4244511,4484803⟩,
  ⟨4244386,4484684⟩,
  ⟨4244260,4484565⟩,
  ⟨4244135,4484445⟩,
  ⟨4244010,4484326⟩,
  ⟨4243885,4484207⟩,
  ⟨4243759,4484088⟩,
  ⟨4243634,4483969⟩
]

theorem screenB577900Block03552_03584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03552 screenB577900Boundary03584 screenB577900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3552 screenB577900Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03584_03616 : List CellEndpoint := [
  ⟨4243509,4483850⟩,
  ⟨4243384,4483731⟩,
  ⟨4243259,4483612⟩,
  ⟨4243134,4483493⟩,
  ⟨4243009,4483374⟩,
  ⟨4242884,4483255⟩,
  ⟨4242759,4483136⟩,
  ⟨4242634,4483018⟩,
  ⟨4242509,4482899⟩,
  ⟨4242384,4482780⟩,
  ⟨4242259,4482661⟩,
  ⟨4242134,4482543⟩,
  ⟨4242010,4482424⟩,
  ⟨4241885,4482305⟩,
  ⟨4241760,4482187⟩,
  ⟨4241636,4482068⟩,
  ⟨4241511,4481950⟩,
  ⟨4241386,4481831⟩,
  ⟨4241262,4481712⟩,
  ⟨4241137,4481594⟩,
  ⟨4241013,4481476⟩,
  ⟨4240888,4481357⟩,
  ⟨4240764,4481239⟩,
  ⟨4240639,4481121⟩,
  ⟨4240515,4481002⟩,
  ⟨4240390,4480884⟩,
  ⟨4240266,4480766⟩,
  ⟨4240142,4480647⟩,
  ⟨4240018,4480529⟩,
  ⟨4239893,4480411⟩,
  ⟨4239769,4480293⟩,
  ⟨4239645,4480175⟩
]

theorem screenB577900Block03584_03616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03584 screenB577900Boundary03616 screenB577900Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3584 screenB577900Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03616_03648 : List CellEndpoint := [
  ⟨4239521,4480057⟩,
  ⟨4239397,4479939⟩,
  ⟨4239273,4479821⟩,
  ⟨4239148,4479703⟩,
  ⟨4239024,4479585⟩,
  ⟨4238900,4479467⟩,
  ⟨4238777,4479349⟩,
  ⟨4238653,4479231⟩,
  ⟨4238529,4479113⟩,
  ⟨4238405,4478996⟩,
  ⟨4238281,4478878⟩,
  ⟨4238157,4478760⟩,
  ⟨4238033,4478642⟩,
  ⟨4237910,4478525⟩,
  ⟨4237786,4478407⟩,
  ⟨4237662,4478289⟩,
  ⟨4237539,4478172⟩,
  ⟨4237415,4478054⟩,
  ⟨4237291,4477937⟩,
  ⟨4237168,4477819⟩,
  ⟨4237044,4477702⟩,
  ⟨4236921,4477584⟩,
  ⟨4236797,4477467⟩,
  ⟨4236674,4477349⟩,
  ⟨4236550,4477232⟩,
  ⟨4236427,4477115⟩,
  ⟨4236304,4476997⟩,
  ⟨4236180,4476880⟩,
  ⟨4236057,4476763⟩,
  ⟨4235934,4476646⟩,
  ⟨4235811,4476529⟩,
  ⟨4235687,4476411⟩
]

theorem screenB577900Block03616_03648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03616 screenB577900Boundary03648 screenB577900Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3616 screenB577900Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03648_03680 : List CellEndpoint := [
  ⟨4235564,4476294⟩,
  ⟨4235441,4476177⟩,
  ⟨4235318,4476060⟩,
  ⟨4235195,4475943⟩,
  ⟨4235072,4475826⟩,
  ⟨4234949,4475709⟩,
  ⟨4234826,4475592⟩,
  ⟨4234703,4475475⟩,
  ⟨4234580,4475358⟩,
  ⟨4234457,4475242⟩,
  ⟨4234334,4475125⟩,
  ⟨4234211,4475008⟩,
  ⟨4234089,4474891⟩,
  ⟨4233966,4474774⟩,
  ⟨4233843,4474658⟩,
  ⟨4233720,4474541⟩,
  ⟨4233598,4474424⟩,
  ⟨4233475,4474308⟩,
  ⟨4233352,4474191⟩,
  ⟨4233230,4474075⟩,
  ⟨4233107,4473958⟩,
  ⟨4232985,4473841⟩,
  ⟨4232862,4473725⟩,
  ⟨4232740,4473609⟩,
  ⟨4232617,4473492⟩,
  ⟨4232495,4473376⟩,
  ⟨4232373,4473259⟩,
  ⟨4232250,4473143⟩,
  ⟨4232128,4473027⟩,
  ⟨4232006,4472910⟩,
  ⟨4231883,4472794⟩,
  ⟨4231761,4472678⟩
]

theorem screenB577900Block03648_03680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03648 screenB577900Boundary03680 screenB577900Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3648 screenB577900Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03680_03712 : List CellEndpoint := [
  ⟨4231639,4472562⟩,
  ⟨4231517,4472446⟩,
  ⟨4231395,4472329⟩,
  ⟨4231273,4472213⟩,
  ⟨4231151,4472097⟩,
  ⟨4231028,4471981⟩,
  ⟨4230906,4471865⟩,
  ⟨4230784,4471749⟩,
  ⟨4230662,4471633⟩,
  ⟨4230541,4471517⟩,
  ⟨4230419,4471401⟩,
  ⟨4230297,4471286⟩,
  ⟨4230175,4471170⟩,
  ⟨4230053,4471054⟩,
  ⟨4229931,4470938⟩,
  ⟨4229810,4470822⟩,
  ⟨4229688,4470707⟩,
  ⟨4229566,4470591⟩,
  ⟨4229445,4470475⟩,
  ⟨4229323,4470360⟩,
  ⟨4229201,4470244⟩,
  ⟨4229080,4470128⟩,
  ⟨4228958,4470013⟩,
  ⟨4228837,4469897⟩,
  ⟨4228715,4469782⟩,
  ⟨4228594,4469666⟩,
  ⟨4228472,4469551⟩,
  ⟨4228351,4469435⟩,
  ⟨4228230,4469320⟩,
  ⟨4228108,4469205⟩,
  ⟨4227987,4469089⟩,
  ⟨4227866,4468974⟩
]

theorem screenB577900Block03680_03712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03680 screenB577900Boundary03712 screenB577900Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3680 screenB577900Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03712_03744 : List CellEndpoint := [
  ⟨4227744,4468859⟩,
  ⟨4227623,4468743⟩,
  ⟨4227502,4468628⟩,
  ⟨4227381,4468513⟩,
  ⟨4227260,4468398⟩,
  ⟨4227139,4468283⟩,
  ⟨4227018,4468168⟩,
  ⟨4226897,4468053⟩,
  ⟨4226776,4467937⟩,
  ⟨4226655,4467822⟩,
  ⟨4226534,4467707⟩,
  ⟨4226413,4467592⟩,
  ⟨4226292,4467478⟩,
  ⟨4226171,4467363⟩,
  ⟨4226050,4467248⟩,
  ⟨4225929,4467133⟩,
  ⟨4225808,4467018⟩,
  ⟨4225688,4466903⟩,
  ⟨4225567,4466788⟩,
  ⟨4225446,4466674⟩,
  ⟨4225326,4466559⟩,
  ⟨4225205,4466444⟩,
  ⟨4225084,4466330⟩,
  ⟨4224964,4466215⟩,
  ⟨4224843,4466100⟩,
  ⟨4224723,4465986⟩,
  ⟨4224602,4465871⟩,
  ⟨4224482,4465757⟩,
  ⟨4224361,4465642⟩,
  ⟨4224241,4465528⟩,
  ⟨4224121,4465413⟩,
  ⟨4224000,4465299⟩
]

theorem screenB577900Block03712_03744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03712 screenB577900Boundary03744 screenB577900Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3712 screenB577900Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03744_03776 : List CellEndpoint := [
  ⟨4223880,4465185⟩,
  ⟨4223760,4465070⟩,
  ⟨4223640,4464956⟩,
  ⟨4223519,4464842⟩,
  ⟨4223399,4464727⟩,
  ⟨4223279,4464613⟩,
  ⟨4223159,4464499⟩,
  ⟨4223039,4464385⟩,
  ⟨4222919,4464271⟩,
  ⟨4222799,4464156⟩,
  ⟨4222679,4464042⟩,
  ⟨4222559,4463928⟩,
  ⟨4222439,4463814⟩,
  ⟨4222319,4463700⟩,
  ⟨4222199,4463586⟩,
  ⟨4222079,4463472⟩,
  ⟨4221959,4463358⟩,
  ⟨4221839,4463244⟩,
  ⟨4221719,4463131⟩,
  ⟨4221600,4463017⟩,
  ⟨4221480,4462903⟩,
  ⟨4221360,4462789⟩,
  ⟨4221241,4462675⟩,
  ⟨4221121,4462562⟩,
  ⟨4221001,4462448⟩,
  ⟨4220882,4462334⟩,
  ⟨4220762,4462220⟩,
  ⟨4220643,4462107⟩,
  ⟨4220523,4461993⟩,
  ⟨4220404,4461880⟩,
  ⟨4220284,4461766⟩,
  ⟨4220165,4461653⟩
]

theorem screenB577900Block03744_03776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03744 screenB577900Boundary03776 screenB577900Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3744 screenB577900Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03776_03808 : List CellEndpoint := [
  ⟨4220045,4461539⟩,
  ⟨4219926,4461426⟩,
  ⟨4219807,4461312⟩,
  ⟨4219687,4461199⟩,
  ⟨4219568,4461085⟩,
  ⟨4219449,4460972⟩,
  ⟨4219330,4460859⟩,
  ⟨4219210,4460745⟩,
  ⟨4219091,4460632⟩,
  ⟨4218972,4460519⟩,
  ⟨4218853,4460406⟩,
  ⟨4218734,4460292⟩,
  ⟨4218615,4460179⟩,
  ⟨4218496,4460066⟩,
  ⟨4218377,4459953⟩,
  ⟨4218258,4459840⟩,
  ⟨4218139,4459727⟩,
  ⟨4218020,4459614⟩,
  ⟨4217901,4459501⟩,
  ⟨4217782,4459388⟩,
  ⟨4217664,4459275⟩,
  ⟨4217545,4459162⟩,
  ⟨4217426,4459049⟩,
  ⟨4217307,4458936⟩,
  ⟨4217189,4458823⟩,
  ⟨4217070,4458711⟩,
  ⟨4216951,4458598⟩,
  ⟨4216833,4458485⟩,
  ⟨4216714,4458372⟩,
  ⟨4216595,4458260⟩,
  ⟨4216477,4458147⟩,
  ⟨4216358,4458034⟩
]

theorem screenB577900Block03776_03808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03776 screenB577900Boundary03808 screenB577900Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3776 screenB577900Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03808_03840 : List CellEndpoint := [
  ⟨4216240,4457922⟩,
  ⟨4216121,4457809⟩,
  ⟨4216003,4457696⟩,
  ⟨4215885,4457584⟩,
  ⟨4215766,4457471⟩,
  ⟨4215648,4457359⟩,
  ⟨4215530,4457246⟩,
  ⟨4215411,4457134⟩,
  ⟨4215293,4457022⟩,
  ⟨4215175,4456909⟩,
  ⟨4215057,4456797⟩,
  ⟨4214938,4456685⟩,
  ⟨4214820,4456572⟩,
  ⟨4214702,4456460⟩,
  ⟨4214584,4456348⟩,
  ⟨4214466,4456235⟩,
  ⟨4214348,4456123⟩,
  ⟨4214230,4456011⟩,
  ⟨4214112,4455899⟩,
  ⟨4213994,4455787⟩,
  ⟨4213876,4455675⟩,
  ⟨4213758,4455563⟩,
  ⟨4213640,4455451⟩,
  ⟨4213523,4455339⟩,
  ⟨4213405,4455227⟩,
  ⟨4213287,4455115⟩,
  ⟨4213169,4455003⟩,
  ⟨4213051,4454891⟩,
  ⟨4212934,4454779⟩,
  ⟨4212816,4454667⟩,
  ⟨4212698,4454555⟩,
  ⟨4212581,4454444⟩
]

theorem screenB577900Block03808_03840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03808 screenB577900Boundary03840 screenB577900Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3808 screenB577900Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03840_03872 : List CellEndpoint := [
  ⟨4212463,4454332⟩,
  ⟨4212346,4454220⟩,
  ⟨4212228,4454108⟩,
  ⟨4212111,4453997⟩,
  ⟨4211993,4453885⟩,
  ⟨4211876,4453773⟩,
  ⟨4211758,4453662⟩,
  ⟨4211641,4453550⟩,
  ⟨4211523,4453439⟩,
  ⟨4211406,4453327⟩,
  ⟨4211289,4453216⟩,
  ⟨4211171,4453104⟩,
  ⟨4211054,4452993⟩,
  ⟨4210937,4452881⟩,
  ⟨4210820,4452770⟩,
  ⟨4210703,4452658⟩,
  ⟨4210585,4452547⟩,
  ⟨4210468,4452436⟩,
  ⟨4210351,4452324⟩,
  ⟨4210234,4452213⟩,
  ⟨4210117,4452102⟩,
  ⟨4210000,4451991⟩,
  ⟨4209883,4451880⟩,
  ⟨4209766,4451768⟩,
  ⟨4209649,4451657⟩,
  ⟨4209532,4451546⟩,
  ⟨4209415,4451435⟩,
  ⟨4209299,4451324⟩,
  ⟨4209182,4451213⟩,
  ⟨4209065,4451102⟩,
  ⟨4208948,4450991⟩,
  ⟨4208831,4450880⟩
]

theorem screenB577900Block03840_03872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03840 screenB577900Boundary03872 screenB577900Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3840 screenB577900Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03872_03904 : List CellEndpoint := [
  ⟨4208715,4450769⟩,
  ⟨4208598,4450658⟩,
  ⟨4208481,4450547⟩,
  ⟨4208365,4450436⟩,
  ⟨4208248,4450326⟩,
  ⟨4208132,4450215⟩,
  ⟨4208015,4450104⟩,
  ⟨4207898,4449993⟩,
  ⟨4207782,4449883⟩,
  ⟨4207666,4449772⟩,
  ⟨4207549,4449661⟩,
  ⟨4207433,4449551⟩,
  ⟨4207316,4449440⟩,
  ⟨4207200,4449329⟩,
  ⟨4207084,4449219⟩,
  ⟨4206967,4449108⟩,
  ⟨4206851,4448998⟩,
  ⟨4206735,4448887⟩,
  ⟨4206619,4448777⟩,
  ⟨4206502,4448666⟩,
  ⟨4206386,4448556⟩,
  ⟨4206270,4448446⟩,
  ⟨4206154,4448335⟩,
  ⟨4206038,4448225⟩,
  ⟨4205922,4448115⟩,
  ⟨4205806,4448004⟩,
  ⟨4205690,4447894⟩,
  ⟨4205574,4447784⟩,
  ⟨4205458,4447674⟩,
  ⟨4205342,4447564⟩,
  ⟨4205226,4447453⟩,
  ⟨4205110,4447343⟩
]

theorem screenB577900Block03872_03904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03872 screenB577900Boundary03904 screenB577900Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3872 screenB577900Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03904_03936 : List CellEndpoint := [
  ⟨4204994,4447233⟩,
  ⟨4204878,4447123⟩,
  ⟨4204763,4447013⟩,
  ⟨4204647,4446903⟩,
  ⟨4204531,4446793⟩,
  ⟨4204415,4446683⟩,
  ⟨4204300,4446573⟩,
  ⟨4204184,4446463⟩,
  ⟨4204068,4446353⟩,
  ⟨4203953,4446243⟩,
  ⟨4203837,4446134⟩,
  ⟨4203722,4446024⟩,
  ⟨4203606,4445914⟩,
  ⟨4203491,4445804⟩,
  ⟨4203375,4445694⟩,
  ⟨4203260,4445585⟩,
  ⟨4203144,4445475⟩,
  ⟨4203029,4445365⟩,
  ⟨4202913,4445256⟩,
  ⟨4202798,4445146⟩,
  ⟨4202683,4445037⟩,
  ⟨4202567,4444927⟩,
  ⟨4202452,4444817⟩,
  ⟨4202337,4444708⟩,
  ⟨4202222,4444598⟩,
  ⟨4202107,4444489⟩,
  ⟨4201991,4444380⟩,
  ⟨4201876,4444270⟩,
  ⟨4201761,4444161⟩,
  ⟨4201646,4444051⟩,
  ⟨4201531,4443942⟩,
  ⟨4201416,4443833⟩
]

theorem screenB577900Block03904_03936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03904 screenB577900Boundary03936 screenB577900Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3904 screenB577900Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03936_03968 : List CellEndpoint := [
  ⟨4201301,4443723⟩,
  ⟨4201186,4443614⟩,
  ⟨4201071,4443505⟩,
  ⟨4200956,4443396⟩,
  ⟨4200841,4443287⟩,
  ⟨4200726,4443177⟩,
  ⟨4200611,4443068⟩,
  ⟨4200497,4442959⟩,
  ⟨4200382,4442850⟩,
  ⟨4200267,4442741⟩,
  ⟨4200152,4442632⟩,
  ⟨4200038,4442523⟩,
  ⟨4199923,4442414⟩,
  ⟨4199808,4442305⟩,
  ⟨4199694,4442196⟩,
  ⟨4199579,4442087⟩,
  ⟨4199464,4441978⟩,
  ⟨4199350,4441870⟩,
  ⟨4199235,4441761⟩,
  ⟨4199121,4441652⟩,
  ⟨4199006,4441543⟩,
  ⟨4198892,4441434⟩,
  ⟨4198778,4441326⟩,
  ⟨4198663,4441217⟩,
  ⟨4198549,4441108⟩,
  ⟨4198434,4441000⟩,
  ⟨4198320,4440891⟩,
  ⟨4198206,4440782⟩,
  ⟨4198092,4440674⟩,
  ⟨4197977,4440565⟩,
  ⟨4197863,4440457⟩,
  ⟨4197749,4440348⟩
]

theorem screenB577900Block03936_03968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03936 screenB577900Boundary03968 screenB577900Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3936 screenB577900Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03968_04000 : List CellEndpoint := [
  ⟨4197635,4440240⟩,
  ⟨4197521,4440131⟩,
  ⟨4197406,4440023⟩,
  ⟨4197292,4439914⟩,
  ⟨4197178,4439806⟩,
  ⟨4197064,4439698⟩,
  ⟨4196950,4439589⟩,
  ⟨4196836,4439481⟩,
  ⟨4196722,4439373⟩,
  ⟨4196608,4439265⟩,
  ⟨4196494,4439156⟩,
  ⟨4196381,4439048⟩,
  ⟨4196267,4438940⟩,
  ⟨4196153,4438832⟩,
  ⟨4196039,4438724⟩,
  ⟨4195925,4438616⟩,
  ⟨4195812,4438507⟩,
  ⟨4195698,4438399⟩,
  ⟨4195584,4438291⟩,
  ⟨4195471,4438183⟩,
  ⟨4195357,4438075⟩,
  ⟨4195243,4437967⟩,
  ⟨4195130,4437859⟩,
  ⟨4195016,4437752⟩,
  ⟨4194903,4437644⟩,
  ⟨4194789,4437536⟩,
  ⟨4194675,4437428⟩,
  ⟨4194562,4437320⟩,
  ⟨4194449,4437212⟩,
  ⟨4194335,4437105⟩,
  ⟨4194222,4436997⟩,
  ⟨4194108,4436889⟩
]

theorem screenB577900Block03968_04000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03968 screenB577900Boundary04000 screenB577900Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 3968 screenB577900Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04000_04032 : List CellEndpoint := [
  ⟨4193995,4436782⟩,
  ⟨4193882,4436674⟩,
  ⟨4193768,4436566⟩,
  ⟨4193655,4436459⟩,
  ⟨4193542,4436351⟩,
  ⟨4193429,4436243⟩,
  ⟨4193316,4436136⟩,
  ⟨4193202,4436028⟩,
  ⟨4193089,4435921⟩,
  ⟨4192976,4435813⟩,
  ⟨4192863,4435706⟩,
  ⟨4192750,4435599⟩,
  ⟨4192637,4435491⟩,
  ⟨4192524,4435384⟩,
  ⟨4192411,4435276⟩,
  ⟨4192298,4435169⟩,
  ⟨4192185,4435062⟩,
  ⟨4192072,4434955⟩,
  ⟨4191959,4434847⟩,
  ⟨4191846,4434740⟩,
  ⟨4191734,4434633⟩,
  ⟨4191621,4434526⟩,
  ⟨4191508,4434419⟩,
  ⟨4191395,4434311⟩,
  ⟨4191283,4434204⟩,
  ⟨4191170,4434097⟩,
  ⟨4191057,4433990⟩,
  ⟨4190944,4433883⟩,
  ⟨4190832,4433776⟩,
  ⟨4190719,4433669⟩,
  ⟨4190607,4433562⟩,
  ⟨4190494,4433455⟩
]

theorem screenB577900Block04000_04032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04000 screenB577900Boundary04032 screenB577900Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4000 screenB577900Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04032_04064 : List CellEndpoint := [
  ⟨4190382,4433348⟩,
  ⟨4190269,4433242⟩,
  ⟨4190157,4433135⟩,
  ⟨4190044,4433028⟩,
  ⟨4189932,4432921⟩,
  ⟨4189819,4432814⟩,
  ⟨4189707,4432707⟩,
  ⟨4189595,4432601⟩,
  ⟨4189482,4432494⟩,
  ⟨4189370,4432387⟩,
  ⟨4189258,4432281⟩,
  ⟨4189145,4432174⟩,
  ⟨4189033,4432067⟩,
  ⟨4188921,4431961⟩,
  ⟨4188809,4431854⟩,
  ⟨4188697,4431748⟩,
  ⟨4188584,4431641⟩,
  ⟨4188472,4431535⟩,
  ⟨4188360,4431428⟩,
  ⟨4188248,4431322⟩,
  ⟨4188136,4431215⟩,
  ⟨4188024,4431109⟩,
  ⟨4187912,4431002⟩,
  ⟨4187800,4430896⟩,
  ⟨4187688,4430790⟩,
  ⟨4187576,4430683⟩,
  ⟨4187465,4430577⟩,
  ⟨4187353,4430471⟩,
  ⟨4187241,4430365⟩,
  ⟨4187129,4430258⟩,
  ⟨4187017,4430152⟩,
  ⟨4186906,4430046⟩
]

theorem screenB577900Block04032_04064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04032 screenB577900Boundary04064 screenB577900Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4032 screenB577900Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows04064_04096 : List CellEndpoint := [
  ⟨4186794,4429940⟩,
  ⟨4186682,4429834⟩,
  ⟨4186570,4429728⟩,
  ⟨4186459,4429622⟩,
  ⟨4186347,4429516⟩,
  ⟨4186236,4429410⟩,
  ⟨4186124,4429304⟩,
  ⟨4186012,4429198⟩,
  ⟨4185901,4429092⟩,
  ⟨4185789,4428986⟩,
  ⟨4185678,4428880⟩,
  ⟨4185566,4428774⟩,
  ⟨4185455,4428668⟩,
  ⟨4185344,4428562⟩,
  ⟨4185232,4428456⟩,
  ⟨4185121,4428351⟩,
  ⟨4185009,4428245⟩,
  ⟨4184898,4428139⟩,
  ⟨4184787,4428033⟩,
  ⟨4184676,4427928⟩,
  ⟨4184564,4427822⟩,
  ⟨4184453,4427716⟩,
  ⟨4184342,4427611⟩,
  ⟨4184231,4427505⟩,
  ⟨4184120,4427400⟩,
  ⟨4184009,4427294⟩,
  ⟨4183897,4427189⟩,
  ⟨4183786,4427083⟩,
  ⟨4183675,4426978⟩,
  ⟨4183564,4426872⟩,
  ⟨4183453,4426767⟩,
  ⟨4183342,4426661⟩
]

theorem screenB577900Block04064_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04064 screenB577900Boundary04096 screenB577900Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 4064 screenB577900Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows03072_03136 : List CellEndpoint := screenB577900Rows03072_03104++screenB577900Rows03104_03136
theorem screenB577900Block03072_03136 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary03136 screenB577900Rows03072_03136 :=
  screenB577900Block03072_03104.append screenB577900Block03104_03136

def screenB577900Rows03136_03200 : List CellEndpoint := screenB577900Rows03136_03168++screenB577900Rows03168_03200
theorem screenB577900Block03136_03200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03136 screenB577900Boundary03200 screenB577900Rows03136_03200 :=
  screenB577900Block03136_03168.append screenB577900Block03168_03200

def screenB577900Rows03072_03200 : List CellEndpoint := screenB577900Rows03072_03136++screenB577900Rows03136_03200
theorem screenB577900Block03072_03200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary03200 screenB577900Rows03072_03200 :=
  screenB577900Block03072_03136.append screenB577900Block03136_03200

def screenB577900Rows03200_03264 : List CellEndpoint := screenB577900Rows03200_03232++screenB577900Rows03232_03264
theorem screenB577900Block03200_03264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03200 screenB577900Boundary03264 screenB577900Rows03200_03264 :=
  screenB577900Block03200_03232.append screenB577900Block03232_03264

def screenB577900Rows03264_03328 : List CellEndpoint := screenB577900Rows03264_03296++screenB577900Rows03296_03328
theorem screenB577900Block03264_03328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03264 screenB577900Boundary03328 screenB577900Rows03264_03328 :=
  screenB577900Block03264_03296.append screenB577900Block03296_03328

def screenB577900Rows03200_03328 : List CellEndpoint := screenB577900Rows03200_03264++screenB577900Rows03264_03328
theorem screenB577900Block03200_03328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03200 screenB577900Boundary03328 screenB577900Rows03200_03328 :=
  screenB577900Block03200_03264.append screenB577900Block03264_03328

def screenB577900Rows03072_03328 : List CellEndpoint := screenB577900Rows03072_03200++screenB577900Rows03200_03328
theorem screenB577900Block03072_03328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary03328 screenB577900Rows03072_03328 :=
  screenB577900Block03072_03200.append screenB577900Block03200_03328

def screenB577900Rows03328_03392 : List CellEndpoint := screenB577900Rows03328_03360++screenB577900Rows03360_03392
theorem screenB577900Block03328_03392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03328 screenB577900Boundary03392 screenB577900Rows03328_03392 :=
  screenB577900Block03328_03360.append screenB577900Block03360_03392

def screenB577900Rows03392_03456 : List CellEndpoint := screenB577900Rows03392_03424++screenB577900Rows03424_03456
theorem screenB577900Block03392_03456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03392 screenB577900Boundary03456 screenB577900Rows03392_03456 :=
  screenB577900Block03392_03424.append screenB577900Block03424_03456

def screenB577900Rows03328_03456 : List CellEndpoint := screenB577900Rows03328_03392++screenB577900Rows03392_03456
theorem screenB577900Block03328_03456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03328 screenB577900Boundary03456 screenB577900Rows03328_03456 :=
  screenB577900Block03328_03392.append screenB577900Block03392_03456

def screenB577900Rows03456_03520 : List CellEndpoint := screenB577900Rows03456_03488++screenB577900Rows03488_03520
theorem screenB577900Block03456_03520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03456 screenB577900Boundary03520 screenB577900Rows03456_03520 :=
  screenB577900Block03456_03488.append screenB577900Block03488_03520

def screenB577900Rows03520_03584 : List CellEndpoint := screenB577900Rows03520_03552++screenB577900Rows03552_03584
theorem screenB577900Block03520_03584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03520 screenB577900Boundary03584 screenB577900Rows03520_03584 :=
  screenB577900Block03520_03552.append screenB577900Block03552_03584

def screenB577900Rows03456_03584 : List CellEndpoint := screenB577900Rows03456_03520++screenB577900Rows03520_03584
theorem screenB577900Block03456_03584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03456 screenB577900Boundary03584 screenB577900Rows03456_03584 :=
  screenB577900Block03456_03520.append screenB577900Block03520_03584

def screenB577900Rows03328_03584 : List CellEndpoint := screenB577900Rows03328_03456++screenB577900Rows03456_03584
theorem screenB577900Block03328_03584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03328 screenB577900Boundary03584 screenB577900Rows03328_03584 :=
  screenB577900Block03328_03456.append screenB577900Block03456_03584

def screenB577900Rows03072_03584 : List CellEndpoint := screenB577900Rows03072_03328++screenB577900Rows03328_03584
theorem screenB577900Block03072_03584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary03584 screenB577900Rows03072_03584 :=
  screenB577900Block03072_03328.append screenB577900Block03328_03584

def screenB577900Rows03584_03648 : List CellEndpoint := screenB577900Rows03584_03616++screenB577900Rows03616_03648
theorem screenB577900Block03584_03648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03584 screenB577900Boundary03648 screenB577900Rows03584_03648 :=
  screenB577900Block03584_03616.append screenB577900Block03616_03648

def screenB577900Rows03648_03712 : List CellEndpoint := screenB577900Rows03648_03680++screenB577900Rows03680_03712
theorem screenB577900Block03648_03712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03648 screenB577900Boundary03712 screenB577900Rows03648_03712 :=
  screenB577900Block03648_03680.append screenB577900Block03680_03712

def screenB577900Rows03584_03712 : List CellEndpoint := screenB577900Rows03584_03648++screenB577900Rows03648_03712
theorem screenB577900Block03584_03712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03584 screenB577900Boundary03712 screenB577900Rows03584_03712 :=
  screenB577900Block03584_03648.append screenB577900Block03648_03712

def screenB577900Rows03712_03776 : List CellEndpoint := screenB577900Rows03712_03744++screenB577900Rows03744_03776
theorem screenB577900Block03712_03776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03712 screenB577900Boundary03776 screenB577900Rows03712_03776 :=
  screenB577900Block03712_03744.append screenB577900Block03744_03776

def screenB577900Rows03776_03840 : List CellEndpoint := screenB577900Rows03776_03808++screenB577900Rows03808_03840
theorem screenB577900Block03776_03840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03776 screenB577900Boundary03840 screenB577900Rows03776_03840 :=
  screenB577900Block03776_03808.append screenB577900Block03808_03840

def screenB577900Rows03712_03840 : List CellEndpoint := screenB577900Rows03712_03776++screenB577900Rows03776_03840
theorem screenB577900Block03712_03840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03712 screenB577900Boundary03840 screenB577900Rows03712_03840 :=
  screenB577900Block03712_03776.append screenB577900Block03776_03840

def screenB577900Rows03584_03840 : List CellEndpoint := screenB577900Rows03584_03712++screenB577900Rows03712_03840
theorem screenB577900Block03584_03840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03584 screenB577900Boundary03840 screenB577900Rows03584_03840 :=
  screenB577900Block03584_03712.append screenB577900Block03712_03840

def screenB577900Rows03840_03904 : List CellEndpoint := screenB577900Rows03840_03872++screenB577900Rows03872_03904
theorem screenB577900Block03840_03904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03840 screenB577900Boundary03904 screenB577900Rows03840_03904 :=
  screenB577900Block03840_03872.append screenB577900Block03872_03904

def screenB577900Rows03904_03968 : List CellEndpoint := screenB577900Rows03904_03936++screenB577900Rows03936_03968
theorem screenB577900Block03904_03968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03904 screenB577900Boundary03968 screenB577900Rows03904_03968 :=
  screenB577900Block03904_03936.append screenB577900Block03936_03968

def screenB577900Rows03840_03968 : List CellEndpoint := screenB577900Rows03840_03904++screenB577900Rows03904_03968
theorem screenB577900Block03840_03968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03840 screenB577900Boundary03968 screenB577900Rows03840_03968 :=
  screenB577900Block03840_03904.append screenB577900Block03904_03968

def screenB577900Rows03968_04032 : List CellEndpoint := screenB577900Rows03968_04000++screenB577900Rows04000_04032
theorem screenB577900Block03968_04032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03968 screenB577900Boundary04032 screenB577900Rows03968_04032 :=
  screenB577900Block03968_04000.append screenB577900Block04000_04032

def screenB577900Rows04032_04096 : List CellEndpoint := screenB577900Rows04032_04064++screenB577900Rows04064_04096
theorem screenB577900Block04032_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary04032 screenB577900Boundary04096 screenB577900Rows04032_04096 :=
  screenB577900Block04032_04064.append screenB577900Block04064_04096

def screenB577900Rows03968_04096 : List CellEndpoint := screenB577900Rows03968_04032++screenB577900Rows04032_04096
theorem screenB577900Block03968_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03968 screenB577900Boundary04096 screenB577900Rows03968_04096 :=
  screenB577900Block03968_04032.append screenB577900Block04032_04096

def screenB577900Rows03840_04096 : List CellEndpoint := screenB577900Rows03840_03968++screenB577900Rows03968_04096
theorem screenB577900Block03840_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03840 screenB577900Boundary04096 screenB577900Rows03840_04096 :=
  screenB577900Block03840_03968.append screenB577900Block03968_04096

def screenB577900Rows03584_04096 : List CellEndpoint := screenB577900Rows03584_03840++screenB577900Rows03840_04096
theorem screenB577900Block03584_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03584 screenB577900Boundary04096 screenB577900Rows03584_04096 :=
  screenB577900Block03584_03840.append screenB577900Block03840_04096

def screenB577900Rows03072_04096 : List CellEndpoint := screenB577900Rows03072_03584++screenB577900Rows03584_04096
theorem screenB577900Block03072_04096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary03072 screenB577900Boundary04096 screenB577900Rows03072_04096 :=
  screenB577900Block03072_03584.append screenB577900Block03584_04096

end V8.RealModel.ScreenGrid
