import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows01536_01568 : List CellEndpoint := [
  ⟨4385067,4618787⟩,
  ⟨4384784,4618517⟩,
  ⟨4384501,4618247⟩,
  ⟨4384218,4617977⟩,
  ⟨4383935,4617707⟩,
  ⟨4383653,4617438⟩,
  ⟨4383371,4617168⟩,
  ⟨4383088,4616899⟩,
  ⟨4382806,4616630⟩,
  ⟨4382525,4616361⟩,
  ⟨4382243,4616093⟩,
  ⟨4381961,4615824⟩,
  ⟨4381680,4615556⟩,
  ⟨4381399,4615287⟩,
  ⟨4381118,4615019⟩,
  ⟨4380837,4614751⟩,
  ⟨4380556,4614484⟩,
  ⟨4380276,4614216⟩,
  ⟨4379995,4613949⟩,
  ⟨4379715,4613681⟩,
  ⟨4379435,4613414⟩,
  ⟨4379155,4613147⟩,
  ⟨4378876,4612881⟩,
  ⟨4378596,4612614⟩,
  ⟨4378317,4612347⟩,
  ⟨4378038,4612081⟩,
  ⟨4377759,4611815⟩,
  ⟨4377480,4611549⟩,
  ⟨4377201,4611283⟩,
  ⟨4376922,4611017⟩,
  ⟨4376644,4610752⟩,
  ⟨4376366,4610486⟩
]

theorem screenA213700Block01536_01568 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01536 screenA213700Boundary01568 screenA213700Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1536 screenA213700Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01568_01600 : List CellEndpoint := [
  ⟨4376088,4610221⟩,
  ⟨4375810,4609956⟩,
  ⟨4375532,4609691⟩,
  ⟨4375254,4609426⟩,
  ⟨4374977,4609162⟩,
  ⟨4374700,4608897⟩,
  ⟨4374423,4608633⟩,
  ⟨4374146,4608369⟩,
  ⟨4373869,4608105⟩,
  ⟨4373592,4607841⟩,
  ⟨4373316,4607577⟩,
  ⟨4373039,4607314⟩,
  ⟨4372763,4607050⟩,
  ⟨4372487,4606787⟩,
  ⟨4372211,4606524⟩,
  ⟨4371936,4606261⟩,
  ⟨4371660,4605998⟩,
  ⟨4371385,4605736⟩,
  ⟨4371110,4605473⟩,
  ⟨4370835,4605211⟩,
  ⟨4370560,4604949⟩,
  ⟨4370285,4604687⟩,
  ⟨4370010,4604425⟩,
  ⟨4369736,4604163⟩,
  ⟨4369462,4603902⟩,
  ⟨4369188,4603640⟩,
  ⟨4368914,4603379⟩,
  ⟨4368640,4603118⟩,
  ⟨4368366,4602857⟩,
  ⟨4368093,4602596⟩,
  ⟨4367819,4602335⟩,
  ⟨4367546,4602075⟩
]

theorem screenA213700Block01568_01600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01568 screenA213700Boundary01600 screenA213700Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1568 screenA213700Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01600_01632 : List CellEndpoint := [
  ⟨4367273,4601814⟩,
  ⟨4367000,4601554⟩,
  ⟨4366728,4601294⟩,
  ⟨4366455,4601034⟩,
  ⟨4366183,4600774⟩,
  ⟨4365910,4600515⟩,
  ⟨4365638,4600255⟩,
  ⟨4365366,4599996⟩,
  ⟨4365095,4599737⟩,
  ⟨4364823,4599478⟩,
  ⟨4364551,4599219⟩,
  ⟨4364280,4598960⟩,
  ⟨4364009,4598702⟩,
  ⟨4363738,4598443⟩,
  ⟨4363467,4598185⟩,
  ⟨4363196,4597927⟩,
  ⟨4362926,4597669⟩,
  ⟨4362655,4597411⟩,
  ⟨4362385,4597153⟩,
  ⟨4362115,4596896⟩,
  ⟨4361845,4596638⟩,
  ⟨4361575,4596381⟩,
  ⟨4361306,4596124⟩,
  ⟨4361036,4595867⟩,
  ⟨4360767,4595610⟩,
  ⟨4360498,4595353⟩,
  ⟨4360228,4595097⟩,
  ⟨4359960,4594840⟩,
  ⟨4359691,4594584⟩,
  ⟨4359422,4594328⟩,
  ⟨4359154,4594072⟩,
  ⟨4358885,4593816⟩
]

theorem screenA213700Block01600_01632 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01600 screenA213700Boundary01632 screenA213700Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1600 screenA213700Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01632_01664 : List CellEndpoint := [
  ⟨4358617,4593560⟩,
  ⟨4358349,4593305⟩,
  ⟨4358081,4593049⟩,
  ⟨4357814,4592794⟩,
  ⟨4357546,4592539⟩,
  ⟨4357279,4592284⟩,
  ⟨4357012,4592029⟩,
  ⟨4356744,4591775⟩,
  ⟨4356477,4591520⟩,
  ⟨4356211,4591266⟩,
  ⟨4355944,4591011⟩,
  ⟨4355677,4590757⟩,
  ⟨4355411,4590503⟩,
  ⟨4355145,4590249⟩,
  ⟨4354879,4589996⟩,
  ⟨4354613,4589742⟩,
  ⟨4354347,4589489⟩,
  ⟨4354081,4589236⟩,
  ⟨4353816,4588982⟩,
  ⟨4353551,4588729⟩,
  ⟨4353285,4588477⟩,
  ⟨4353020,4588224⟩,
  ⟨4352755,4587971⟩,
  ⟨4352491,4587719⟩,
  ⟨4352226,4587467⟩,
  ⟨4351961,4587214⟩,
  ⟨4351697,4586962⟩,
  ⟨4351433,4586711⟩,
  ⟨4351169,4586459⟩,
  ⟨4350905,4586207⟩,
  ⟨4350641,4585956⟩,
  ⟨4350378,4585704⟩
]

theorem screenA213700Block01632_01664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01632 screenA213700Boundary01664 screenA213700Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1632 screenA213700Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01664_01696 : List CellEndpoint := [
  ⟨4350114,4585453⟩,
  ⟨4349851,4585202⟩,
  ⟨4349588,4584951⟩,
  ⟨4349325,4584701⟩,
  ⟨4349062,4584450⟩,
  ⟨4348799,4584199⟩,
  ⟨4348536,4583949⟩,
  ⟨4348274,4583699⟩,
  ⟨4348012,4583449⟩,
  ⟨4347749,4583199⟩,
  ⟨4347487,4582949⟩,
  ⟨4347225,4582699⟩,
  ⟨4346964,4582450⟩,
  ⟨4346702,4582201⟩,
  ⟨4346441,4581951⟩,
  ⟨4346179,4581702⟩,
  ⟨4345918,4581453⟩,
  ⟨4345657,4581204⟩,
  ⟨4345396,4580956⟩,
  ⟨4345135,4580707⟩,
  ⟨4344875,4580459⟩,
  ⟨4344614,4580210⟩,
  ⟨4344354,4579962⟩,
  ⟨4344094,4579714⟩,
  ⟨4343834,4579466⟩,
  ⟨4343574,4579218⟩,
  ⟨4343314,4578971⟩,
  ⟨4343054,4578723⟩,
  ⟨4342795,4578476⟩,
  ⟨4342535,4578229⟩,
  ⟨4342276,4577982⟩,
  ⟨4342017,4577735⟩
]

theorem screenA213700Block01664_01696 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01664 screenA213700Boundary01696 screenA213700Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1664 screenA213700Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01696_01728 : List CellEndpoint := [
  ⟨4341758,4577488⟩,
  ⟨4341499,4577241⟩,
  ⟨4341241,4576995⟩,
  ⟨4340982,4576748⟩,
  ⟨4340724,4576502⟩,
  ⟨4340465,4576256⟩,
  ⟨4340207,4576010⟩,
  ⟨4339949,4575764⟩,
  ⟨4339691,4575518⟩,
  ⟨4339434,4575272⟩,
  ⟨4339176,4575027⟩,
  ⟨4338919,4574781⟩,
  ⟨4338661,4574536⟩,
  ⟨4338404,4574291⟩,
  ⟨4338147,4574046⟩,
  ⟨4337890,4573801⟩,
  ⟨4337634,4573557⟩,
  ⟨4337377,4573312⟩,
  ⟨4337120,4573067⟩,
  ⟨4336864,4572823⟩,
  ⟨4336608,4572579⟩,
  ⟨4336352,4572335⟩,
  ⟨4336096,4572091⟩,
  ⟨4335840,4571847⟩,
  ⟨4335584,4571603⟩,
  ⟨4335329,4571360⟩,
  ⟨4335073,4571117⟩,
  ⟨4334818,4570873⟩,
  ⟨4334563,4570630⟩,
  ⟨4334308,4570387⟩,
  ⟨4334053,4570144⟩,
  ⟨4333798,4569901⟩
]

theorem screenA213700Block01696_01728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01696 screenA213700Boundary01728 screenA213700Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1696 screenA213700Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01728_01760 : List CellEndpoint := [
  ⟨4333544,4569659⟩,
  ⟨4333289,4569416⟩,
  ⟨4333035,4569174⟩,
  ⟨4332781,4568932⟩,
  ⟨4332527,4568689⟩,
  ⟨4332273,4568447⟩,
  ⟨4332019,4568206⟩,
  ⟨4331765,4567964⟩,
  ⟨4331512,4567722⟩,
  ⟨4331258,4567481⟩,
  ⟨4331005,4567239⟩,
  ⟨4330752,4566998⟩,
  ⟨4330499,4566757⟩,
  ⟨4330246,4566516⟩,
  ⟨4329993,4566275⟩,
  ⟨4329741,4566034⟩,
  ⟨4329488,4565794⟩,
  ⟨4329236,4565553⟩,
  ⟨4328984,4565313⟩,
  ⟨4328732,4565073⟩,
  ⟨4328480,4564833⟩,
  ⟨4328228,4564593⟩,
  ⟨4327976,4564353⟩,
  ⟨4327725,4564113⟩,
  ⟨4327473,4563874⟩,
  ⟨4327222,4563634⟩,
  ⟨4326971,4563395⟩,
  ⟨4326720,4563156⟩,
  ⟨4326469,4562916⟩,
  ⟨4326218,4562677⟩,
  ⟨4325967,4562439⟩,
  ⟨4325717,4562200⟩
]

theorem screenA213700Block01728_01760 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01728 screenA213700Boundary01760 screenA213700Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1728 screenA213700Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01760_01792 : List CellEndpoint := [
  ⟨4325466,4561961⟩,
  ⟨4325216,4561723⟩,
  ⟨4324966,4561485⟩,
  ⟨4324716,4561246⟩,
  ⟨4324466,4561008⟩,
  ⟨4324216,4560770⟩,
  ⟨4323967,4560532⟩,
  ⟨4323717,4560295⟩,
  ⟨4323468,4560057⟩,
  ⟨4323218,4559820⟩,
  ⟨4322969,4559582⟩,
  ⟨4322720,4559345⟩,
  ⟨4322471,4559108⟩,
  ⟨4322223,4558871⟩,
  ⟨4321974,4558634⟩,
  ⟨4321726,4558397⟩,
  ⟨4321477,4558161⟩,
  ⟨4321229,4557924⟩,
  ⟨4320981,4557688⟩,
  ⟨4320733,4557451⟩,
  ⟨4320485,4557215⟩,
  ⟨4320237,4556979⟩,
  ⟨4319990,4556743⟩,
  ⟨4319742,4556508⟩,
  ⟨4319495,4556272⟩,
  ⟨4319248,4556036⟩,
  ⟨4319001,4555801⟩,
  ⟨4318754,4555566⟩,
  ⟨4318507,4555330⟩,
  ⟨4318260,4555095⟩,
  ⟨4318014,4554860⟩,
  ⟨4317767,4554626⟩
]

theorem screenA213700Block01760_01792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01760 screenA213700Boundary01792 screenA213700Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1760 screenA213700Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01792_01824 : List CellEndpoint := [
  ⟨4317521,4554391⟩,
  ⟨4317275,4554156⟩,
  ⟨4317028,4553922⟩,
  ⟨4316782,4553688⟩,
  ⟨4316537,4553453⟩,
  ⟨4316291,4553219⟩,
  ⟨4316045,4552985⟩,
  ⟨4315800,4552751⟩,
  ⟨4315554,4552518⟩,
  ⟨4315309,4552284⟩,
  ⟨4315064,4552051⟩,
  ⟨4314819,4551817⟩,
  ⟨4314574,4551584⟩,
  ⟨4314330,4551351⟩,
  ⟨4314085,4551118⟩,
  ⟨4313840,4550885⟩,
  ⟨4313596,4550652⟩,
  ⟨4313352,4550419⟩,
  ⟨4313108,4550187⟩,
  ⟨4312864,4549954⟩,
  ⟨4312620,4549722⟩,
  ⟨4312376,4549490⟩,
  ⟨4312132,4549258⟩,
  ⟨4311889,4549026⟩,
  ⟨4311646,4548794⟩,
  ⟨4311402,4548562⟩,
  ⟨4311159,4548331⟩,
  ⟨4310916,4548099⟩,
  ⟨4310673,4547868⟩,
  ⟨4310430,4547636⟩,
  ⟨4310188,4547405⟩,
  ⟨4309945,4547174⟩
]

theorem screenA213700Block01792_01824 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01792 screenA213700Boundary01824 screenA213700Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1792 screenA213700Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01824_01856 : List CellEndpoint := [
  ⟨4309703,4546943⟩,
  ⟨4309460,4546712⟩,
  ⟨4309218,4546482⟩,
  ⟨4308976,4546251⟩,
  ⟨4308734,4546021⟩,
  ⟨4308492,4545790⟩,
  ⟨4308251,4545560⟩,
  ⟨4308009,4545330⟩,
  ⟨4307768,4545100⟩,
  ⟨4307526,4544870⟩,
  ⟨4307285,4544640⟩,
  ⟨4307044,4544411⟩,
  ⟨4306803,4544181⟩,
  ⟨4306562,4543952⟩,
  ⟨4306321,4543722⟩,
  ⟨4306081,4543493⟩,
  ⟨4305840,4543264⟩,
  ⟨4305600,4543035⟩,
  ⟨4305360,4542806⟩,
  ⟨4305119,4542578⟩,
  ⟨4304879,4542349⟩,
  ⟨4304639,4542120⟩,
  ⟨4304400,4541892⟩,
  ⟨4304160,4541664⟩,
  ⟨4303920,4541436⟩,
  ⟨4303681,4541207⟩,
  ⟨4303442,4540979⟩,
  ⟨4303202,4540752⟩,
  ⟨4302963,4540524⟩,
  ⟨4302724,4540296⟩,
  ⟨4302485,4540069⟩,
  ⟨4302247,4539841⟩
]

theorem screenA213700Block01824_01856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01824 screenA213700Boundary01856 screenA213700Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1824 screenA213700Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01856_01888 : List CellEndpoint := [
  ⟨4302008,4539614⟩,
  ⟨4301770,4539387⟩,
  ⟨4301531,4539160⟩,
  ⟨4301293,4538933⟩,
  ⟨4301055,4538706⟩,
  ⟨4300817,4538479⟩,
  ⟨4300579,4538253⟩,
  ⟨4300341,4538026⟩,
  ⟨4300103,4537800⟩,
  ⟨4299866,4537574⟩,
  ⟨4299628,4537347⟩,
  ⟨4299391,4537121⟩,
  ⟨4299153,4536895⟩,
  ⟨4298916,4536670⟩,
  ⟨4298679,4536444⟩,
  ⟨4298442,4536218⟩,
  ⟨4298206,4535993⟩,
  ⟨4297969,4535767⟩,
  ⟨4297732,4535542⟩,
  ⟨4297496,4535317⟩,
  ⟨4297260,4535092⟩,
  ⟨4297023,4534867⟩,
  ⟨4296787,4534642⟩,
  ⟨4296551,4534417⟩,
  ⟨4296315,4534193⟩,
  ⟨4296080,4533968⟩,
  ⟨4295844,4533744⟩,
  ⟨4295609,4533520⟩,
  ⟨4295373,4533295⟩,
  ⟨4295138,4533071⟩,
  ⟨4294903,4532847⟩,
  ⟨4294668,4532623⟩
]

theorem screenA213700Block01856_01888 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01856 screenA213700Boundary01888 screenA213700Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1856 screenA213700Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01888_01920 : List CellEndpoint := [
  ⟨4294433,4532400⟩,
  ⟨4294198,4532176⟩,
  ⟨4293963,4531952⟩,
  ⟨4293728,4531729⟩,
  ⟨4293494,4531506⟩,
  ⟨4293259,4531283⟩,
  ⟨4293025,4531059⟩,
  ⟨4292791,4530836⟩,
  ⟨4292557,4530614⟩,
  ⟨4292323,4530391⟩,
  ⟨4292089,4530168⟩,
  ⟨4291855,4529946⟩,
  ⟨4291622,4529723⟩,
  ⟨4291388,4529501⟩,
  ⟨4291155,4529278⟩,
  ⟨4290921,4529056⟩,
  ⟨4290688,4528834⟩,
  ⟨4290455,4528612⟩,
  ⟨4290222,4528391⟩,
  ⟨4289989,4528169⟩,
  ⟨4289757,4527947⟩,
  ⟨4289524,4527726⟩,
  ⟨4289291,4527504⟩,
  ⟨4289059,4527283⟩,
  ⟨4288827,4527062⟩,
  ⟨4288595,4526841⟩,
  ⟨4288363,4526620⟩,
  ⟨4288131,4526399⟩,
  ⟨4287899,4526178⟩,
  ⟨4287667,4525957⟩,
  ⟨4287435,4525737⟩,
  ⟨4287204,4525516⟩
]

theorem screenA213700Block01888_01920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01888 screenA213700Boundary01920 screenA213700Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1888 screenA213700Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01920_01952 : List CellEndpoint := [
  ⟨4286972,4525296⟩,
  ⟨4286741,4525076⟩,
  ⟨4286510,4524856⟩,
  ⟨4286279,4524636⟩,
  ⟨4286048,4524416⟩,
  ⟨4285817,4524196⟩,
  ⟨4285586,4523976⟩,
  ⟨4285355,4523757⟩,
  ⟨4285125,4523537⟩,
  ⟨4284894,4523318⟩,
  ⟨4284664,4523098⟩,
  ⟨4284434,4522879⟩,
  ⟨4284204,4522660⟩,
  ⟨4283974,4522441⟩,
  ⟨4283744,4522222⟩,
  ⟨4283514,4522004⟩,
  ⟨4283284,4521785⟩,
  ⟨4283055,4521566⟩,
  ⟨4282825,4521348⟩,
  ⟨4282596,4521129⟩,
  ⟨4282367,4520911⟩,
  ⟨4282138,4520693⟩,
  ⟨4281908,4520475⟩,
  ⟨4281680,4520257⟩,
  ⟨4281451,4520039⟩,
  ⟨4281222,4519821⟩,
  ⟨4280993,4519604⟩,
  ⟨4280765,4519386⟩,
  ⟨4280536,4519169⟩,
  ⟨4280308,4518951⟩,
  ⟨4280080,4518734⟩,
  ⟨4279852,4518517⟩
]

theorem screenA213700Block01920_01952 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01920 screenA213700Boundary01952 screenA213700Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1920 screenA213700Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01952_01984 : List CellEndpoint := [
  ⟨4279624,4518300⟩,
  ⟨4279396,4518083⟩,
  ⟨4279168,4517866⟩,
  ⟨4278941,4517650⟩,
  ⟨4278713,4517433⟩,
  ⟨4278486,4517216⟩,
  ⟨4278258,4517000⟩,
  ⟨4278031,4516784⟩,
  ⟨4277804,4516567⟩,
  ⟨4277577,4516351⟩,
  ⟨4277350,4516135⟩,
  ⟨4277123,4515919⟩,
  ⟨4276896,4515703⟩,
  ⟨4276670,4515488⟩,
  ⟨4276443,4515272⟩,
  ⟨4276217,4515057⟩,
  ⟨4275990,4514841⟩,
  ⟨4275764,4514626⟩,
  ⟨4275538,4514411⟩,
  ⟨4275312,4514196⟩,
  ⟨4275086,4513980⟩,
  ⟨4274860,4513766⟩,
  ⟨4274635,4513551⟩,
  ⟨4274409,4513336⟩,
  ⟨4274184,4513121⟩,
  ⟨4273958,4512907⟩,
  ⟨4273733,4512692⟩,
  ⟨4273508,4512478⟩,
  ⟨4273283,4512264⟩,
  ⟨4273058,4512050⟩,
  ⟨4272833,4511836⟩,
  ⟨4272608,4511622⟩
]

theorem screenA213700Block01952_01984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01952 screenA213700Boundary01984 screenA213700Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1952 screenA213700Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01984_02016 : List CellEndpoint := [
  ⟨4272384,4511408⟩,
  ⟨4272159,4511194⟩,
  ⟨4271935,4510981⟩,
  ⟨4271710,4510767⟩,
  ⟨4271486,4510554⟩,
  ⟨4271262,4510340⟩,
  ⟨4271038,4510127⟩,
  ⟨4270814,4509914⟩,
  ⟨4270590,4509701⟩,
  ⟨4270366,4509488⟩,
  ⟨4270143,4509275⟩,
  ⟨4269919,4509062⟩,
  ⟨4269696,4508850⟩,
  ⟨4269472,4508637⟩,
  ⟨4269249,4508425⟩,
  ⟨4269026,4508212⟩,
  ⟨4268803,4508000⟩,
  ⟨4268580,4507788⟩,
  ⟨4268357,4507576⟩,
  ⟨4268134,4507364⟩,
  ⟨4267912,4507152⟩,
  ⟨4267689,4506940⟩,
  ⟨4267467,4506728⟩,
  ⟨4267245,4506517⟩,
  ⟨4267022,4506305⟩,
  ⟨4266800,4506094⟩,
  ⟨4266578,4505882⟩,
  ⟨4266356,4505671⟩,
  ⟨4266134,4505460⟩,
  ⟨4265913,4505249⟩,
  ⟨4265691,4505038⟩,
  ⟨4265470,4504827⟩
]

theorem screenA213700Block01984_02016 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01984 screenA213700Boundary02016 screenA213700Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 1984 screenA213700Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows02016_02048 : List CellEndpoint := [
  ⟨4265248,4504617⟩,
  ⟨4265027,4504406⟩,
  ⟨4264806,4504195⟩,
  ⟨4264584,4503985⟩,
  ⟨4264363,4503775⟩,
  ⟨4264142,4503564⟩,
  ⟨4263922,4503354⟩,
  ⟨4263701,4503144⟩,
  ⟨4263480,4502934⟩,
  ⟨4263260,4502724⟩,
  ⟨4263039,4502515⟩,
  ⟨4262819,4502305⟩,
  ⟨4262599,4502095⟩,
  ⟨4262379,4501886⟩,
  ⟨4262158,4501676⟩,
  ⟨4261939,4501467⟩,
  ⟨4261719,4501258⟩,
  ⟨4261499,4501049⟩,
  ⟨4261279,4500840⟩,
  ⟨4261060,4500631⟩,
  ⟨4260840,4500422⟩,
  ⟨4260621,4500213⟩,
  ⟨4260402,4500005⟩,
  ⟨4260182,4499796⟩,
  ⟨4259963,4499587⟩,
  ⟨4259744,4499379⟩,
  ⟨4259526,4499171⟩,
  ⟨4259307,4498963⟩,
  ⟨4259088,4498755⟩,
  ⟨4258869,4498547⟩,
  ⟨4258651,4498339⟩,
  ⟨4258433,4498131⟩
]

theorem screenA213700Block02016_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary02016 screenA213700Boundary02048 screenA213700Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 2016 screenA213700Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows01536_01600 : List CellEndpoint := screenA213700Rows01536_01568++screenA213700Rows01568_01600
theorem screenA213700Block01536_01600 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01536 screenA213700Boundary01600 screenA213700Rows01536_01600 :=
  screenA213700Block01536_01568.append screenA213700Block01568_01600

def screenA213700Rows01600_01664 : List CellEndpoint := screenA213700Rows01600_01632++screenA213700Rows01632_01664
theorem screenA213700Block01600_01664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01600 screenA213700Boundary01664 screenA213700Rows01600_01664 :=
  screenA213700Block01600_01632.append screenA213700Block01632_01664

def screenA213700Rows01536_01664 : List CellEndpoint := screenA213700Rows01536_01600++screenA213700Rows01600_01664
theorem screenA213700Block01536_01664 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01536 screenA213700Boundary01664 screenA213700Rows01536_01664 :=
  screenA213700Block01536_01600.append screenA213700Block01600_01664

def screenA213700Rows01664_01728 : List CellEndpoint := screenA213700Rows01664_01696++screenA213700Rows01696_01728
theorem screenA213700Block01664_01728 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01664 screenA213700Boundary01728 screenA213700Rows01664_01728 :=
  screenA213700Block01664_01696.append screenA213700Block01696_01728

def screenA213700Rows01728_01792 : List CellEndpoint := screenA213700Rows01728_01760++screenA213700Rows01760_01792
theorem screenA213700Block01728_01792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01728 screenA213700Boundary01792 screenA213700Rows01728_01792 :=
  screenA213700Block01728_01760.append screenA213700Block01760_01792

def screenA213700Rows01664_01792 : List CellEndpoint := screenA213700Rows01664_01728++screenA213700Rows01728_01792
theorem screenA213700Block01664_01792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01664 screenA213700Boundary01792 screenA213700Rows01664_01792 :=
  screenA213700Block01664_01728.append screenA213700Block01728_01792

def screenA213700Rows01536_01792 : List CellEndpoint := screenA213700Rows01536_01664++screenA213700Rows01664_01792
theorem screenA213700Block01536_01792 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01536 screenA213700Boundary01792 screenA213700Rows01536_01792 :=
  screenA213700Block01536_01664.append screenA213700Block01664_01792

def screenA213700Rows01792_01856 : List CellEndpoint := screenA213700Rows01792_01824++screenA213700Rows01824_01856
theorem screenA213700Block01792_01856 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01792 screenA213700Boundary01856 screenA213700Rows01792_01856 :=
  screenA213700Block01792_01824.append screenA213700Block01824_01856

def screenA213700Rows01856_01920 : List CellEndpoint := screenA213700Rows01856_01888++screenA213700Rows01888_01920
theorem screenA213700Block01856_01920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01856 screenA213700Boundary01920 screenA213700Rows01856_01920 :=
  screenA213700Block01856_01888.append screenA213700Block01888_01920

def screenA213700Rows01792_01920 : List CellEndpoint := screenA213700Rows01792_01856++screenA213700Rows01856_01920
theorem screenA213700Block01792_01920 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01792 screenA213700Boundary01920 screenA213700Rows01792_01920 :=
  screenA213700Block01792_01856.append screenA213700Block01856_01920

def screenA213700Rows01920_01984 : List CellEndpoint := screenA213700Rows01920_01952++screenA213700Rows01952_01984
theorem screenA213700Block01920_01984 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01920 screenA213700Boundary01984 screenA213700Rows01920_01984 :=
  screenA213700Block01920_01952.append screenA213700Block01952_01984

def screenA213700Rows01984_02048 : List CellEndpoint := screenA213700Rows01984_02016++screenA213700Rows02016_02048
theorem screenA213700Block01984_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01984 screenA213700Boundary02048 screenA213700Rows01984_02048 :=
  screenA213700Block01984_02016.append screenA213700Block02016_02048

def screenA213700Rows01920_02048 : List CellEndpoint := screenA213700Rows01920_01984++screenA213700Rows01984_02048
theorem screenA213700Block01920_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01920 screenA213700Boundary02048 screenA213700Rows01920_02048 :=
  screenA213700Block01920_01984.append screenA213700Block01984_02048

def screenA213700Rows01792_02048 : List CellEndpoint := screenA213700Rows01792_01920++screenA213700Rows01920_02048
theorem screenA213700Block01792_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01792 screenA213700Boundary02048 screenA213700Rows01792_02048 :=
  screenA213700Block01792_01920.append screenA213700Block01920_02048

def screenA213700Rows01536_02048 : List CellEndpoint := screenA213700Rows01536_01792++screenA213700Rows01792_02048
theorem screenA213700Block01536_02048 : GridCertificateBlock screenA213700Parameters screenA213700Boundary01536 screenA213700Boundary02048 screenA213700Rows01536_02048 :=
  screenA213700Block01536_01792.append screenA213700Block01792_02048

end V8.RealModel.ScreenGrid
