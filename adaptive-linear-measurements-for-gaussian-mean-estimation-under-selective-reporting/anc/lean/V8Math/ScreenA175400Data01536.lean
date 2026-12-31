import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows01536_01568 : List CellEndpoint := [
  ⟨4339551,4575411⟩,
  ⟨4339265,4575138⟩,
  ⟨4338979,4574866⟩,
  ⟨4338694,4574594⟩,
  ⟨4338408,4574322⟩,
  ⟨4338123,4574050⟩,
  ⟨4337838,4573778⟩,
  ⟨4337553,4573507⟩,
  ⟨4337268,4573235⟩,
  ⟨4336984,4572964⟩,
  ⟨4336699,4572693⟩,
  ⟨4336415,4572422⟩,
  ⟨4336131,4572151⟩,
  ⟨4335847,4571881⟩,
  ⟨4335564,4571610⟩,
  ⟨4335280,4571340⟩,
  ⟨4334997,4571070⟩,
  ⟨4334713,4570800⟩,
  ⟨4334430,4570530⟩,
  ⟨4334148,4570261⟩,
  ⟨4333865,4569991⟩,
  ⟨4333582,4569722⟩,
  ⟨4333300,4569453⟩,
  ⟨4333018,4569184⟩,
  ⟨4332736,4568915⟩,
  ⟨4332454,4568646⟩,
  ⟨4332172,4568378⟩,
  ⟨4331890,4568110⟩,
  ⟨4331609,4567841⟩,
  ⟨4331328,4567573⟩,
  ⟨4331047,4567305⟩,
  ⟨4330766,4567038⟩
]

theorem screenA175400Block01536_01568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01536 screenA175400Boundary01568 screenA175400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1536 screenA175400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01568_01600 : List CellEndpoint := [
  ⟨4330485,4566770⟩,
  ⟨4330204,4566503⟩,
  ⟨4329924,4566236⟩,
  ⟨4329644,4565968⟩,
  ⟨4329364,4565702⟩,
  ⟨4329084,4565435⟩,
  ⟨4328804,4565168⟩,
  ⟨4328524,4564902⟩,
  ⟨4328245,4564635⟩,
  ⟨4327965,4564369⟩,
  ⟨4327686,4564103⟩,
  ⟨4327407,4563837⟩,
  ⟨4327129,4563572⟩,
  ⟨4326850,4563306⟩,
  ⟨4326571,4563041⟩,
  ⟨4326293,4562775⟩,
  ⟨4326015,4562510⟩,
  ⟨4325737,4562245⟩,
  ⟨4325459,4561981⟩,
  ⟨4325181,4561716⟩,
  ⟨4324904,4561451⟩,
  ⟨4324626,4561187⟩,
  ⟨4324349,4560923⟩,
  ⟨4324072,4560659⟩,
  ⟨4323795,4560395⟩,
  ⟨4323518,4560131⟩,
  ⟨4323242,4559868⟩,
  ⟨4322965,4559604⟩,
  ⟨4322689,4559341⟩,
  ⟨4322413,4559078⟩,
  ⟨4322137,4558815⟩,
  ⟨4321861,4558552⟩
]

theorem screenA175400Block01568_01600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01568 screenA175400Boundary01600 screenA175400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1568 screenA175400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01600_01632 : List CellEndpoint := [
  ⟨4321585,4558290⟩,
  ⟨4321310,4558027⟩,
  ⟨4321035,4557765⟩,
  ⟨4320759,4557503⟩,
  ⟨4320484,4557240⟩,
  ⟨4320210,4556979⟩,
  ⟨4319935,4556717⟩,
  ⟨4319660,4556455⟩,
  ⟨4319386,4556194⟩,
  ⟨4319112,4555932⟩,
  ⟨4318837,4555671⟩,
  ⟨4318564,4555410⟩,
  ⟨4318290,4555149⟩,
  ⟨4318016,4554889⟩,
  ⟨4317743,4554628⟩,
  ⟨4317469,4554368⟩,
  ⟨4317196,4554107⟩,
  ⟨4316923,4553847⟩,
  ⟨4316650,4553587⟩,
  ⟨4316377,4553327⟩,
  ⟨4316105,4553068⟩,
  ⟨4315832,4552808⟩,
  ⟨4315560,4552549⟩,
  ⟨4315288,4552289⟩,
  ⟨4315016,4552030⟩,
  ⟨4314744,4551771⟩,
  ⟨4314473,4551513⟩,
  ⟨4314201,4551254⟩,
  ⟨4313930,4550995⟩,
  ⟨4313659,4550737⟩,
  ⟨4313387,4550479⟩,
  ⟨4313117,4550221⟩
]

theorem screenA175400Block01600_01632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01600 screenA175400Boundary01632 screenA175400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1600 screenA175400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01632_01664 : List CellEndpoint := [
  ⟨4312846,4549963⟩,
  ⟨4312575,4549705⟩,
  ⟨4312305,4549447⟩,
  ⟨4312034,4549190⟩,
  ⟨4311764,4548932⟩,
  ⟨4311494,4548675⟩,
  ⟨4311224,4548418⟩,
  ⟨4310955,4548161⟩,
  ⟨4310685,4547904⟩,
  ⟨4310416,4547648⟩,
  ⟨4310147,4547391⟩,
  ⟨4309877,4547135⟩,
  ⟨4309608,4546879⟩,
  ⟨4309340,4546623⟩,
  ⟨4309071,4546367⟩,
  ⟨4308802,4546111⟩,
  ⟨4308534,4545855⟩,
  ⟨4308266,4545600⟩,
  ⟨4307998,4545344⟩,
  ⟨4307730,4545089⟩,
  ⟨4307462,4544834⟩,
  ⟨4307194,4544579⟩,
  ⟨4306927,4544324⟩,
  ⟨4306660,4544070⟩,
  ⟨4306392,4543815⟩,
  ⟨4306125,4543561⟩,
  ⟨4305858,4543307⟩,
  ⟨4305592,4543052⟩,
  ⟨4305325,4542798⟩,
  ⟨4305059,4542545⟩,
  ⟨4304792,4542291⟩,
  ⟨4304526,4542037⟩
]

theorem screenA175400Block01632_01664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01632 screenA175400Boundary01664 screenA175400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1632 screenA175400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01664_01696 : List CellEndpoint := [
  ⟨4304260,4541784⟩,
  ⟨4303994,4541531⟩,
  ⟨4303728,4541278⟩,
  ⟨4303463,4541025⟩,
  ⟨4303197,4540772⟩,
  ⟨4302932,4540519⟩,
  ⟨4302667,4540267⟩,
  ⟨4302402,4540014⟩,
  ⟨4302137,4539762⟩,
  ⟨4301872,4539510⟩,
  ⟨4301608,4539258⟩,
  ⟨4301343,4539006⟩,
  ⟨4301079,4538754⟩,
  ⟨4300815,4538502⟩,
  ⟨4300551,4538251⟩,
  ⟨4300287,4538000⟩,
  ⟨4300023,4537748⟩,
  ⟨4299759,4537497⟩,
  ⟨4299496,4537247⟩,
  ⟨4299233,4536996⟩,
  ⟨4298970,4536745⟩,
  ⟨4298707,4536495⟩,
  ⟨4298444,4536244⟩,
  ⟨4298181,4535994⟩,
  ⟨4297918,4535744⟩,
  ⟨4297656,4535494⟩,
  ⟨4297393,4535244⟩,
  ⟨4297131,4534994⟩,
  ⟨4296869,4534745⟩,
  ⟨4296607,4534495⟩,
  ⟨4296346,4534246⟩,
  ⟨4296084,4533997⟩
]

theorem screenA175400Block01664_01696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01664 screenA175400Boundary01696 screenA175400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1664 screenA175400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01696_01728 : List CellEndpoint := [
  ⟨4295822,4533748⟩,
  ⟨4295561,4533499⟩,
  ⟨4295300,4533250⟩,
  ⟨4295039,4533002⟩,
  ⟨4294778,4532753⟩,
  ⟨4294517,4532505⟩,
  ⟨4294257,4532257⟩,
  ⟨4293996,4532008⟩,
  ⟨4293736,4531761⟩,
  ⟨4293475,4531513⟩,
  ⟨4293215,4531265⟩,
  ⟨4292955,4531017⟩,
  ⟨4292696,4530770⟩,
  ⟨4292436,4530523⟩,
  ⟨4292176,4530276⟩,
  ⟨4291917,4530029⟩,
  ⟨4291658,4529782⟩,
  ⟨4291398,4529535⟩,
  ⟨4291139,4529288⟩,
  ⟨4290881,4529042⟩,
  ⟨4290622,4528795⟩,
  ⟨4290363,4528549⟩,
  ⟨4290105,4528303⟩,
  ⟨4289847,4528057⟩,
  ⟨4289588,4527811⟩,
  ⟨4289330,4527566⟩,
  ⟨4289072,4527320⟩,
  ⟨4288815,4527075⟩,
  ⟨4288557,4526829⟩,
  ⟨4288300,4526584⟩,
  ⟨4288042,4526339⟩,
  ⟨4287785,4526094⟩
]

theorem screenA175400Block01696_01728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01696 screenA175400Boundary01728 screenA175400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1696 screenA175400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01728_01760 : List CellEndpoint := [
  ⟨4287528,4525849⟩,
  ⟨4287271,4525605⟩,
  ⟨4287014,4525360⟩,
  ⟨4286757,4525116⟩,
  ⟨4286501,4524871⟩,
  ⟨4286244,4524627⟩,
  ⟨4285988,4524383⟩,
  ⟨4285732,4524139⟩,
  ⟨4285476,4523895⟩,
  ⟨4285220,4523652⟩,
  ⟨4284964,4523408⟩,
  ⟨4284709,4523165⟩,
  ⟨4284453,4522922⟩,
  ⟨4284198,4522678⟩,
  ⟨4283943,4522435⟩,
  ⟨4283687,4522193⟩,
  ⟨4283432,4521950⟩,
  ⟨4283178,4521707⟩,
  ⟨4282923,4521465⟩,
  ⟨4282668,4521222⟩,
  ⟨4282414,4520980⟩,
  ⟨4282160,4520738⟩,
  ⟨4281905,4520496⟩,
  ⟨4281651,4520254⟩,
  ⟨4281398,4520012⟩,
  ⟨4281144,4519771⟩,
  ⟨4280890,4519529⟩,
  ⟨4280637,4519288⟩,
  ⟨4280383,4519047⟩,
  ⟨4280130,4518806⟩,
  ⟨4279877,4518565⟩,
  ⟨4279624,4518324⟩
]

theorem screenA175400Block01728_01760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01728 screenA175400Boundary01760 screenA175400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1728 screenA175400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01760_01792 : List CellEndpoint := [
  ⟨4279371,4518083⟩,
  ⟨4279118,4517842⟩,
  ⟨4278866,4517602⟩,
  ⟨4278613,4517362⟩,
  ⟨4278361,4517121⟩,
  ⟨4278109,4516881⟩,
  ⟨4277857,4516641⟩,
  ⟨4277605,4516401⟩,
  ⟨4277353,4516162⟩,
  ⟨4277101,4515922⟩,
  ⟨4276850,4515683⟩,
  ⟨4276598,4515443⟩,
  ⟨4276347,4515204⟩,
  ⟨4276096,4514965⟩,
  ⟨4275845,4514726⟩,
  ⟨4275594,4514487⟩,
  ⟨4275343,4514248⟩,
  ⟨4275092,4514010⟩,
  ⟨4274842,4513771⟩,
  ⟨4274591,4513533⟩,
  ⟨4274341,4513295⟩,
  ⟨4274091,4513056⟩,
  ⟨4273841,4512818⟩,
  ⟨4273591,4512580⟩,
  ⟨4273341,4512343⟩,
  ⟨4273091,4512105⟩,
  ⟨4272842,4511868⟩,
  ⟨4272592,4511630⟩,
  ⟨4272343,4511393⟩,
  ⟨4272094,4511156⟩,
  ⟨4271845,4510919⟩,
  ⟨4271596,4510682⟩
]

theorem screenA175400Block01760_01792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01760 screenA175400Boundary01792 screenA175400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1760 screenA175400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01792_01824 : List CellEndpoint := [
  ⟨4271347,4510445⟩,
  ⟨4271099,4510208⟩,
  ⟨4270850,4509972⟩,
  ⟨4270602,4509735⟩,
  ⟨4270353,4509499⟩,
  ⟨4270105,4509263⟩,
  ⟨4269857,4509027⟩,
  ⟨4269609,4508791⟩,
  ⟨4269362,4508555⟩,
  ⟨4269114,4508319⟩,
  ⟨4268866,4508084⟩,
  ⟨4268619,4507848⟩,
  ⟨4268372,4507613⟩,
  ⟨4268125,4507377⟩,
  ⟨4267878,4507142⟩,
  ⟨4267631,4506907⟩,
  ⟨4267384,4506672⟩,
  ⟨4267137,4506438⟩,
  ⟨4266891,4506203⟩,
  ⟨4266644,4505969⟩,
  ⟨4266398,4505734⟩,
  ⟨4266152,4505500⟩,
  ⟨4265906,4505266⟩,
  ⟨4265660,4505032⟩,
  ⟨4265414,4504798⟩,
  ⟨4265168,4504564⟩,
  ⟨4264923,4504330⟩,
  ⟨4264677,4504097⟩,
  ⟨4264432,4503863⟩,
  ⟨4264187,4503630⟩,
  ⟨4263942,4503397⟩,
  ⟨4263697,4503163⟩
]

theorem screenA175400Block01792_01824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01792 screenA175400Boundary01824 screenA175400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1792 screenA175400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01824_01856 : List CellEndpoint := [
  ⟨4263452,4502930⟩,
  ⟨4263207,4502698⟩,
  ⟨4262963,4502465⟩,
  ⟨4262718,4502232⟩,
  ⟨4262474,4502000⟩,
  ⟨4262230,4501767⟩,
  ⟨4261986,4501535⟩,
  ⟨4261742,4501303⟩,
  ⟨4261498,4501071⟩,
  ⟨4261254,4500839⟩,
  ⟨4261010,4500607⟩,
  ⟨4260767,4500375⟩,
  ⟨4260524,4500143⟩,
  ⟨4260280,4499912⟩,
  ⟨4260037,4499681⟩,
  ⟨4259794,4499449⟩,
  ⟨4259551,4499218⟩,
  ⟨4259308,4498987⟩,
  ⟨4259066,4498756⟩,
  ⟨4258823,4498525⟩,
  ⟨4258581,4498295⟩,
  ⟨4258339,4498064⟩,
  ⟨4258096,4497834⟩,
  ⟨4257854,4497603⟩,
  ⟨4257612,4497373⟩,
  ⟨4257371,4497143⟩,
  ⟨4257129,4496913⟩,
  ⟨4256887,4496683⟩,
  ⟨4256646,4496453⟩,
  ⟨4256404,4496224⟩,
  ⟨4256163,4495994⟩,
  ⟨4255922,4495765⟩
]

theorem screenA175400Block01824_01856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01824 screenA175400Boundary01856 screenA175400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1824 screenA175400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01856_01888 : List CellEndpoint := [
  ⟨4255681,4495535⟩,
  ⟨4255440,4495306⟩,
  ⟨4255199,4495077⟩,
  ⟨4254959,4494848⟩,
  ⟨4254718,4494619⟩,
  ⟨4254478,4494390⟩,
  ⟨4254237,4494162⟩,
  ⟨4253997,4493933⟩,
  ⟨4253757,4493705⟩,
  ⟨4253517,4493476⟩,
  ⟨4253277,4493248⟩,
  ⟨4253038,4493020⟩,
  ⟨4252798,4492792⟩,
  ⟨4252559,4492564⟩,
  ⟨4252319,4492336⟩,
  ⟨4252080,4492109⟩,
  ⟨4251841,4491881⟩,
  ⟨4251602,4491654⟩,
  ⟨4251363,4491427⟩,
  ⟨4251124,4491199⟩,
  ⟨4250885,4490972⟩,
  ⟨4250647,4490745⟩,
  ⟨4250408,4490518⟩,
  ⟨4250170,4490292⟩,
  ⟨4249932,4490065⟩,
  ⟨4249694,4489838⟩,
  ⟨4249456,4489612⟩,
  ⟨4249218,4489386⟩,
  ⟨4248980,4489159⟩,
  ⟨4248742,4488933⟩,
  ⟨4248505,4488707⟩,
  ⟨4248267,4488481⟩
]

theorem screenA175400Block01856_01888 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01856 screenA175400Boundary01888 screenA175400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1856 screenA175400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01888_01920 : List CellEndpoint := [
  ⟨4248030,4488256⟩,
  ⟨4247793,4488030⟩,
  ⟨4247556,4487804⟩,
  ⟨4247319,4487579⟩,
  ⟨4247082,4487354⟩,
  ⟨4246845,4487128⟩,
  ⟨4246609,4486903⟩,
  ⟨4246372,4486678⟩,
  ⟨4246136,4486453⟩,
  ⟨4245899,4486229⟩,
  ⟨4245663,4486004⟩,
  ⟨4245427,4485779⟩,
  ⟨4245191,4485555⟩,
  ⟨4244955,4485330⟩,
  ⟨4244720,4485106⟩,
  ⟨4244484,4484882⟩,
  ⟨4244249,4484658⟩,
  ⟨4244013,4484434⟩,
  ⟨4243778,4484210⟩,
  ⟨4243543,4483987⟩,
  ⟨4243308,4483763⟩,
  ⟨4243073,4483539⟩,
  ⟨4242838,4483316⟩,
  ⟨4242603,4483093⟩,
  ⟨4242369,4482870⟩,
  ⟨4242134,4482646⟩,
  ⟨4241900,4482423⟩,
  ⟨4241665,4482201⟩,
  ⟨4241431,4481978⟩,
  ⟨4241197,4481755⟩,
  ⟨4240963,4481533⟩,
  ⟨4240729,4481310⟩
]

theorem screenA175400Block01888_01920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01888 screenA175400Boundary01920 screenA175400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1888 screenA175400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01920_01952 : List CellEndpoint := [
  ⟨4240496,4481088⟩,
  ⟨4240262,4480866⟩,
  ⟨4240028,4480643⟩,
  ⟨4239795,4480421⟩,
  ⟨4239562,4480200⟩,
  ⟨4239329,4479978⟩,
  ⟨4239095,4479756⟩,
  ⟨4238863,4479534⟩,
  ⟨4238630,4479313⟩,
  ⟨4238397,4479092⟩,
  ⟨4238164,4478870⟩,
  ⟨4237932,4478649⟩,
  ⟨4237699,4478428⟩,
  ⟨4237467,4478207⟩,
  ⟨4237235,4477986⟩,
  ⟨4237003,4477765⟩,
  ⟨4236771,4477545⟩,
  ⟨4236539,4477324⟩,
  ⟨4236307,4477104⟩,
  ⟨4236075,4476883⟩,
  ⟨4235844,4476663⟩,
  ⟨4235612,4476443⟩,
  ⟨4235381,4476223⟩,
  ⟨4235150,4476003⟩,
  ⟨4234919,4475783⟩,
  ⟨4234688,4475563⟩,
  ⟨4234457,4475344⟩,
  ⟨4234226,4475124⟩,
  ⟨4233995,4474905⟩,
  ⟨4233765,4474686⟩,
  ⟨4233534,4474466⟩,
  ⟨4233304,4474247⟩
]

theorem screenA175400Block01920_01952 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01920 screenA175400Boundary01952 screenA175400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1920 screenA175400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01952_01984 : List CellEndpoint := [
  ⟨4233074,4474028⟩,
  ⟨4232843,4473809⟩,
  ⟨4232613,4473590⟩,
  ⟨4232383,4473372⟩,
  ⟨4232154,4473153⟩,
  ⟨4231924,4472935⟩,
  ⟨4231694,4472716⟩,
  ⟨4231465,4472498⟩,
  ⟨4231235,4472280⟩,
  ⟨4231006,4472062⟩,
  ⟨4230777,4471844⟩,
  ⟨4230548,4471626⟩,
  ⟨4230319,4471408⟩,
  ⟨4230090,4471190⟩,
  ⟨4229861,4470973⟩,
  ⟨4229632,4470755⟩,
  ⟨4229404,4470538⟩,
  ⟨4229175,4470321⟩,
  ⟨4228947,4470103⟩,
  ⟨4228719,4469886⟩,
  ⟨4228490,4469669⟩,
  ⟨4228262,4469452⟩,
  ⟨4228034,4469236⟩,
  ⟨4227807,4469019⟩,
  ⟨4227579,4468802⟩,
  ⟨4227351,4468586⟩,
  ⟨4227124,4468370⟩,
  ⟨4226896,4468153⟩,
  ⟨4226669,4467937⟩,
  ⟨4226442,4467721⟩,
  ⟨4226215,4467505⟩,
  ⟨4225987,4467289⟩
]

theorem screenA175400Block01952_01984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01952 screenA175400Boundary01984 screenA175400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1952 screenA175400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01984_02016 : List CellEndpoint := [
  ⟨4225761,4467073⟩,
  ⟨4225534,4466858⟩,
  ⟨4225307,4466642⟩,
  ⟨4225080,4466427⟩,
  ⟨4224854,4466211⟩,
  ⟨4224628,4465996⟩,
  ⟨4224401,4465781⟩,
  ⟨4224175,4465566⟩,
  ⟨4223949,4465351⟩,
  ⟨4223723,4465136⟩,
  ⟨4223497,4464921⟩,
  ⟨4223271,4464706⟩,
  ⟨4223046,4464492⟩,
  ⟨4222820,4464277⟩,
  ⟨4222595,4464063⟩,
  ⟨4222369,4463848⟩,
  ⟨4222144,4463634⟩,
  ⟨4221919,4463420⟩,
  ⟨4221694,4463206⟩,
  ⟨4221469,4462992⟩,
  ⟨4221244,4462778⟩,
  ⟨4221019,4462565⟩,
  ⟨4220794,4462351⟩,
  ⟨4220570,4462137⟩,
  ⟨4220345,4461924⟩,
  ⟨4220121,4461711⟩,
  ⟨4219897,4461497⟩,
  ⟨4219673,4461284⟩,
  ⟨4219449,4461071⟩,
  ⟨4219225,4460858⟩,
  ⟨4219001,4460645⟩,
  ⟨4218777,4460433⟩
]

theorem screenA175400Block01984_02016 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01984 screenA175400Boundary02016 screenA175400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1984 screenA175400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows02016_02048 : List CellEndpoint := [
  ⟨4218553,4460220⟩,
  ⟨4218330,4460007⟩,
  ⟨4218106,4459795⟩,
  ⟨4217883,4459583⟩,
  ⟨4217660,4459370⟩,
  ⟨4217436,4459158⟩,
  ⟨4217213,4458946⟩,
  ⟨4216990,4458734⟩,
  ⟨4216768,4458522⟩,
  ⟨4216545,4458310⟩,
  ⟨4216322,4458099⟩,
  ⟨4216100,4457887⟩,
  ⟨4215877,4457676⟩,
  ⟨4215655,4457464⟩,
  ⟨4215433,4457253⟩,
  ⟨4215210,4457042⟩,
  ⟨4214988,4456830⟩,
  ⟨4214766,4456619⟩,
  ⟨4214544,4456409⟩,
  ⟨4214323,4456198⟩,
  ⟨4214101,4455987⟩,
  ⟨4213879,4455776⟩,
  ⟨4213658,4455566⟩,
  ⟨4213437,4455355⟩,
  ⟨4213215,4455145⟩,
  ⟨4212994,4454935⟩,
  ⟨4212773,4454724⟩,
  ⟨4212552,4454514⟩,
  ⟨4212331,4454304⟩,
  ⟨4212110,4454094⟩,
  ⟨4211890,4453885⟩,
  ⟨4211669,4453675⟩
]

theorem screenA175400Block02016_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary02016 screenA175400Boundary02048 screenA175400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 2016 screenA175400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01536_01600 : List CellEndpoint := screenA175400Rows01536_01568++screenA175400Rows01568_01600
theorem screenA175400Block01536_01600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01536 screenA175400Boundary01600 screenA175400Rows01536_01600 :=
  screenA175400Block01536_01568.append screenA175400Block01568_01600

def screenA175400Rows01600_01664 : List CellEndpoint := screenA175400Rows01600_01632++screenA175400Rows01632_01664
theorem screenA175400Block01600_01664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01600 screenA175400Boundary01664 screenA175400Rows01600_01664 :=
  screenA175400Block01600_01632.append screenA175400Block01632_01664

def screenA175400Rows01536_01664 : List CellEndpoint := screenA175400Rows01536_01600++screenA175400Rows01600_01664
theorem screenA175400Block01536_01664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01536 screenA175400Boundary01664 screenA175400Rows01536_01664 :=
  screenA175400Block01536_01600.append screenA175400Block01600_01664

def screenA175400Rows01664_01728 : List CellEndpoint := screenA175400Rows01664_01696++screenA175400Rows01696_01728
theorem screenA175400Block01664_01728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01664 screenA175400Boundary01728 screenA175400Rows01664_01728 :=
  screenA175400Block01664_01696.append screenA175400Block01696_01728

def screenA175400Rows01728_01792 : List CellEndpoint := screenA175400Rows01728_01760++screenA175400Rows01760_01792
theorem screenA175400Block01728_01792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01728 screenA175400Boundary01792 screenA175400Rows01728_01792 :=
  screenA175400Block01728_01760.append screenA175400Block01760_01792

def screenA175400Rows01664_01792 : List CellEndpoint := screenA175400Rows01664_01728++screenA175400Rows01728_01792
theorem screenA175400Block01664_01792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01664 screenA175400Boundary01792 screenA175400Rows01664_01792 :=
  screenA175400Block01664_01728.append screenA175400Block01728_01792

def screenA175400Rows01536_01792 : List CellEndpoint := screenA175400Rows01536_01664++screenA175400Rows01664_01792
theorem screenA175400Block01536_01792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01536 screenA175400Boundary01792 screenA175400Rows01536_01792 :=
  screenA175400Block01536_01664.append screenA175400Block01664_01792

def screenA175400Rows01792_01856 : List CellEndpoint := screenA175400Rows01792_01824++screenA175400Rows01824_01856
theorem screenA175400Block01792_01856 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01792 screenA175400Boundary01856 screenA175400Rows01792_01856 :=
  screenA175400Block01792_01824.append screenA175400Block01824_01856

def screenA175400Rows01856_01920 : List CellEndpoint := screenA175400Rows01856_01888++screenA175400Rows01888_01920
theorem screenA175400Block01856_01920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01856 screenA175400Boundary01920 screenA175400Rows01856_01920 :=
  screenA175400Block01856_01888.append screenA175400Block01888_01920

def screenA175400Rows01792_01920 : List CellEndpoint := screenA175400Rows01792_01856++screenA175400Rows01856_01920
theorem screenA175400Block01792_01920 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01792 screenA175400Boundary01920 screenA175400Rows01792_01920 :=
  screenA175400Block01792_01856.append screenA175400Block01856_01920

def screenA175400Rows01920_01984 : List CellEndpoint := screenA175400Rows01920_01952++screenA175400Rows01952_01984
theorem screenA175400Block01920_01984 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01920 screenA175400Boundary01984 screenA175400Rows01920_01984 :=
  screenA175400Block01920_01952.append screenA175400Block01952_01984

def screenA175400Rows01984_02048 : List CellEndpoint := screenA175400Rows01984_02016++screenA175400Rows02016_02048
theorem screenA175400Block01984_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01984 screenA175400Boundary02048 screenA175400Rows01984_02048 :=
  screenA175400Block01984_02016.append screenA175400Block02016_02048

def screenA175400Rows01920_02048 : List CellEndpoint := screenA175400Rows01920_01984++screenA175400Rows01984_02048
theorem screenA175400Block01920_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01920 screenA175400Boundary02048 screenA175400Rows01920_02048 :=
  screenA175400Block01920_01984.append screenA175400Block01984_02048

def screenA175400Rows01792_02048 : List CellEndpoint := screenA175400Rows01792_01920++screenA175400Rows01920_02048
theorem screenA175400Block01792_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01792 screenA175400Boundary02048 screenA175400Rows01792_02048 :=
  screenA175400Block01792_01920.append screenA175400Block01920_02048

def screenA175400Rows01536_02048 : List CellEndpoint := screenA175400Rows01536_01792++screenA175400Rows01792_02048
theorem screenA175400Block01536_02048 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01536 screenA175400Boundary02048 screenA175400Rows01536_02048 :=
  screenA175400Block01536_01792.append screenA175400Block01792_02048

end V8.RealModel.ScreenGrid
