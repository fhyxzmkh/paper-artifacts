import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows02048_02080 : List CellEndpoint := [
  ⟨4293131,4531144⟩,
  ⟨4292915,4530938⟩,
  ⟨4292698,4530731⟩,
  ⟨4292482,4530525⟩,
  ⟨4292266,4530319⟩,
  ⟨4292049,4530114⟩,
  ⟨4291833,4529908⟩,
  ⟨4291617,4529702⟩,
  ⟨4291401,4529496⟩,
  ⟨4291186,4529291⟩,
  ⟨4290970,4529086⟩,
  ⟨4290754,4528880⟩,
  ⟨4290539,4528675⟩,
  ⟨4290323,4528470⟩,
  ⟨4290108,4528265⟩,
  ⟨4289893,4528060⟩,
  ⟨4289677,4527855⟩,
  ⟨4289462,4527650⟩,
  ⟨4289247,4527446⟩,
  ⟨4289033,4527241⟩,
  ⟨4288818,4527037⟩,
  ⟨4288603,4526832⟩,
  ⟨4288388,4526628⟩,
  ⟨4288174,4526424⟩,
  ⟨4287960,4526219⟩,
  ⟨4287745,4526015⟩,
  ⟨4287531,4525811⟩,
  ⟨4287317,4525608⟩,
  ⟨4287103,4525404⟩,
  ⟨4286889,4525200⟩,
  ⟨4286675,4524997⟩,
  ⟨4286461,4524793⟩
]

theorem screenA247400Block02048_02080 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary02080 screenA247400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2048 screenA247400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02080_02112 : List CellEndpoint := [
  ⟨4286248,4524590⟩,
  ⟨4286034,4524386⟩,
  ⟨4285821,4524183⟩,
  ⟨4285607,4523980⟩,
  ⟨4285394,4523777⟩,
  ⟨4285181,4523574⟩,
  ⟨4284968,4523371⟩,
  ⟨4284755,4523168⟩,
  ⟨4284542,4522965⟩,
  ⟨4284329,4522763⟩,
  ⟨4284116,4522560⟩,
  ⟨4283904,4522358⟩,
  ⟨4283691,4522156⟩,
  ⟨4283479,4521953⟩,
  ⟨4283266,4521751⟩,
  ⟨4283054,4521549⟩,
  ⟨4282842,4521347⟩,
  ⟨4282630,4521145⟩,
  ⟨4282418,4520943⟩,
  ⟨4282206,4520742⟩,
  ⟨4281994,4520540⟩,
  ⟨4281782,4520338⟩,
  ⟨4281571,4520137⟩,
  ⟨4281359,4519936⟩,
  ⟨4281148,4519734⟩,
  ⟨4280936,4519533⟩,
  ⟨4280725,4519332⟩,
  ⟨4280514,4519131⟩,
  ⟨4280303,4518930⟩,
  ⟨4280092,4518729⟩,
  ⟨4279881,4518528⟩,
  ⟨4279670,4518328⟩
]

theorem screenA247400Block02080_02112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02080 screenA247400Boundary02112 screenA247400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2080 screenA247400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02112_02144 : List CellEndpoint := [
  ⟨4279459,4518127⟩,
  ⟨4279249,4517926⟩,
  ⟨4279038,4517726⟩,
  ⟨4278828,4517526⟩,
  ⟨4278617,4517325⟩,
  ⟨4278407,4517125⟩,
  ⟨4278197,4516925⟩,
  ⟨4277987,4516725⟩,
  ⟨4277777,4516525⟩,
  ⟨4277567,4516325⟩,
  ⟨4277357,4516126⟩,
  ⟨4277147,4515926⟩,
  ⟨4276938,4515727⟩,
  ⟨4276728,4515527⟩,
  ⟨4276519,4515328⟩,
  ⟨4276309,4515128⟩,
  ⟨4276100,4514929⟩,
  ⟨4275891,4514730⟩,
  ⟨4275682,4514531⟩,
  ⟨4275473,4514332⟩,
  ⟨4275264,4514133⟩,
  ⟨4275055,4513934⟩,
  ⟨4274846,4513736⟩,
  ⟨4274637,4513537⟩,
  ⟨4274429,4513338⟩,
  ⟨4274220,4513140⟩,
  ⟨4274012,4512942⟩,
  ⟨4273804,4512743⟩,
  ⟨4273595,4512545⟩,
  ⟨4273387,4512347⟩,
  ⟨4273179,4512149⟩,
  ⟨4272971,4511951⟩
]

theorem screenA247400Block02112_02144 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02112 screenA247400Boundary02144 screenA247400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2112 screenA247400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02144_02176 : List CellEndpoint := [
  ⟨4272763,4511753⟩,
  ⟨4272555,4511555⟩,
  ⟨4272348,4511358⟩,
  ⟨4272140,4511160⟩,
  ⟨4271933,4510963⟩,
  ⟨4271725,4510765⟩,
  ⟨4271518,4510568⟩,
  ⟨4271311,4510371⟩,
  ⟨4271103,4510173⟩,
  ⟨4270896,4509976⟩,
  ⟨4270689,4509779⟩,
  ⟨4270482,4509582⟩,
  ⟨4270276,4509385⟩,
  ⟨4270069,4509189⟩,
  ⟨4269862,4508992⟩,
  ⟨4269656,4508795⟩,
  ⟨4269449,4508599⟩,
  ⟨4269243,4508402⟩,
  ⟨4269036,4508206⟩,
  ⟨4268830,4508010⟩,
  ⟨4268624,4507814⟩,
  ⟨4268418,4507618⟩,
  ⟨4268212,4507421⟩,
  ⟨4268006,4507226⟩,
  ⟨4267800,4507030⟩,
  ⟨4267595,4506834⟩,
  ⟨4267389,4506638⟩,
  ⟨4267183,4506443⟩,
  ⟨4266978,4506247⟩,
  ⟨4266773,4506052⟩,
  ⟨4266567,4505856⟩,
  ⟨4266362,4505661⟩
]

theorem screenA247400Block02144_02176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02144 screenA247400Boundary02176 screenA247400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2144 screenA247400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02176_02208 : List CellEndpoint := [
  ⟨4266157,4505466⟩,
  ⟨4265952,4505271⟩,
  ⟨4265747,4505076⟩,
  ⟨4265542,4504881⟩,
  ⟨4265337,4504686⟩,
  ⟨4265133,4504491⟩,
  ⟨4264928,4504296⟩,
  ⟨4264724,4504102⟩,
  ⟨4264519,4503907⟩,
  ⟨4264315,4503713⟩,
  ⟨4264111,4503518⟩,
  ⟨4263906,4503324⟩,
  ⟨4263702,4503130⟩,
  ⟨4263498,4502936⟩,
  ⟨4263294,4502742⟩,
  ⟨4263091,4502548⟩,
  ⟨4262887,4502354⟩,
  ⟨4262683,4502160⟩,
  ⟨4262480,4501966⟩,
  ⟨4262276,4501772⟩,
  ⟨4262073,4501579⟩,
  ⟨4261869,4501385⟩,
  ⟨4261666,4501192⟩,
  ⟨4261463,4500999⟩,
  ⟨4261260,4500805⟩,
  ⟨4261057,4500612⟩,
  ⟨4260854,4500419⟩,
  ⟨4260651,4500226⟩,
  ⟨4260448,4500033⟩,
  ⟨4260246,4499840⟩,
  ⟨4260043,4499648⟩,
  ⟨4259840,4499455⟩
]

theorem screenA247400Block02176_02208 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02176 screenA247400Boundary02208 screenA247400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2176 screenA247400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02208_02240 : List CellEndpoint := [
  ⟨4259638,4499262⟩,
  ⟨4259436,4499070⟩,
  ⟨4259233,4498877⟩,
  ⟨4259031,4498685⟩,
  ⟨4258829,4498493⟩,
  ⟨4258627,4498300⟩,
  ⟨4258425,4498108⟩,
  ⟨4258223,4497916⟩,
  ⟨4258022,4497724⟩,
  ⟨4257820,4497532⟩,
  ⟨4257618,4497340⟩,
  ⟨4257417,4497149⟩,
  ⟨4257215,4496957⟩,
  ⟨4257014,4496765⟩,
  ⟨4256813,4496574⟩,
  ⟨4256612,4496383⟩,
  ⟨4256411,4496191⟩,
  ⟨4256210,4496000⟩,
  ⟨4256009,4495809⟩,
  ⟨4255808,4495618⟩,
  ⟨4255607,4495427⟩,
  ⟨4255406,4495236⟩,
  ⟨4255206,4495045⟩,
  ⟨4255005,4494854⟩,
  ⟨4254805,4494663⟩,
  ⟨4254604,4494473⟩,
  ⟨4254404,4494282⟩,
  ⟨4254204,4494092⟩,
  ⟨4254004,4493901⟩,
  ⟨4253804,4493711⟩,
  ⟨4253604,4493521⟩,
  ⟨4253404,4493330⟩
]

theorem screenA247400Block02208_02240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02208 screenA247400Boundary02240 screenA247400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2208 screenA247400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02240_02272 : List CellEndpoint := [
  ⟨4253204,4493140⟩,
  ⟨4253004,4492950⟩,
  ⟨4252805,4492760⟩,
  ⟨4252605,4492570⟩,
  ⟨4252406,4492381⟩,
  ⟨4252206,4492191⟩,
  ⟨4252007,4492001⟩,
  ⟨4251808,4491812⟩,
  ⟨4251608,4491622⟩,
  ⟨4251409,4491433⟩,
  ⟨4251210,4491243⟩,
  ⟨4251011,4491054⟩,
  ⟨4250813,4490865⟩,
  ⟨4250614,4490676⟩,
  ⟨4250415,4490487⟩,
  ⟨4250217,4490298⟩,
  ⟨4250018,4490109⟩,
  ⟨4249820,4489920⟩,
  ⟨4249621,4489732⟩,
  ⟨4249423,4489543⟩,
  ⟨4249225,4489354⟩,
  ⟨4249027,4489166⟩,
  ⟨4248828,4488977⟩,
  ⟨4248631,4488789⟩,
  ⟨4248433,4488601⟩,
  ⟨4248235,4488413⟩,
  ⟨4248037,4488225⟩,
  ⟨4247839,4488037⟩,
  ⟨4247642,4487849⟩,
  ⟨4247444,4487661⟩,
  ⟨4247247,4487473⟩,
  ⟨4247050,4487285⟩
]

theorem screenA247400Block02240_02272 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02240 screenA247400Boundary02272 screenA247400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2240 screenA247400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02272_02304 : List CellEndpoint := [
  ⟨4246852,4487098⟩,
  ⟨4246655,4486910⟩,
  ⟨4246458,4486722⟩,
  ⟨4246261,4486535⟩,
  ⟨4246064,4486348⟩,
  ⟨4245867,4486160⟩,
  ⟨4245670,4485973⟩,
  ⟨4245474,4485786⟩,
  ⟨4245277,4485599⟩,
  ⟨4245081,4485412⟩,
  ⟨4244884,4485225⟩,
  ⟨4244688,4485038⟩,
  ⟨4244491,4484852⟩,
  ⟨4244295,4484665⟩,
  ⟨4244099,4484478⟩,
  ⟨4243903,4484292⟩,
  ⟨4243707,4484105⟩,
  ⟨4243511,4483919⟩,
  ⟨4243315,4483733⟩,
  ⟨4243119,4483546⟩,
  ⟨4242924,4483360⟩,
  ⟨4242728,4483174⟩,
  ⟨4242532,4482988⟩,
  ⟨4242337,4482802⟩,
  ⟨4242141,4482616⟩,
  ⟨4241946,4482431⟩,
  ⟨4241751,4482245⟩,
  ⟨4241556,4482059⟩,
  ⟨4241361,4481874⟩,
  ⟨4241166,4481688⟩,
  ⟨4240971,4481503⟩,
  ⟨4240776,4481317⟩
]

theorem screenA247400Block02272_02304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02272 screenA247400Boundary02304 screenA247400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2272 screenA247400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02304_02336 : List CellEndpoint := [
  ⟨4240581,4481132⟩,
  ⟨4240386,4480947⟩,
  ⟨4240192,4480762⟩,
  ⟨4239997,4480577⟩,
  ⟨4239803,4480392⟩,
  ⟨4239608,4480207⟩,
  ⟨4239414,4480022⟩,
  ⟨4239220,4479837⟩,
  ⟨4239026,4479653⟩,
  ⟨4238831,4479468⟩,
  ⟨4238637,4479283⟩,
  ⟨4238443,4479099⟩,
  ⟨4238250,4478914⟩,
  ⟨4238056,4478730⟩,
  ⟨4237862,4478546⟩,
  ⟨4237668,4478362⟩,
  ⟨4237475,4478178⟩,
  ⟨4237281,4477994⟩,
  ⟨4237088,4477810⟩,
  ⟨4236895,4477626⟩,
  ⟨4236701,4477442⟩,
  ⟨4236508,4477258⟩,
  ⟨4236315,4477074⟩,
  ⟨4236122,4476891⟩,
  ⟨4235929,4476707⟩,
  ⟨4235736,4476524⟩,
  ⟨4235543,4476341⟩,
  ⟨4235351,4476157⟩,
  ⟨4235158,4475974⟩,
  ⟨4234965,4475791⟩,
  ⟨4234773,4475608⟩,
  ⟨4234580,4475425⟩
]

theorem screenA247400Block02304_02336 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02304 screenA247400Boundary02336 screenA247400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2304 screenA247400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02336_02368 : List CellEndpoint := [
  ⟨4234388,4475242⟩,
  ⟨4234196,4475059⟩,
  ⟨4234003,4474876⟩,
  ⟨4233811,4474693⟩,
  ⟨4233619,4474511⟩,
  ⟨4233427,4474328⟩,
  ⟨4233235,4474145⟩,
  ⟨4233043,4473963⟩,
  ⟨4232852,4473781⟩,
  ⟨4232660,4473598⟩,
  ⟨4232468,4473416⟩,
  ⟨4232277,4473234⟩,
  ⟨4232085,4473052⟩,
  ⟨4231894,4472870⟩,
  ⟨4231703,4472688⟩,
  ⟨4231511,4472506⟩,
  ⟨4231320,4472324⟩,
  ⟨4231129,4472142⟩,
  ⟨4230938,4471961⟩,
  ⟨4230747,4471779⟩,
  ⟨4230556,4471598⟩,
  ⟨4230365,4471416⟩,
  ⟨4230174,4471235⟩,
  ⟨4229984,4471053⟩,
  ⟨4229793,4470872⟩,
  ⟨4229603,4470691⟩,
  ⟨4229412,4470510⟩,
  ⟨4229222,4470329⟩,
  ⟨4229032,4470148⟩,
  ⟨4228841,4469967⟩,
  ⟨4228651,4469786⟩,
  ⟨4228461,4469605⟩
]

theorem screenA247400Block02336_02368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02336 screenA247400Boundary02368 screenA247400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2336 screenA247400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02368_02400 : List CellEndpoint := [
  ⟨4228271,4469425⟩,
  ⟨4228081,4469244⟩,
  ⟨4227891,4469063⟩,
  ⟨4227701,4468883⟩,
  ⟨4227512,4468702⟩,
  ⟨4227322,4468522⟩,
  ⟨4227132,4468342⟩,
  ⟨4226943,4468162⟩,
  ⟨4226753,4467981⟩,
  ⟨4226564,4467801⟩,
  ⟨4226375,4467621⟩,
  ⟨4226186,4467441⟩,
  ⟨4225996,4467262⟩,
  ⟨4225807,4467082⟩,
  ⟨4225618,4466902⟩,
  ⟨4225429,4466722⟩,
  ⟨4225240,4466543⟩,
  ⟨4225052,4466363⟩,
  ⟨4224863,4466184⟩,
  ⟨4224674,4466004⟩,
  ⟨4224486,4465825⟩,
  ⟨4224297,4465646⟩,
  ⟨4224109,4465467⟩,
  ⟨4223920,4465288⟩,
  ⟨4223732,4465108⟩,
  ⟨4223544,4464929⟩,
  ⟨4223356,4464751⟩,
  ⟨4223168,4464572⟩,
  ⟨4222980,4464393⟩,
  ⟨4222792,4464214⟩,
  ⟨4222604,4464036⟩,
  ⟨4222416,4463857⟩
]

theorem screenA247400Block02368_02400 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02368 screenA247400Boundary02400 screenA247400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2368 screenA247400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02400_02432 : List CellEndpoint := [
  ⟨4222228,4463679⟩,
  ⟨4222041,4463500⟩,
  ⟨4221853,4463322⟩,
  ⟨4221665,4463143⟩,
  ⟨4221478,4462965⟩,
  ⟨4221291,4462787⟩,
  ⟨4221103,4462609⟩,
  ⟨4220916,4462431⟩,
  ⟨4220729,4462253⟩,
  ⟨4220542,4462075⟩,
  ⟨4220355,4461897⟩,
  ⟨4220168,4461720⟩,
  ⟨4219981,4461542⟩,
  ⟨4219794,4461364⟩,
  ⟨4219607,4461187⟩,
  ⟨4219421,4461009⟩,
  ⟨4219234,4460832⟩,
  ⟨4219047,4460654⟩,
  ⟨4218861,4460477⟩,
  ⟨4218675,4460300⟩,
  ⟨4218488,4460123⟩,
  ⟨4218302,4459946⟩,
  ⟨4218116,4459769⟩,
  ⟨4217930,4459592⟩,
  ⟨4217744,4459415⟩,
  ⟨4217558,4459238⟩,
  ⟨4217372,4459061⟩,
  ⟨4217186,4458885⟩,
  ⟨4217000,4458708⟩,
  ⟨4216814,4458531⟩,
  ⟨4216629,4458355⟩,
  ⟨4216443,4458178⟩
]

theorem screenA247400Block02400_02432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02400 screenA247400Boundary02432 screenA247400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2400 screenA247400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02432_02464 : List CellEndpoint := [
  ⟨4216258,4458002⟩,
  ⟨4216072,4457826⟩,
  ⟨4215887,4457650⟩,
  ⟨4215702,4457473⟩,
  ⟨4215516,4457297⟩,
  ⟨4215331,4457121⟩,
  ⟨4215146,4456945⟩,
  ⟨4214961,4456769⟩,
  ⟨4214776,4456594⟩,
  ⟨4214591,4456418⟩,
  ⟨4214406,4456242⟩,
  ⟨4214222,4456066⟩,
  ⟨4214037,4455891⟩,
  ⟨4213852,4455715⟩,
  ⟨4213668,4455540⟩,
  ⟨4213483,4455365⟩,
  ⟨4213299,4455189⟩,
  ⟨4213115,4455014⟩,
  ⟨4212930,4454839⟩,
  ⟨4212746,4454664⟩,
  ⟨4212562,4454489⟩,
  ⟨4212378,4454314⟩,
  ⟨4212194,4454139⟩,
  ⟨4212010,4453964⟩,
  ⟨4211826,4453789⟩,
  ⟨4211642,4453614⟩,
  ⟨4211459,4453440⟩,
  ⟨4211275,4453265⟩,
  ⟨4211091,4453091⟩,
  ⟨4210908,4452916⟩,
  ⟨4210724,4452742⟩,
  ⟨4210541,4452568⟩
]

theorem screenA247400Block02432_02464 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02432 screenA247400Boundary02464 screenA247400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2432 screenA247400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02464_02496 : List CellEndpoint := [
  ⟨4210358,4452393⟩,
  ⟨4210174,4452219⟩,
  ⟨4209991,4452045⟩,
  ⟨4209808,4451871⟩,
  ⟨4209625,4451697⟩,
  ⟨4209442,4451523⟩,
  ⟨4209259,4451349⟩,
  ⟨4209076,4451175⟩,
  ⟨4208893,4451001⟩,
  ⟨4208711,4450828⟩,
  ⟨4208528,4450654⟩,
  ⟨4208345,4450481⟩,
  ⟨4208163,4450307⟩,
  ⟨4207980,4450134⟩,
  ⟨4207798,4449960⟩,
  ⟨4207616,4449787⟩,
  ⟨4207433,4449614⟩,
  ⟨4207251,4449441⟩,
  ⟨4207069,4449267⟩,
  ⟨4206887,4449094⟩,
  ⟨4206705,4448921⟩,
  ⟨4206523,4448748⟩,
  ⟨4206341,4448576⟩,
  ⟨4206159,4448403⟩,
  ⟨4205978,4448230⟩,
  ⟨4205796,4448057⟩,
  ⟨4205614,4447885⟩,
  ⟨4205433,4447712⟩,
  ⟨4205251,4447540⟩,
  ⟨4205070,4447367⟩,
  ⟨4204889,4447195⟩,
  ⟨4204707,4447023⟩
]

theorem screenA247400Block02464_02496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02464 screenA247400Boundary02496 screenA247400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2464 screenA247400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02496_02528 : List CellEndpoint := [
  ⟨4204526,4446850⟩,
  ⟨4204345,4446678⟩,
  ⟨4204164,4446506⟩,
  ⟨4203983,4446334⟩,
  ⟨4203802,4446162⟩,
  ⟨4203621,4445990⟩,
  ⟨4203440,4445818⟩,
  ⟨4203260,4445647⟩,
  ⟨4203079,4445475⟩,
  ⟨4202898,4445303⟩,
  ⟨4202718,4445132⟩,
  ⟨4202537,4444960⟩,
  ⟨4202357,4444789⟩,
  ⟨4202176,4444617⟩,
  ⟨4201996,4444446⟩,
  ⟨4201816,4444275⟩,
  ⟨4201636,4444103⟩,
  ⟨4201456,4443932⟩,
  ⟨4201276,4443761⟩,
  ⟨4201096,4443590⟩,
  ⟨4200916,4443419⟩,
  ⟨4200736,4443248⟩,
  ⟨4200556,4443077⟩,
  ⟨4200376,4442906⟩,
  ⟨4200197,4442736⟩,
  ⟨4200017,4442565⟩,
  ⟨4199838,4442394⟩,
  ⟨4199658,4442224⟩,
  ⟨4199479,4442053⟩,
  ⟨4199299,4441883⟩,
  ⟨4199120,4441713⟩,
  ⟨4198941,4441542⟩
]

theorem screenA247400Block02496_02528 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02496 screenA247400Boundary02528 screenA247400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2496 screenA247400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02528_02560 : List CellEndpoint := [
  ⟨4198762,4441372⟩,
  ⟨4198583,4441202⟩,
  ⟨4198404,4441032⟩,
  ⟨4198225,4440862⟩,
  ⟨4198046,4440692⟩,
  ⟨4197867,4440522⟩,
  ⟨4197688,4440352⟩,
  ⟨4197510,4440182⟩,
  ⟨4197331,4440012⟩,
  ⟨4197153,4439843⟩,
  ⟨4196974,4439673⟩,
  ⟨4196796,4439503⟩,
  ⟨4196617,4439334⟩,
  ⟨4196439,4439164⟩,
  ⟨4196261,4438995⟩,
  ⟨4196082,4438826⟩,
  ⟨4195904,4438656⟩,
  ⟨4195726,4438487⟩,
  ⟨4195548,4438318⟩,
  ⟨4195370,4438149⟩,
  ⟨4195193,4437980⟩,
  ⟨4195015,4437811⟩,
  ⟨4194837,4437642⟩,
  ⟨4194659,4437473⟩,
  ⟨4194482,4437305⟩,
  ⟨4194304,4437136⟩,
  ⟨4194127,4436967⟩,
  ⟨4193949,4436799⟩,
  ⟨4193772,4436630⟩,
  ⟨4193595,4436462⟩,
  ⟨4193417,4436293⟩,
  ⟨4193240,4436125⟩
]

theorem screenA247400Block02528_02560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02528 screenA247400Boundary02560 screenA247400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 2528 screenA247400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows02048_02112 : List CellEndpoint := screenA247400Rows02048_02080++screenA247400Rows02080_02112
theorem screenA247400Block02048_02112 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary02112 screenA247400Rows02048_02112 :=
  screenA247400Block02048_02080.append screenA247400Block02080_02112

def screenA247400Rows02112_02176 : List CellEndpoint := screenA247400Rows02112_02144++screenA247400Rows02144_02176
theorem screenA247400Block02112_02176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02112 screenA247400Boundary02176 screenA247400Rows02112_02176 :=
  screenA247400Block02112_02144.append screenA247400Block02144_02176

def screenA247400Rows02048_02176 : List CellEndpoint := screenA247400Rows02048_02112++screenA247400Rows02112_02176
theorem screenA247400Block02048_02176 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary02176 screenA247400Rows02048_02176 :=
  screenA247400Block02048_02112.append screenA247400Block02112_02176

def screenA247400Rows02176_02240 : List CellEndpoint := screenA247400Rows02176_02208++screenA247400Rows02208_02240
theorem screenA247400Block02176_02240 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02176 screenA247400Boundary02240 screenA247400Rows02176_02240 :=
  screenA247400Block02176_02208.append screenA247400Block02208_02240

def screenA247400Rows02240_02304 : List CellEndpoint := screenA247400Rows02240_02272++screenA247400Rows02272_02304
theorem screenA247400Block02240_02304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02240 screenA247400Boundary02304 screenA247400Rows02240_02304 :=
  screenA247400Block02240_02272.append screenA247400Block02272_02304

def screenA247400Rows02176_02304 : List CellEndpoint := screenA247400Rows02176_02240++screenA247400Rows02240_02304
theorem screenA247400Block02176_02304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02176 screenA247400Boundary02304 screenA247400Rows02176_02304 :=
  screenA247400Block02176_02240.append screenA247400Block02240_02304

def screenA247400Rows02048_02304 : List CellEndpoint := screenA247400Rows02048_02176++screenA247400Rows02176_02304
theorem screenA247400Block02048_02304 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary02304 screenA247400Rows02048_02304 :=
  screenA247400Block02048_02176.append screenA247400Block02176_02304

def screenA247400Rows02304_02368 : List CellEndpoint := screenA247400Rows02304_02336++screenA247400Rows02336_02368
theorem screenA247400Block02304_02368 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02304 screenA247400Boundary02368 screenA247400Rows02304_02368 :=
  screenA247400Block02304_02336.append screenA247400Block02336_02368

def screenA247400Rows02368_02432 : List CellEndpoint := screenA247400Rows02368_02400++screenA247400Rows02400_02432
theorem screenA247400Block02368_02432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02368 screenA247400Boundary02432 screenA247400Rows02368_02432 :=
  screenA247400Block02368_02400.append screenA247400Block02400_02432

def screenA247400Rows02304_02432 : List CellEndpoint := screenA247400Rows02304_02368++screenA247400Rows02368_02432
theorem screenA247400Block02304_02432 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02304 screenA247400Boundary02432 screenA247400Rows02304_02432 :=
  screenA247400Block02304_02368.append screenA247400Block02368_02432

def screenA247400Rows02432_02496 : List CellEndpoint := screenA247400Rows02432_02464++screenA247400Rows02464_02496
theorem screenA247400Block02432_02496 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02432 screenA247400Boundary02496 screenA247400Rows02432_02496 :=
  screenA247400Block02432_02464.append screenA247400Block02464_02496

def screenA247400Rows02496_02560 : List CellEndpoint := screenA247400Rows02496_02528++screenA247400Rows02528_02560
theorem screenA247400Block02496_02560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02496 screenA247400Boundary02560 screenA247400Rows02496_02560 :=
  screenA247400Block02496_02528.append screenA247400Block02528_02560

def screenA247400Rows02432_02560 : List CellEndpoint := screenA247400Rows02432_02496++screenA247400Rows02496_02560
theorem screenA247400Block02432_02560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02432 screenA247400Boundary02560 screenA247400Rows02432_02560 :=
  screenA247400Block02432_02496.append screenA247400Block02496_02560

def screenA247400Rows02304_02560 : List CellEndpoint := screenA247400Rows02304_02432++screenA247400Rows02432_02560
theorem screenA247400Block02304_02560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02304 screenA247400Boundary02560 screenA247400Rows02304_02560 :=
  screenA247400Block02304_02432.append screenA247400Block02432_02560

def screenA247400Rows02048_02560 : List CellEndpoint := screenA247400Rows02048_02304++screenA247400Rows02304_02560
theorem screenA247400Block02048_02560 : GridCertificateBlock screenA247400Parameters screenA247400Boundary02048 screenA247400Boundary02560 screenA247400Rows02048_02560 :=
  screenA247400Block02048_02304.append screenA247400Block02304_02560

end V8.RealModel.ScreenGrid
