import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows01536_01568 : List CellEndpoint := [
  ⟨4368602,4603092⟩,
  ⟨4368318,4602821⟩,
  ⟨4368034,4602550⟩,
  ⟨4367750,4602280⟩,
  ⟨4367467,4602009⟩,
  ⟨4367183,4601739⟩,
  ⟨4366900,4601469⟩,
  ⟨4366617,4601199⟩,
  ⟨4366334,4600929⟩,
  ⟨4366051,4600659⟩,
  ⟨4365768,4600389⟩,
  ⟨4365486,4600120⟩,
  ⟨4365204,4599851⟩,
  ⟨4364922,4599582⟩,
  ⟨4364640,4599313⟩,
  ⟨4364358,4599044⟩,
  ⟨4364076,4598776⟩,
  ⟨4363795,4598507⟩,
  ⟨4363513,4598239⟩,
  ⟨4363232,4597971⟩,
  ⟨4362951,4597703⟩,
  ⟨4362670,4597435⟩,
  ⟨4362390,4597167⟩,
  ⟨4362109,4596900⟩,
  ⟨4361829,4596633⟩,
  ⟨4361549,4596365⟩,
  ⟨4361269,4596098⟩,
  ⟨4360989,4595831⟩,
  ⟨4360709,4595565⟩,
  ⟨4360430,4595298⟩,
  ⟨4360150,4595032⟩,
  ⟨4359871,4594766⟩
]

theorem screenA198400Block01536_01568 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01536 screenA198400Boundary01568 screenA198400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1536 screenA198400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01568_01600 : List CellEndpoint := [
  ⟨4359592,4594500⟩,
  ⟨4359313,4594234⟩,
  ⟨4359034,4593968⟩,
  ⟨4358756,4593702⟩,
  ⟨4358477,4593437⟩,
  ⟨4358199,4593172⟩,
  ⟨4357921,4592906⟩,
  ⟨4357643,4592641⟩,
  ⟨4357365,4592377⟩,
  ⟨4357088,4592112⟩,
  ⟨4356810,4591847⟩,
  ⟨4356533,4591583⟩,
  ⟨4356256,4591319⟩,
  ⟨4355979,4591055⟩,
  ⟨4355702,4590791⟩,
  ⟨4355426,4590527⟩,
  ⟨4355149,4590263⟩,
  ⟨4354873,4590000⟩,
  ⟨4354597,4589737⟩,
  ⟨4354321,4589473⟩,
  ⟨4354045,4589210⟩,
  ⟨4353769,4588948⟩,
  ⟨4353494,4588685⟩,
  ⟨4353218,4588422⟩,
  ⟨4352943,4588160⟩,
  ⟨4352668,4587898⟩,
  ⟨4352393,4587636⟩,
  ⟨4352118,4587374⟩,
  ⟨4351844,4587112⟩,
  ⟨4351569,4586850⟩,
  ⟨4351295,4586589⟩,
  ⟨4351021,4586327⟩
]

theorem screenA198400Block01568_01600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01568 screenA198400Boundary01600 screenA198400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1568 screenA198400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01600_01632 : List CellEndpoint := [
  ⟨4350747,4586066⟩,
  ⟨4350473,4585805⟩,
  ⟨4350199,4585544⟩,
  ⟨4349926,4585284⟩,
  ⟨4349653,4585023⟩,
  ⟨4349379,4584762⟩,
  ⟨4349106,4584502⟩,
  ⟨4348833,4584242⟩,
  ⟨4348561,4583982⟩,
  ⟨4348288,4583722⟩,
  ⟨4348016,4583462⟩,
  ⟨4347743,4583203⟩,
  ⟨4347471,4582943⟩,
  ⟨4347199,4582684⟩,
  ⟨4346928,4582425⟩,
  ⟨4346656,4582166⟩,
  ⟨4346384,4581907⟩,
  ⟨4346113,4581649⟩,
  ⟨4345842,4581390⟩,
  ⟨4345571,4581132⟩,
  ⟨4345300,4580873⟩,
  ⟨4345029,4580615⟩,
  ⟨4344759,4580357⟩,
  ⟨4344488,4580100⟩,
  ⟨4344218,4579842⟩,
  ⟨4343948,4579584⟩,
  ⟨4343678,4579327⟩,
  ⟨4343408,4579070⟩,
  ⟨4343138,4578813⟩,
  ⟨4342869,4578556⟩,
  ⟨4342599,4578299⟩,
  ⟨4342330,4578042⟩
]

theorem screenA198400Block01600_01632 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01600 screenA198400Boundary01632 screenA198400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1600 screenA198400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01632_01664 : List CellEndpoint := [
  ⟨4342061,4577786⟩,
  ⟨4341792,4577530⟩,
  ⟨4341523,4577273⟩,
  ⟨4341255,4577017⟩,
  ⟨4340986,4576761⟩,
  ⟨4340718,4576506⟩,
  ⟨4340450,4576250⟩,
  ⟨4340181,4575995⟩,
  ⟨4339914,4575739⟩,
  ⟨4339646,4575484⟩,
  ⟨4339378,4575229⟩,
  ⟨4339111,4574974⟩,
  ⟨4338843,4574719⟩,
  ⟨4338576,4574465⟩,
  ⟨4338309,4574210⟩,
  ⟨4338042,4573956⟩,
  ⟨4337776,4573701⟩,
  ⟨4337509,4573447⟩,
  ⟨4337243,4573193⟩,
  ⟨4336976,4572940⟩,
  ⟨4336710,4572686⟩,
  ⟨4336444,4572433⟩,
  ⟨4336178,4572179⟩,
  ⟨4335913,4571926⟩,
  ⟨4335647,4571673⟩,
  ⟨4335382,4571420⟩,
  ⟨4335117,4571167⟩,
  ⟨4334851,4570914⟩,
  ⟨4334586,4570662⟩,
  ⟨4334322,4570409⟩,
  ⟨4334057,4570157⟩,
  ⟨4333792,4569905⟩
]

theorem screenA198400Block01632_01664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01632 screenA198400Boundary01664 screenA198400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1632 screenA198400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01664_01696 : List CellEndpoint := [
  ⟨4333528,4569653⟩,
  ⟨4333264,4569401⟩,
  ⟨4333000,4569150⟩,
  ⟨4332736,4568898⟩,
  ⟨4332472,4568647⟩,
  ⟨4332208,4568395⟩,
  ⟨4331945,4568144⟩,
  ⟨4331681,4567893⟩,
  ⟨4331418,4567642⟩,
  ⟨4331155,4567392⟩,
  ⟨4330892,4567141⟩,
  ⟨4330629,4566890⟩,
  ⟨4330367,4566640⟩,
  ⟨4330104,4566390⟩,
  ⟨4329842,4566140⟩,
  ⟨4329579,4565890⟩,
  ⟨4329317,4565640⟩,
  ⟨4329055,4565391⟩,
  ⟨4328793,4565141⟩,
  ⟨4328532,4564892⟩,
  ⟨4328270,4564642⟩,
  ⟨4328009,4564393⟩,
  ⟨4327748,4564144⟩,
  ⟨4327486,4563896⟩,
  ⟨4327225,4563647⟩,
  ⟨4326965,4563398⟩,
  ⟨4326704,4563150⟩,
  ⟨4326443,4562902⟩,
  ⟨4326183,4562653⟩,
  ⟨4325923,4562405⟩,
  ⟨4325663,4562158⟩,
  ⟨4325403,4561910⟩
]

theorem screenA198400Block01664_01696 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01664 screenA198400Boundary01696 screenA198400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1664 screenA198400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01696_01728 : List CellEndpoint := [
  ⟨4325143,4561662⟩,
  ⟨4324883,4561415⟩,
  ⟨4324623,4561167⟩,
  ⟨4324364,4560920⟩,
  ⟨4324105,4560673⟩,
  ⟨4323845,4560426⟩,
  ⟨4323586,4560179⟩,
  ⟨4323328,4559933⟩,
  ⟨4323069,4559686⟩,
  ⟨4322810,4559440⟩,
  ⟨4322552,4559193⟩,
  ⟨4322293,4558947⟩,
  ⟨4322035,4558701⟩,
  ⟨4321777,4558455⟩,
  ⟨4321519,4558209⟩,
  ⟨4321261,4557964⟩,
  ⟨4321004,4557718⟩,
  ⟨4320746,4557473⟩,
  ⟨4320489,4557228⟩,
  ⟨4320231,4556983⟩,
  ⟨4319974,4556738⟩,
  ⟨4319717,4556493⟩,
  ⟨4319461,4556248⟩,
  ⟨4319204,4556004⟩,
  ⟨4318947,4555759⟩,
  ⟨4318691,4555515⟩,
  ⟨4318434,4555271⟩,
  ⟨4318178,4555026⟩,
  ⟨4317922,4554783⟩,
  ⟨4317666,4554539⟩,
  ⟨4317411,4554295⟩,
  ⟨4317155,4554052⟩
]

theorem screenA198400Block01696_01728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01696 screenA198400Boundary01728 screenA198400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1696 screenA198400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01728_01760 : List CellEndpoint := [
  ⟨4316899,4553808⟩,
  ⟨4316644,4553565⟩,
  ⟨4316389,4553322⟩,
  ⟨4316134,4553079⟩,
  ⟨4315879,4552836⟩,
  ⟨4315624,4552593⟩,
  ⟨4315369,4552350⟩,
  ⟨4315115,4552108⟩,
  ⟨4314860,4551865⟩,
  ⟨4314606,4551623⟩,
  ⟨4314352,4551381⟩,
  ⟨4314098,4551139⟩,
  ⟨4313844,4550897⟩,
  ⟨4313590,4550655⟩,
  ⟨4313337,4550414⟩,
  ⟨4313083,4550172⟩,
  ⟨4312830,4549931⟩,
  ⟨4312576,4549690⟩,
  ⟨4312323,4549448⟩,
  ⟨4312070,4549207⟩,
  ⟨4311817,4548967⟩,
  ⟨4311565,4548726⟩,
  ⟨4311312,4548485⟩,
  ⟨4311060,4548245⟩,
  ⟨4310807,4548004⟩,
  ⟨4310555,4547764⟩,
  ⟨4310303,4547524⟩,
  ⟨4310051,4547284⟩,
  ⟨4309799,4547044⟩,
  ⟨4309548,4546804⟩,
  ⟨4309296,4546565⟩,
  ⟨4309045,4546325⟩
]

theorem screenA198400Block01728_01760 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01728 screenA198400Boundary01760 screenA198400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1728 screenA198400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01760_01792 : List CellEndpoint := [
  ⟨4308793,4546086⟩,
  ⟨4308542,4545847⟩,
  ⟨4308291,4545608⟩,
  ⟨4308040,4545369⟩,
  ⟨4307790,4545130⟩,
  ⟨4307539,4544891⟩,
  ⟨4307288,4544652⟩,
  ⟨4307038,4544414⟩,
  ⟨4306788,4544175⟩,
  ⟨4306538,4543937⟩,
  ⟨4306288,4543699⟩,
  ⟨4306038,4543461⟩,
  ⟨4305788,4543223⟩,
  ⟨4305538,4542985⟩,
  ⟨4305289,4542748⟩,
  ⟨4305040,4542510⟩,
  ⟨4304790,4542273⟩,
  ⟨4304541,4542036⟩,
  ⟨4304292,4541798⟩,
  ⟨4304043,4541561⟩,
  ⟨4303795,4541325⟩,
  ⟨4303546,4541088⟩,
  ⟨4303298,4540851⟩,
  ⟨4303049,4540615⟩,
  ⟨4302801,4540378⟩,
  ⟨4302553,4540142⟩,
  ⟨4302305,4539906⟩,
  ⟨4302057,4539670⟩,
  ⟨4301809,4539434⟩,
  ⟨4301562,4539198⟩,
  ⟨4301314,4538962⟩,
  ⟨4301067,4538727⟩
]

theorem screenA198400Block01760_01792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01760 screenA198400Boundary01792 screenA198400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1760 screenA198400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01792_01824 : List CellEndpoint := [
  ⟨4300820,4538491⟩,
  ⟨4300573,4538256⟩,
  ⟨4300326,4538021⟩,
  ⟨4300079,4537786⟩,
  ⟨4299832,4537551⟩,
  ⟨4299586,4537316⟩,
  ⟨4299339,4537081⟩,
  ⟨4299093,4536846⟩,
  ⟨4298847,4536612⟩,
  ⟨4298600,4536377⟩,
  ⟨4298354,4536143⟩,
  ⟨4298109,4535909⟩,
  ⟨4297863,4535675⟩,
  ⟨4297617,4535441⟩,
  ⟨4297372,4535207⟩,
  ⟨4297126,4534974⟩,
  ⟨4296881,4534740⟩,
  ⟨4296636,4534507⟩,
  ⟨4296391,4534273⟩,
  ⟨4296146,4534040⟩,
  ⟨4295902,4533807⟩,
  ⟨4295657,4533574⟩,
  ⟨4295412,4533341⟩,
  ⟨4295168,4533109⟩,
  ⟨4294924,4532876⟩,
  ⟨4294680,4532644⟩,
  ⟨4294436,4532411⟩,
  ⟨4294192,4532179⟩,
  ⟨4293948,4531947⟩,
  ⟨4293704,4531715⟩,
  ⟨4293461,4531483⟩,
  ⟨4293217,4531251⟩
]

theorem screenA198400Block01792_01824 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01792 screenA198400Boundary01824 screenA198400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1792 screenA198400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01824_01856 : List CellEndpoint := [
  ⟨4292974,4531019⟩,
  ⟨4292731,4530788⟩,
  ⟨4292488,4530556⟩,
  ⟨4292245,4530325⟩,
  ⟨4292002,4530094⟩,
  ⟨4291759,4529863⟩,
  ⟨4291517,4529632⟩,
  ⟨4291274,4529401⟩,
  ⟨4291032,4529170⟩,
  ⟨4290790,4528940⟩,
  ⟨4290548,4528709⟩,
  ⟨4290306,4528479⟩,
  ⟨4290064,4528248⟩,
  ⟨4289822,4528018⟩,
  ⟨4289581,4527788⟩,
  ⟨4289339,4527558⟩,
  ⟨4289098,4527328⟩,
  ⟨4288857,4527099⟩,
  ⟨4288615,4526869⟩,
  ⟨4288374,4526640⟩,
  ⟨4288134,4526410⟩,
  ⟨4287893,4526181⟩,
  ⟨4287652,4525952⟩,
  ⟨4287412,4525723⟩,
  ⟨4287171,4525494⟩,
  ⟨4286931,4525265⟩,
  ⟨4286691,4525036⟩,
  ⟨4286451,4524808⟩,
  ⟨4286211,4524579⟩,
  ⟨4285971,4524351⟩,
  ⟨4285731,4524123⟩,
  ⟨4285491,4523895⟩
]

theorem screenA198400Block01824_01856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01824 screenA198400Boundary01856 screenA198400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1824 screenA198400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01856_01888 : List CellEndpoint := [
  ⟨4285252,4523667⟩,
  ⟨4285013,4523439⟩,
  ⟨4284773,4523211⟩,
  ⟨4284534,4522983⟩,
  ⟨4284295,4522756⟩,
  ⟨4284056,4522528⟩,
  ⟨4283817,4522301⟩,
  ⟨4283579,4522074⟩,
  ⟨4283340,4521846⟩,
  ⟨4283102,4521619⟩,
  ⟨4282863,4521393⟩,
  ⟨4282625,4521166⟩,
  ⟨4282387,4520939⟩,
  ⟨4282149,4520713⟩,
  ⟨4281911,4520486⟩,
  ⟨4281674,4520260⟩,
  ⟨4281436,4520033⟩,
  ⟨4281198,4519807⟩,
  ⟨4280961,4519581⟩,
  ⟨4280724,4519355⟩,
  ⟨4280487,4519130⟩,
  ⟨4280249,4518904⟩,
  ⟨4280013,4518678⟩,
  ⟨4279776,4518453⟩,
  ⟨4279539,4518228⟩,
  ⟨4279302,4518002⟩,
  ⟨4279066,4517777⟩,
  ⟨4278830,4517552⟩,
  ⟨4278593,4517327⟩,
  ⟨4278357,4517102⟩,
  ⟨4278121,4516878⟩,
  ⟨4277885,4516653⟩
]

theorem screenA198400Block01856_01888 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01856 screenA198400Boundary01888 screenA198400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1856 screenA198400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01888_01920 : List CellEndpoint := [
  ⟨4277649,4516429⟩,
  ⟨4277414,4516204⟩,
  ⟨4277178,4515980⟩,
  ⟨4276943,4515756⟩,
  ⟨4276707,4515532⟩,
  ⟨4276472,4515308⟩,
  ⟨4276237,4515084⟩,
  ⟨4276002,4514860⟩,
  ⟨4275767,4514637⟩,
  ⟨4275532,4514413⟩,
  ⟨4275297,4514190⟩,
  ⟨4275063,4513967⟩,
  ⟨4274828,4513743⟩,
  ⟨4274594,4513520⟩,
  ⟨4274360,4513297⟩,
  ⟨4274126,4513074⟩,
  ⟨4273892,4512852⟩,
  ⟨4273658,4512629⟩,
  ⟨4273424,4512406⟩,
  ⟨4273190,4512184⟩,
  ⟨4272957,4511962⟩,
  ⟨4272723,4511739⟩,
  ⟨4272490,4511517⟩,
  ⟨4272257,4511295⟩,
  ⟨4272023,4511073⟩,
  ⟨4271790,4510852⟩,
  ⟨4271558,4510630⟩,
  ⟨4271325,4510408⟩,
  ⟨4271092,4510187⟩,
  ⟨4270859,4509965⟩,
  ⟨4270627,4509744⟩,
  ⟨4270395,4509523⟩
]

theorem screenA198400Block01888_01920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01888 screenA198400Boundary01920 screenA198400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1888 screenA198400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01920_01952 : List CellEndpoint := [
  ⟨4270162,4509302⟩,
  ⟨4269930,4509081⟩,
  ⟨4269698,4508860⟩,
  ⟨4269466,4508639⟩,
  ⟨4269234,4508419⟩,
  ⟨4269003,4508198⟩,
  ⟨4268771,4507978⟩,
  ⟨4268540,4507758⟩,
  ⟨4268308,4507537⟩,
  ⟨4268077,4507317⟩,
  ⟨4267846,4507097⟩,
  ⟨4267615,4506877⟩,
  ⟨4267384,4506657⟩,
  ⟨4267153,4506438⟩,
  ⟨4266922,4506218⟩,
  ⟨4266692,4505999⟩,
  ⟨4266461,4505779⟩,
  ⟨4266231,4505560⟩,
  ⟨4266000,4505341⟩,
  ⟨4265770,4505122⟩,
  ⟨4265540,4504903⟩,
  ⟨4265310,4504684⟩,
  ⟨4265080,4504465⟩,
  ⟨4264851,4504246⟩,
  ⟨4264621,4504028⟩,
  ⟨4264391,4503809⟩,
  ⟨4264162,4503591⟩,
  ⟨4263933,4503373⟩,
  ⟨4263703,4503155⟩,
  ⟨4263474,4502937⟩,
  ⟨4263245,4502719⟩,
  ⟨4263016,4502501⟩
]

theorem screenA198400Block01920_01952 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01920 screenA198400Boundary01952 screenA198400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1920 screenA198400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01952_01984 : List CellEndpoint := [
  ⟨4262787,4502283⟩,
  ⟨4262559,4502065⟩,
  ⟨4262330,4501848⟩,
  ⟨4262102,4501630⟩,
  ⟨4261873,4501413⟩,
  ⟨4261645,4501196⟩,
  ⟨4261417,4500979⟩,
  ⟨4261189,4500762⟩,
  ⟨4260961,4500545⟩,
  ⟨4260733,4500328⟩,
  ⟨4260505,4500111⟩,
  ⟨4260278,4499894⟩,
  ⟨4260050,4499678⟩,
  ⟨4259823,4499462⟩,
  ⟨4259595,4499245⟩,
  ⟨4259368,4499029⟩,
  ⟨4259141,4498813⟩,
  ⟨4258914,4498597⟩,
  ⟨4258687,4498381⟩,
  ⟨4258460,4498165⟩,
  ⟨4258233,4497949⟩,
  ⟨4258007,4497734⟩,
  ⟨4257780,4497518⟩,
  ⟨4257554,4497303⟩,
  ⟨4257328,4497087⟩,
  ⟨4257101,4496872⟩,
  ⟨4256875,4496657⟩,
  ⟨4256649,4496442⟩,
  ⟨4256424,4496227⟩,
  ⟨4256198,4496012⟩,
  ⟨4255972,4495798⟩,
  ⟨4255747,4495583⟩
]

theorem screenA198400Block01952_01984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01952 screenA198400Boundary01984 screenA198400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1952 screenA198400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01984_02016 : List CellEndpoint := [
  ⟨4255521,4495368⟩,
  ⟨4255296,4495154⟩,
  ⟨4255070,4494940⟩,
  ⟨4254845,4494725⟩,
  ⟨4254620,4494511⟩,
  ⟨4254395,4494297⟩,
  ⟨4254170,4494083⟩,
  ⟨4253946,4493869⟩,
  ⟨4253721,4493656⟩,
  ⟨4253496,4493442⟩,
  ⟨4253272,4493228⟩,
  ⟨4253048,4493015⟩,
  ⟨4252823,4492802⟩,
  ⟨4252599,4492588⟩,
  ⟨4252375,4492375⟩,
  ⟨4252151,4492162⟩,
  ⟨4251927,4491949⟩,
  ⟨4251704,4491736⟩,
  ⟨4251480,4491523⟩,
  ⟨4251257,4491311⟩,
  ⟨4251033,4491098⟩,
  ⟨4250810,4490886⟩,
  ⟨4250587,4490673⟩,
  ⟨4250363,4490461⟩,
  ⟨4250140,4490249⟩,
  ⟨4249917,4490037⟩,
  ⟨4249695,4489825⟩,
  ⟨4249472,4489613⟩,
  ⟨4249249,4489401⟩,
  ⟨4249027,4489189⟩,
  ⟨4248804,4488978⟩,
  ⟨4248582,4488766⟩
]

theorem screenA198400Block01984_02016 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01984 screenA198400Boundary02016 screenA198400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1984 screenA198400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02016_02048 : List CellEndpoint := [
  ⟨4248360,4488555⟩,
  ⟨4248138,4488343⟩,
  ⟨4247916,4488132⟩,
  ⟨4247694,4487921⟩,
  ⟨4247472,4487710⟩,
  ⟨4247250,4487499⟩,
  ⟨4247028,4487288⟩,
  ⟨4246807,4487077⟩,
  ⟨4246585,4486867⟩,
  ⟨4246364,4486656⟩,
  ⟨4246143,4486446⟩,
  ⟨4245922,4486235⟩,
  ⟨4245701,4486025⟩,
  ⟨4245480,4485815⟩,
  ⟨4245259,4485605⟩,
  ⟨4245038,4485395⟩,
  ⟨4244818,4485185⟩,
  ⟨4244597,4484975⟩,
  ⟨4244377,4484765⟩,
  ⟨4244156,4484556⟩,
  ⟨4243936,4484346⟩,
  ⟨4243716,4484137⟩,
  ⟨4243496,4483927⟩,
  ⟨4243276,4483718⟩,
  ⟨4243056,4483509⟩,
  ⟨4242836,4483300⟩,
  ⟨4242616,4483091⟩,
  ⟨4242397,4482882⟩,
  ⟨4242177,4482673⟩,
  ⟨4241958,4482465⟩,
  ⟨4241739,4482256⟩,
  ⟨4241520,4482048⟩
]

theorem screenA198400Block02016_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02016 screenA198400Boundary02048 screenA198400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2016 screenA198400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01536_01600 : List CellEndpoint := screenA198400Rows01536_01568++screenA198400Rows01568_01600
theorem screenA198400Block01536_01600 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01536 screenA198400Boundary01600 screenA198400Rows01536_01600 :=
  screenA198400Block01536_01568.append screenA198400Block01568_01600

def screenA198400Rows01600_01664 : List CellEndpoint := screenA198400Rows01600_01632++screenA198400Rows01632_01664
theorem screenA198400Block01600_01664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01600 screenA198400Boundary01664 screenA198400Rows01600_01664 :=
  screenA198400Block01600_01632.append screenA198400Block01632_01664

def screenA198400Rows01536_01664 : List CellEndpoint := screenA198400Rows01536_01600++screenA198400Rows01600_01664
theorem screenA198400Block01536_01664 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01536 screenA198400Boundary01664 screenA198400Rows01536_01664 :=
  screenA198400Block01536_01600.append screenA198400Block01600_01664

def screenA198400Rows01664_01728 : List CellEndpoint := screenA198400Rows01664_01696++screenA198400Rows01696_01728
theorem screenA198400Block01664_01728 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01664 screenA198400Boundary01728 screenA198400Rows01664_01728 :=
  screenA198400Block01664_01696.append screenA198400Block01696_01728

def screenA198400Rows01728_01792 : List CellEndpoint := screenA198400Rows01728_01760++screenA198400Rows01760_01792
theorem screenA198400Block01728_01792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01728 screenA198400Boundary01792 screenA198400Rows01728_01792 :=
  screenA198400Block01728_01760.append screenA198400Block01760_01792

def screenA198400Rows01664_01792 : List CellEndpoint := screenA198400Rows01664_01728++screenA198400Rows01728_01792
theorem screenA198400Block01664_01792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01664 screenA198400Boundary01792 screenA198400Rows01664_01792 :=
  screenA198400Block01664_01728.append screenA198400Block01728_01792

def screenA198400Rows01536_01792 : List CellEndpoint := screenA198400Rows01536_01664++screenA198400Rows01664_01792
theorem screenA198400Block01536_01792 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01536 screenA198400Boundary01792 screenA198400Rows01536_01792 :=
  screenA198400Block01536_01664.append screenA198400Block01664_01792

def screenA198400Rows01792_01856 : List CellEndpoint := screenA198400Rows01792_01824++screenA198400Rows01824_01856
theorem screenA198400Block01792_01856 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01792 screenA198400Boundary01856 screenA198400Rows01792_01856 :=
  screenA198400Block01792_01824.append screenA198400Block01824_01856

def screenA198400Rows01856_01920 : List CellEndpoint := screenA198400Rows01856_01888++screenA198400Rows01888_01920
theorem screenA198400Block01856_01920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01856 screenA198400Boundary01920 screenA198400Rows01856_01920 :=
  screenA198400Block01856_01888.append screenA198400Block01888_01920

def screenA198400Rows01792_01920 : List CellEndpoint := screenA198400Rows01792_01856++screenA198400Rows01856_01920
theorem screenA198400Block01792_01920 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01792 screenA198400Boundary01920 screenA198400Rows01792_01920 :=
  screenA198400Block01792_01856.append screenA198400Block01856_01920

def screenA198400Rows01920_01984 : List CellEndpoint := screenA198400Rows01920_01952++screenA198400Rows01952_01984
theorem screenA198400Block01920_01984 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01920 screenA198400Boundary01984 screenA198400Rows01920_01984 :=
  screenA198400Block01920_01952.append screenA198400Block01952_01984

def screenA198400Rows01984_02048 : List CellEndpoint := screenA198400Rows01984_02016++screenA198400Rows02016_02048
theorem screenA198400Block01984_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01984 screenA198400Boundary02048 screenA198400Rows01984_02048 :=
  screenA198400Block01984_02016.append screenA198400Block02016_02048

def screenA198400Rows01920_02048 : List CellEndpoint := screenA198400Rows01920_01984++screenA198400Rows01984_02048
theorem screenA198400Block01920_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01920 screenA198400Boundary02048 screenA198400Rows01920_02048 :=
  screenA198400Block01920_01984.append screenA198400Block01984_02048

def screenA198400Rows01792_02048 : List CellEndpoint := screenA198400Rows01792_01920++screenA198400Rows01920_02048
theorem screenA198400Block01792_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01792 screenA198400Boundary02048 screenA198400Rows01792_02048 :=
  screenA198400Block01792_01920.append screenA198400Block01920_02048

def screenA198400Rows01536_02048 : List CellEndpoint := screenA198400Rows01536_01792++screenA198400Rows01792_02048
theorem screenA198400Block01536_02048 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01536 screenA198400Boundary02048 screenA198400Rows01536_02048 :=
  screenA198400Block01536_01792.append screenA198400Block01792_02048

end V8.RealModel.ScreenGrid
