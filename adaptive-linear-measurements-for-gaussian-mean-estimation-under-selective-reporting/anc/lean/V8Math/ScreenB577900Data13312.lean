import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows13312_13344 : List CellEndpoint := [
  ⟨3607411,3887851⟩,
  ⟨3607371,3887815⟩,
  ⟨3607331,3887778⟩,
  ⟨3607290,3887742⟩,
  ⟨3607250,3887705⟩,
  ⟨3607210,3887669⟩,
  ⟨3607169,3887632⟩,
  ⟨3607129,3887596⟩,
  ⟨3607089,3887560⟩,
  ⟨3607048,3887523⟩,
  ⟨3607008,3887487⟩,
  ⟨3606968,3887450⟩,
  ⟨3606927,3887414⟩,
  ⟨3606887,3887377⟩,
  ⟨3606847,3887341⟩,
  ⟨3606806,3887304⟩,
  ⟨3606766,3887268⟩,
  ⟨3606726,3887232⟩,
  ⟨3606685,3887195⟩,
  ⟨3606645,3887159⟩,
  ⟨3606605,3887122⟩,
  ⟨3606564,3887086⟩,
  ⟨3606524,3887049⟩,
  ⟨3606484,3887013⟩,
  ⟨3606443,3886977⟩,
  ⟨3606403,3886940⟩,
  ⟨3606363,3886904⟩,
  ⟨3606323,3886867⟩,
  ⟨3606282,3886831⟩,
  ⟨3606242,3886795⟩,
  ⟨3606202,3886758⟩,
  ⟨3606161,3886722⟩
]

theorem screenB577900Block13312_13344 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary13344 screenB577900Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13312 screenB577900Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13344_13376 : List CellEndpoint := [
  ⟨3606121,3886685⟩,
  ⟨3606081,3886649⟩,
  ⟨3606041,3886613⟩,
  ⟨3606000,3886576⟩,
  ⟨3605960,3886540⟩,
  ⟨3605920,3886503⟩,
  ⟨3605879,3886467⟩,
  ⟨3605839,3886431⟩,
  ⟨3605799,3886394⟩,
  ⟨3605759,3886358⟩,
  ⟨3605718,3886321⟩,
  ⟨3605678,3886285⟩,
  ⟨3605638,3886249⟩,
  ⟨3605598,3886212⟩,
  ⟨3605557,3886176⟩,
  ⟨3605517,3886140⟩,
  ⟨3605477,3886103⟩,
  ⟨3605437,3886067⟩,
  ⟨3605396,3886031⟩,
  ⟨3605356,3885994⟩,
  ⟨3605316,3885958⟩,
  ⟨3605276,3885921⟩,
  ⟨3605235,3885885⟩,
  ⟨3605195,3885849⟩,
  ⟨3605155,3885812⟩,
  ⟨3605115,3885776⟩,
  ⟨3605074,3885740⟩,
  ⟨3605034,3885703⟩,
  ⟨3604994,3885667⟩,
  ⟨3604954,3885631⟩,
  ⟨3604913,3885594⟩,
  ⟨3604873,3885558⟩
]

theorem screenB577900Block13344_13376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13344 screenB577900Boundary13376 screenB577900Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13344 screenB577900Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13376_13408 : List CellEndpoint := [
  ⟨3604833,3885522⟩,
  ⟨3604793,3885485⟩,
  ⟨3604753,3885449⟩,
  ⟨3604712,3885413⟩,
  ⟨3604672,3885377⟩,
  ⟨3604632,3885340⟩,
  ⟨3604592,3885304⟩,
  ⟨3604552,3885268⟩,
  ⟨3604511,3885231⟩,
  ⟨3604471,3885195⟩,
  ⟨3604431,3885159⟩,
  ⟨3604391,3885122⟩,
  ⟨3604351,3885086⟩,
  ⟨3604310,3885050⟩,
  ⟨3604270,3885014⟩,
  ⟨3604230,3884977⟩,
  ⟨3604190,3884941⟩,
  ⟨3604150,3884905⟩,
  ⟨3604109,3884868⟩,
  ⟨3604069,3884832⟩,
  ⟨3604029,3884796⟩,
  ⟨3603989,3884760⟩,
  ⟨3603949,3884723⟩,
  ⟨3603909,3884687⟩,
  ⟨3603868,3884651⟩,
  ⟨3603828,3884614⟩,
  ⟨3603788,3884578⟩,
  ⟨3603748,3884542⟩,
  ⟨3603708,3884506⟩,
  ⟨3603668,3884469⟩,
  ⟨3603628,3884433⟩,
  ⟨3603587,3884397⟩
]

theorem screenB577900Block13376_13408 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13376 screenB577900Boundary13408 screenB577900Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13376 screenB577900Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13408_13440 : List CellEndpoint := [
  ⟨3603547,3884361⟩,
  ⟨3603507,3884324⟩,
  ⟨3603467,3884288⟩,
  ⟨3603427,3884252⟩,
  ⟨3603387,3884216⟩,
  ⟨3603347,3884180⟩,
  ⟨3603306,3884143⟩,
  ⟨3603266,3884107⟩,
  ⟨3603226,3884071⟩,
  ⟨3603186,3884035⟩,
  ⟨3603146,3883998⟩,
  ⟨3603106,3883962⟩,
  ⟨3603066,3883926⟩,
  ⟨3603026,3883890⟩,
  ⟨3602985,3883854⟩,
  ⟨3602945,3883817⟩,
  ⟨3602905,3883781⟩,
  ⟨3602865,3883745⟩,
  ⟨3602825,3883709⟩,
  ⟨3602785,3883672⟩,
  ⟨3602745,3883636⟩,
  ⟨3602705,3883600⟩,
  ⟨3602665,3883564⟩,
  ⟨3602625,3883528⟩,
  ⟨3602585,3883492⟩,
  ⟨3602544,3883455⟩,
  ⟨3602504,3883419⟩,
  ⟨3602464,3883383⟩,
  ⟨3602424,3883347⟩,
  ⟨3602384,3883311⟩,
  ⟨3602344,3883274⟩,
  ⟨3602304,3883238⟩
]

theorem screenB577900Block13408_13440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13408 screenB577900Boundary13440 screenB577900Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13408 screenB577900Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13440_13472 : List CellEndpoint := [
  ⟨3602264,3883202⟩,
  ⟨3602224,3883166⟩,
  ⟨3602184,3883130⟩,
  ⟨3602144,3883094⟩,
  ⟨3602104,3883057⟩,
  ⟨3602064,3883021⟩,
  ⟨3602024,3882985⟩,
  ⟨3601984,3882949⟩,
  ⟨3601943,3882913⟩,
  ⟨3601903,3882877⟩,
  ⟨3601863,3882841⟩,
  ⟨3601823,3882804⟩,
  ⟨3601783,3882768⟩,
  ⟨3601743,3882732⟩,
  ⟨3601703,3882696⟩,
  ⟨3601663,3882660⟩,
  ⟨3601623,3882624⟩,
  ⟨3601583,3882588⟩,
  ⟨3601543,3882551⟩,
  ⟨3601503,3882515⟩,
  ⟨3601463,3882479⟩,
  ⟨3601423,3882443⟩,
  ⟨3601383,3882407⟩,
  ⟨3601343,3882371⟩,
  ⟨3601303,3882335⟩,
  ⟨3601263,3882299⟩,
  ⟨3601223,3882263⟩,
  ⟨3601183,3882226⟩,
  ⟨3601143,3882190⟩,
  ⟨3601103,3882154⟩,
  ⟨3601063,3882118⟩,
  ⟨3601023,3882082⟩
]

theorem screenB577900Block13440_13472 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13440 screenB577900Boundary13472 screenB577900Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13440 screenB577900Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13472_13504 : List CellEndpoint := [
  ⟨3600983,3882046⟩,
  ⟨3600943,3882010⟩,
  ⟨3600903,3881974⟩,
  ⟨3600863,3881938⟩,
  ⟨3600823,3881902⟩,
  ⟨3600783,3881866⟩,
  ⟨3600743,3881829⟩,
  ⟨3600703,3881793⟩,
  ⟨3600663,3881757⟩,
  ⟨3600623,3881721⟩,
  ⟨3600583,3881685⟩,
  ⟨3600543,3881649⟩,
  ⟨3600503,3881613⟩,
  ⟨3600463,3881577⟩,
  ⟨3600424,3881541⟩,
  ⟨3600384,3881505⟩,
  ⟨3600344,3881469⟩,
  ⟨3600304,3881433⟩,
  ⟨3600264,3881397⟩,
  ⟨3600224,3881361⟩,
  ⟨3600184,3881325⟩,
  ⟨3600144,3881289⟩,
  ⟨3600104,3881252⟩,
  ⟨3600064,3881216⟩,
  ⟨3600024,3881180⟩,
  ⟨3599984,3881144⟩,
  ⟨3599944,3881108⟩,
  ⟨3599904,3881072⟩,
  ⟨3599864,3881036⟩,
  ⟨3599824,3881000⟩,
  ⟨3599784,3880964⟩,
  ⟨3599745,3880928⟩
]

theorem screenB577900Block13472_13504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13472 screenB577900Boundary13504 screenB577900Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13472 screenB577900Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13504_13536 : List CellEndpoint := [
  ⟨3599705,3880892⟩,
  ⟨3599665,3880856⟩,
  ⟨3599625,3880820⟩,
  ⟨3599585,3880784⟩,
  ⟨3599545,3880748⟩,
  ⟨3599505,3880712⟩,
  ⟨3599465,3880676⟩,
  ⟨3599425,3880640⟩,
  ⟨3599385,3880604⟩,
  ⟨3599345,3880568⟩,
  ⟨3599306,3880532⟩,
  ⟨3599266,3880496⟩,
  ⟨3599226,3880460⟩,
  ⟨3599186,3880424⟩,
  ⟨3599146,3880388⟩,
  ⟨3599106,3880352⟩,
  ⟨3599066,3880316⟩,
  ⟨3599026,3880280⟩,
  ⟨3598986,3880244⟩,
  ⟨3598947,3880208⟩,
  ⟨3598907,3880172⟩,
  ⟨3598867,3880136⟩,
  ⟨3598827,3880100⟩,
  ⟨3598787,3880064⟩,
  ⟨3598747,3880029⟩,
  ⟨3598707,3879993⟩,
  ⟨3598668,3879957⟩,
  ⟨3598628,3879921⟩,
  ⟨3598588,3879885⟩,
  ⟨3598548,3879849⟩,
  ⟨3598508,3879813⟩,
  ⟨3598468,3879777⟩
]

theorem screenB577900Block13504_13536 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13504 screenB577900Boundary13536 screenB577900Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13504 screenB577900Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13536_13568 : List CellEndpoint := [
  ⟨3598428,3879741⟩,
  ⟨3598389,3879705⟩,
  ⟨3598349,3879669⟩,
  ⟨3598309,3879633⟩,
  ⟨3598269,3879597⟩,
  ⟨3598229,3879561⟩,
  ⟨3598189,3879525⟩,
  ⟨3598150,3879489⟩,
  ⟨3598110,3879453⟩,
  ⟨3598070,3879418⟩,
  ⟨3598030,3879382⟩,
  ⟨3597990,3879346⟩,
  ⟨3597951,3879310⟩,
  ⟨3597911,3879274⟩,
  ⟨3597871,3879238⟩,
  ⟨3597831,3879202⟩,
  ⟨3597791,3879166⟩,
  ⟨3597752,3879130⟩,
  ⟨3597712,3879094⟩,
  ⟨3597672,3879058⟩,
  ⟨3597632,3879023⟩,
  ⟨3597592,3878987⟩,
  ⟨3597553,3878951⟩,
  ⟨3597513,3878915⟩,
  ⟨3597473,3878879⟩,
  ⟨3597433,3878843⟩,
  ⟨3597393,3878807⟩,
  ⟨3597354,3878771⟩,
  ⟨3597314,3878736⟩,
  ⟨3597274,3878700⟩,
  ⟨3597234,3878664⟩,
  ⟨3597195,3878628⟩
]

theorem screenB577900Block13536_13568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13536 screenB577900Boundary13568 screenB577900Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13536 screenB577900Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13568_13600 : List CellEndpoint := [
  ⟨3597155,3878592⟩,
  ⟨3597115,3878556⟩,
  ⟨3597075,3878520⟩,
  ⟨3597035,3878484⟩,
  ⟨3596996,3878449⟩,
  ⟨3596956,3878413⟩,
  ⟨3596916,3878377⟩,
  ⟨3596876,3878341⟩,
  ⟨3596837,3878305⟩,
  ⟨3596797,3878269⟩,
  ⟨3596757,3878233⟩,
  ⟨3596717,3878198⟩,
  ⟨3596678,3878162⟩,
  ⟨3596638,3878126⟩,
  ⟨3596598,3878090⟩,
  ⟨3596558,3878054⟩,
  ⟨3596519,3878018⟩,
  ⟨3596479,3877983⟩,
  ⟨3596439,3877947⟩,
  ⟨3596400,3877911⟩,
  ⟨3596360,3877875⟩,
  ⟨3596320,3877839⟩,
  ⟨3596280,3877804⟩,
  ⟨3596241,3877768⟩,
  ⟨3596201,3877732⟩,
  ⟨3596161,3877696⟩,
  ⟨3596122,3877660⟩,
  ⟨3596082,3877625⟩,
  ⟨3596042,3877589⟩,
  ⟨3596002,3877553⟩,
  ⟨3595963,3877517⟩,
  ⟨3595923,3877481⟩
]

theorem screenB577900Block13568_13600 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13568 screenB577900Boundary13600 screenB577900Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13568 screenB577900Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13600_13632 : List CellEndpoint := [
  ⟨3595883,3877446⟩,
  ⟨3595844,3877410⟩,
  ⟨3595804,3877374⟩,
  ⟨3595764,3877338⟩,
  ⟨3595725,3877302⟩,
  ⟨3595685,3877267⟩,
  ⟨3595645,3877231⟩,
  ⟨3595606,3877195⟩,
  ⟨3595566,3877159⟩,
  ⟨3595526,3877124⟩,
  ⟨3595487,3877088⟩,
  ⟨3595447,3877052⟩,
  ⟨3595407,3877016⟩,
  ⟨3595368,3876980⟩,
  ⟨3595328,3876945⟩,
  ⟨3595288,3876909⟩,
  ⟨3595249,3876873⟩,
  ⟨3595209,3876837⟩,
  ⟨3595169,3876802⟩,
  ⟨3595130,3876766⟩,
  ⟨3595090,3876730⟩,
  ⟨3595050,3876694⟩,
  ⟨3595011,3876659⟩,
  ⟨3594971,3876623⟩,
  ⟨3594931,3876587⟩,
  ⟨3594892,3876552⟩,
  ⟨3594852,3876516⟩,
  ⟨3594812,3876480⟩,
  ⟨3594773,3876444⟩,
  ⟨3594733,3876409⟩,
  ⟨3594694,3876373⟩,
  ⟨3594654,3876337⟩
]

theorem screenB577900Block13600_13632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13600 screenB577900Boundary13632 screenB577900Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13600 screenB577900Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13632_13664 : List CellEndpoint := [
  ⟨3594614,3876301⟩,
  ⟨3594575,3876266⟩,
  ⟨3594535,3876230⟩,
  ⟨3594495,3876194⟩,
  ⟨3594456,3876159⟩,
  ⟨3594416,3876123⟩,
  ⟨3594377,3876087⟩,
  ⟨3594337,3876051⟩,
  ⟨3594297,3876016⟩,
  ⟨3594258,3875980⟩,
  ⟨3594218,3875944⟩,
  ⟨3594179,3875909⟩,
  ⟨3594139,3875873⟩,
  ⟨3594099,3875837⟩,
  ⟨3594060,3875802⟩,
  ⟨3594020,3875766⟩,
  ⟨3593981,3875730⟩,
  ⟨3593941,3875695⟩,
  ⟨3593901,3875659⟩,
  ⟨3593862,3875623⟩,
  ⟨3593822,3875588⟩,
  ⟨3593783,3875552⟩,
  ⟨3593743,3875516⟩,
  ⟨3593704,3875481⟩,
  ⟨3593664,3875445⟩,
  ⟨3593624,3875409⟩,
  ⟨3593585,3875374⟩,
  ⟨3593545,3875338⟩,
  ⟨3593506,3875302⟩,
  ⟨3593466,3875267⟩,
  ⟨3593427,3875231⟩,
  ⟨3593387,3875195⟩
]

theorem screenB577900Block13632_13664 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13632 screenB577900Boundary13664 screenB577900Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13632 screenB577900Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13664_13696 : List CellEndpoint := [
  ⟨3593348,3875160⟩,
  ⟨3593308,3875124⟩,
  ⟨3593268,3875088⟩,
  ⟨3593229,3875053⟩,
  ⟨3593189,3875017⟩,
  ⟨3593150,3874982⟩,
  ⟨3593110,3874946⟩,
  ⟨3593071,3874910⟩,
  ⟨3593031,3874875⟩,
  ⟨3592992,3874839⟩,
  ⟨3592952,3874803⟩,
  ⟨3592913,3874768⟩,
  ⟨3592873,3874732⟩,
  ⟨3592834,3874697⟩,
  ⟨3592794,3874661⟩,
  ⟨3592755,3874625⟩,
  ⟨3592715,3874590⟩,
  ⟨3592676,3874554⟩,
  ⟨3592636,3874519⟩,
  ⟨3592597,3874483⟩,
  ⟨3592557,3874447⟩,
  ⟨3592518,3874412⟩,
  ⟨3592478,3874376⟩,
  ⟨3592439,3874341⟩,
  ⟨3592399,3874305⟩,
  ⟨3592360,3874269⟩,
  ⟨3592320,3874234⟩,
  ⟨3592281,3874198⟩,
  ⟨3592241,3874163⟩,
  ⟨3592202,3874127⟩,
  ⟨3592162,3874092⟩,
  ⟨3592123,3874056⟩
]

theorem screenB577900Block13664_13696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13664 screenB577900Boundary13696 screenB577900Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13664 screenB577900Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13696_13728 : List CellEndpoint := [
  ⟨3592083,3874020⟩,
  ⟨3592044,3873985⟩,
  ⟨3592004,3873949⟩,
  ⟨3591965,3873914⟩,
  ⟨3591925,3873878⟩,
  ⟨3591886,3873843⟩,
  ⟨3591846,3873807⟩,
  ⟨3591807,3873771⟩,
  ⟨3591768,3873736⟩,
  ⟨3591728,3873700⟩,
  ⟨3591689,3873665⟩,
  ⟨3591649,3873629⟩,
  ⟨3591610,3873594⟩,
  ⟨3591570,3873558⟩,
  ⟨3591531,3873523⟩,
  ⟨3591491,3873487⟩,
  ⟨3591452,3873452⟩,
  ⟨3591413,3873416⟩,
  ⟨3591373,3873381⟩,
  ⟨3591334,3873345⟩,
  ⟨3591294,3873310⟩,
  ⟨3591255,3873274⟩,
  ⟨3591215,3873238⟩,
  ⟨3591176,3873203⟩,
  ⟨3591137,3873167⟩,
  ⟨3591097,3873132⟩,
  ⟨3591058,3873096⟩,
  ⟨3591018,3873061⟩,
  ⟨3590979,3873025⟩,
  ⟨3590939,3872990⟩,
  ⟨3590900,3872954⟩,
  ⟨3590861,3872919⟩
]

theorem screenB577900Block13696_13728 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13696 screenB577900Boundary13728 screenB577900Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13696 screenB577900Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13728_13760 : List CellEndpoint := [
  ⟨3590821,3872883⟩,
  ⟨3590782,3872848⟩,
  ⟨3590742,3872812⟩,
  ⟨3590703,3872777⟩,
  ⟨3590664,3872741⟩,
  ⟨3590624,3872706⟩,
  ⟨3590585,3872670⟩,
  ⟨3590545,3872635⟩,
  ⟨3590506,3872600⟩,
  ⟨3590467,3872564⟩,
  ⟨3590427,3872529⟩,
  ⟨3590388,3872493⟩,
  ⟨3590349,3872458⟩,
  ⟨3590309,3872422⟩,
  ⟨3590270,3872387⟩,
  ⟨3590230,3872351⟩,
  ⟨3590191,3872316⟩,
  ⟨3590152,3872280⟩,
  ⟨3590112,3872245⟩,
  ⟨3590073,3872209⟩,
  ⟨3590034,3872174⟩,
  ⟨3589994,3872139⟩,
  ⟨3589955,3872103⟩,
  ⟨3589916,3872068⟩,
  ⟨3589876,3872032⟩,
  ⟨3589837,3871997⟩,
  ⟨3589797,3871961⟩,
  ⟨3589758,3871926⟩,
  ⟨3589719,3871890⟩,
  ⟨3589679,3871855⟩,
  ⟨3589640,3871820⟩,
  ⟨3589601,3871784⟩
]

theorem screenB577900Block13728_13760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13728 screenB577900Boundary13760 screenB577900Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13728 screenB577900Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13760_13792 : List CellEndpoint := [
  ⟨3589561,3871749⟩,
  ⟨3589522,3871713⟩,
  ⟨3589483,3871678⟩,
  ⟨3589443,3871643⟩,
  ⟨3589404,3871607⟩,
  ⟨3589365,3871572⟩,
  ⟨3589325,3871536⟩,
  ⟨3589286,3871501⟩,
  ⟨3589247,3871465⟩,
  ⟨3589208,3871430⟩,
  ⟨3589168,3871395⟩,
  ⟨3589129,3871359⟩,
  ⟨3589090,3871324⟩,
  ⟨3589050,3871288⟩,
  ⟨3589011,3871253⟩,
  ⟨3588972,3871218⟩,
  ⟨3588932,3871182⟩,
  ⟨3588893,3871147⟩,
  ⟨3588854,3871112⟩,
  ⟨3588815,3871076⟩,
  ⟨3588775,3871041⟩,
  ⟨3588736,3871005⟩,
  ⟨3588697,3870970⟩,
  ⟨3588657,3870935⟩,
  ⟨3588618,3870899⟩,
  ⟨3588579,3870864⟩,
  ⟨3588540,3870829⟩,
  ⟨3588500,3870793⟩,
  ⟨3588461,3870758⟩,
  ⟨3588422,3870723⟩,
  ⟨3588382,3870687⟩,
  ⟨3588343,3870652⟩
]

theorem screenB577900Block13760_13792 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13760 screenB577900Boundary13792 screenB577900Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13760 screenB577900Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13792_13824 : List CellEndpoint := [
  ⟨3588304,3870616⟩,
  ⟨3588265,3870581⟩,
  ⟨3588225,3870546⟩,
  ⟨3588186,3870510⟩,
  ⟨3588147,3870475⟩,
  ⟨3588108,3870440⟩,
  ⟨3588068,3870404⟩,
  ⟨3588029,3870369⟩,
  ⟨3587990,3870334⟩,
  ⟨3587951,3870298⟩,
  ⟨3587911,3870263⟩,
  ⟨3587872,3870228⟩,
  ⟨3587833,3870192⟩,
  ⟨3587794,3870157⟩,
  ⟨3587754,3870122⟩,
  ⟨3587715,3870087⟩,
  ⟨3587676,3870051⟩,
  ⟨3587637,3870016⟩,
  ⟨3587598,3869981⟩,
  ⟨3587558,3869945⟩,
  ⟨3587519,3869910⟩,
  ⟨3587480,3869875⟩,
  ⟨3587441,3869839⟩,
  ⟨3587402,3869804⟩,
  ⟨3587362,3869769⟩,
  ⟨3587323,3869733⟩,
  ⟨3587284,3869698⟩,
  ⟨3587245,3869663⟩,
  ⟨3587205,3869628⟩,
  ⟨3587166,3869592⟩,
  ⟨3587127,3869557⟩,
  ⟨3587088,3869522⟩
]

theorem screenB577900Block13792_13824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13792 screenB577900Boundary13824 screenB577900Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13792 screenB577900Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13824_13856 : List CellEndpoint := [
  ⟨3587049,3869487⟩,
  ⟨3587010,3869451⟩,
  ⟨3586970,3869416⟩,
  ⟨3586931,3869381⟩,
  ⟨3586892,3869345⟩,
  ⟨3586853,3869310⟩,
  ⟨3586814,3869275⟩,
  ⟨3586774,3869240⟩,
  ⟨3586735,3869204⟩,
  ⟨3586696,3869169⟩,
  ⟨3586657,3869134⟩,
  ⟨3586618,3869099⟩,
  ⟨3586579,3869063⟩,
  ⟨3586539,3869028⟩,
  ⟨3586500,3868993⟩,
  ⟨3586461,3868958⟩,
  ⟨3586422,3868922⟩,
  ⟨3586383,3868887⟩,
  ⟨3586344,3868852⟩,
  ⟨3586305,3868817⟩,
  ⟨3586265,3868781⟩,
  ⟨3586226,3868746⟩,
  ⟨3586187,3868711⟩,
  ⟨3586148,3868676⟩,
  ⟨3586109,3868641⟩,
  ⟨3586070,3868605⟩,
  ⟨3586031,3868570⟩,
  ⟨3585992,3868535⟩,
  ⟨3585952,3868500⟩,
  ⟨3585913,3868464⟩,
  ⟨3585874,3868429⟩,
  ⟨3585835,3868394⟩
]

theorem screenB577900Block13824_13856 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13824 screenB577900Boundary13856 screenB577900Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13824 screenB577900Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13856_13888 : List CellEndpoint := [
  ⟨3585796,3868359⟩,
  ⟨3585757,3868324⟩,
  ⟨3585718,3868288⟩,
  ⟨3585679,3868253⟩,
  ⟨3585639,3868218⟩,
  ⟨3585600,3868183⟩,
  ⟨3585561,3868148⟩,
  ⟨3585522,3868112⟩,
  ⟨3585483,3868077⟩,
  ⟨3585444,3868042⟩,
  ⟨3585405,3868007⟩,
  ⟨3585366,3867972⟩,
  ⟨3585327,3867937⟩,
  ⟨3585288,3867901⟩,
  ⟨3585249,3867866⟩,
  ⟨3585209,3867831⟩,
  ⟨3585170,3867796⟩,
  ⟨3585131,3867761⟩,
  ⟨3585092,3867726⟩,
  ⟨3585053,3867690⟩,
  ⟨3585014,3867655⟩,
  ⟨3584975,3867620⟩,
  ⟨3584936,3867585⟩,
  ⟨3584897,3867550⟩,
  ⟨3584858,3867515⟩,
  ⟨3584819,3867479⟩,
  ⟨3584780,3867444⟩,
  ⟨3584741,3867409⟩,
  ⟨3584702,3867374⟩,
  ⟨3584663,3867339⟩,
  ⟨3584623,3867304⟩,
  ⟨3584584,3867269⟩
]

theorem screenB577900Block13856_13888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13856 screenB577900Boundary13888 screenB577900Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13856 screenB577900Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13888_13920 : List CellEndpoint := [
  ⟨3584545,3867234⟩,
  ⟨3584506,3867198⟩,
  ⟨3584467,3867163⟩,
  ⟨3584428,3867128⟩,
  ⟨3584389,3867093⟩,
  ⟨3584350,3867058⟩,
  ⟨3584311,3867023⟩,
  ⟨3584272,3866988⟩,
  ⟨3584233,3866953⟩,
  ⟨3584194,3866917⟩,
  ⟨3584155,3866882⟩,
  ⟨3584116,3866847⟩,
  ⟨3584077,3866812⟩,
  ⟨3584038,3866777⟩,
  ⟨3583999,3866742⟩,
  ⟨3583960,3866707⟩,
  ⟨3583921,3866672⟩,
  ⟨3583882,3866637⟩,
  ⟨3583843,3866602⟩,
  ⟨3583804,3866566⟩,
  ⟨3583765,3866531⟩,
  ⟨3583726,3866496⟩,
  ⟨3583687,3866461⟩,
  ⟨3583648,3866426⟩,
  ⟨3583609,3866391⟩,
  ⟨3583570,3866356⟩,
  ⟨3583531,3866321⟩,
  ⟨3583492,3866286⟩,
  ⟨3583453,3866251⟩,
  ⟨3583414,3866216⟩,
  ⟨3583375,3866181⟩,
  ⟨3583336,3866146⟩
]

theorem screenB577900Block13888_13920 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13888 screenB577900Boundary13920 screenB577900Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13888 screenB577900Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13920_13952 : List CellEndpoint := [
  ⟨3583297,3866110⟩,
  ⟨3583258,3866075⟩,
  ⟨3583219,3866040⟩,
  ⟨3583180,3866005⟩,
  ⟨3583141,3865970⟩,
  ⟨3583102,3865935⟩,
  ⟨3583063,3865900⟩,
  ⟨3583024,3865865⟩,
  ⟨3582985,3865830⟩,
  ⟨3582946,3865795⟩,
  ⟨3582907,3865760⟩,
  ⟨3582868,3865725⟩,
  ⟨3582829,3865690⟩,
  ⟨3582790,3865655⟩,
  ⟨3582751,3865620⟩,
  ⟨3582712,3865585⟩,
  ⟨3582673,3865550⟩,
  ⟨3582635,3865515⟩,
  ⟨3582596,3865480⟩,
  ⟨3582557,3865445⟩,
  ⟨3582518,3865410⟩,
  ⟨3582479,3865375⟩,
  ⟨3582440,3865340⟩,
  ⟨3582401,3865305⟩,
  ⟨3582362,3865270⟩,
  ⟨3582323,3865235⟩,
  ⟨3582284,3865200⟩,
  ⟨3582245,3865165⟩,
  ⟨3582206,3865130⟩,
  ⟨3582167,3865095⟩,
  ⟨3582128,3865060⟩,
  ⟨3582090,3865025⟩
]

theorem screenB577900Block13920_13952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13920 screenB577900Boundary13952 screenB577900Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13920 screenB577900Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13952_13984 : List CellEndpoint := [
  ⟨3582051,3864990⟩,
  ⟨3582012,3864955⟩,
  ⟨3581973,3864920⟩,
  ⟨3581934,3864885⟩,
  ⟨3581895,3864850⟩,
  ⟨3581856,3864815⟩,
  ⟨3581817,3864780⟩,
  ⟨3581778,3864745⟩,
  ⟨3581739,3864710⟩,
  ⟨3581701,3864675⟩,
  ⟨3581662,3864640⟩,
  ⟨3581623,3864605⟩,
  ⟨3581584,3864570⟩,
  ⟨3581545,3864535⟩,
  ⟨3581506,3864500⟩,
  ⟨3581467,3864465⟩,
  ⟨3581428,3864430⟩,
  ⟨3581390,3864395⟩,
  ⟨3581351,3864360⟩,
  ⟨3581312,3864325⟩,
  ⟨3581273,3864290⟩,
  ⟨3581234,3864255⟩,
  ⟨3581195,3864221⟩,
  ⟨3581156,3864186⟩,
  ⟨3581118,3864151⟩,
  ⟨3581079,3864116⟩,
  ⟨3581040,3864081⟩,
  ⟨3581001,3864046⟩,
  ⟨3580962,3864011⟩,
  ⟨3580923,3863976⟩,
  ⟨3580884,3863941⟩,
  ⟨3580846,3863906⟩
]

theorem screenB577900Block13952_13984 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13952 screenB577900Boundary13984 screenB577900Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13952 screenB577900Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13984_14016 : List CellEndpoint := [
  ⟨3580807,3863871⟩,
  ⟨3580768,3863836⟩,
  ⟨3580729,3863801⟩,
  ⟨3580690,3863766⟩,
  ⟨3580651,3863732⟩,
  ⟨3580613,3863697⟩,
  ⟨3580574,3863662⟩,
  ⟨3580535,3863627⟩,
  ⟨3580496,3863592⟩,
  ⟨3580457,3863557⟩,
  ⟨3580419,3863522⟩,
  ⟨3580380,3863487⟩,
  ⟨3580341,3863452⟩,
  ⟨3580302,3863417⟩,
  ⟨3580263,3863383⟩,
  ⟨3580224,3863348⟩,
  ⟨3580186,3863313⟩,
  ⟨3580147,3863278⟩,
  ⟨3580108,3863243⟩,
  ⟨3580069,3863208⟩,
  ⟨3580030,3863173⟩,
  ⟨3579992,3863138⟩,
  ⟨3579953,3863104⟩,
  ⟨3579914,3863069⟩,
  ⟨3579875,3863034⟩,
  ⟨3579837,3862999⟩,
  ⟨3579798,3862964⟩,
  ⟨3579759,3862929⟩,
  ⟨3579720,3862894⟩,
  ⟨3579681,3862860⟩,
  ⟨3579643,3862825⟩,
  ⟨3579604,3862790⟩
]

theorem screenB577900Block13984_14016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13984 screenB577900Boundary14016 screenB577900Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 13984 screenB577900Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14016_14048 : List CellEndpoint := [
  ⟨3579565,3862755⟩,
  ⟨3579526,3862720⟩,
  ⟨3579488,3862685⟩,
  ⟨3579449,3862650⟩,
  ⟨3579410,3862616⟩,
  ⟨3579371,3862581⟩,
  ⟨3579333,3862546⟩,
  ⟨3579294,3862511⟩,
  ⟨3579255,3862476⟩,
  ⟨3579216,3862441⟩,
  ⟨3579178,3862407⟩,
  ⟨3579139,3862372⟩,
  ⟨3579100,3862337⟩,
  ⟨3579061,3862302⟩,
  ⟨3579023,3862267⟩,
  ⟨3578984,3862233⟩,
  ⟨3578945,3862198⟩,
  ⟨3578906,3862163⟩,
  ⟨3578868,3862128⟩,
  ⟨3578829,3862093⟩,
  ⟨3578790,3862059⟩,
  ⟨3578752,3862024⟩,
  ⟨3578713,3861989⟩,
  ⟨3578674,3861954⟩,
  ⟨3578635,3861919⟩,
  ⟨3578597,3861885⟩,
  ⟨3578558,3861850⟩,
  ⟨3578519,3861815⟩,
  ⟨3578481,3861780⟩,
  ⟨3578442,3861745⟩,
  ⟨3578403,3861711⟩,
  ⟨3578365,3861676⟩
]

theorem screenB577900Block14016_14048 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14016 screenB577900Boundary14048 screenB577900Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14016 screenB577900Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14048_14080 : List CellEndpoint := [
  ⟨3578326,3861641⟩,
  ⟨3578287,3861606⟩,
  ⟨3578248,3861571⟩,
  ⟨3578210,3861537⟩,
  ⟨3578171,3861502⟩,
  ⟨3578132,3861467⟩,
  ⟨3578094,3861432⟩,
  ⟨3578055,3861398⟩,
  ⟨3578016,3861363⟩,
  ⟨3577978,3861328⟩,
  ⟨3577939,3861293⟩,
  ⟨3577900,3861259⟩,
  ⟨3577862,3861224⟩,
  ⟨3577823,3861189⟩,
  ⟨3577784,3861154⟩,
  ⟨3577746,3861120⟩,
  ⟨3577707,3861085⟩,
  ⟨3577668,3861050⟩,
  ⟨3577630,3861015⟩,
  ⟨3577591,3860981⟩,
  ⟨3577552,3860946⟩,
  ⟨3577514,3860911⟩,
  ⟨3577475,3860877⟩,
  ⟨3577436,3860842⟩,
  ⟨3577398,3860807⟩,
  ⟨3577359,3860772⟩,
  ⟨3577320,3860738⟩,
  ⟨3577282,3860703⟩,
  ⟨3577243,3860668⟩,
  ⟨3577204,3860633⟩,
  ⟨3577166,3860599⟩,
  ⟨3577127,3860564⟩
]

theorem screenB577900Block14048_14080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14048 screenB577900Boundary14080 screenB577900Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14048 screenB577900Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14080_14112 : List CellEndpoint := [
  ⟨3577088,3860529⟩,
  ⟨3577050,3860495⟩,
  ⟨3577011,3860460⟩,
  ⟨3576973,3860425⟩,
  ⟨3576934,3860391⟩,
  ⟨3576895,3860356⟩,
  ⟨3576857,3860321⟩,
  ⟨3576818,3860286⟩,
  ⟨3576779,3860252⟩,
  ⟨3576741,3860217⟩,
  ⟨3576702,3860182⟩,
  ⟨3576664,3860148⟩,
  ⟨3576625,3860113⟩,
  ⟨3576586,3860078⟩,
  ⟨3576548,3860044⟩,
  ⟨3576509,3860009⟩,
  ⟨3576471,3859974⟩,
  ⟨3576432,3859940⟩,
  ⟨3576393,3859905⟩,
  ⟨3576355,3859870⟩,
  ⟨3576316,3859836⟩,
  ⟨3576278,3859801⟩,
  ⟨3576239,3859766⟩,
  ⟨3576201,3859732⟩,
  ⟨3576162,3859697⟩,
  ⟨3576123,3859662⟩,
  ⟨3576085,3859628⟩,
  ⟨3576046,3859593⟩,
  ⟨3576008,3859558⟩,
  ⟨3575969,3859524⟩,
  ⟨3575931,3859489⟩,
  ⟨3575892,3859454⟩
]

theorem screenB577900Block14080_14112 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14080 screenB577900Boundary14112 screenB577900Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14080 screenB577900Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14112_14144 : List CellEndpoint := [
  ⟨3575853,3859420⟩,
  ⟨3575815,3859385⟩,
  ⟨3575776,3859351⟩,
  ⟨3575738,3859316⟩,
  ⟨3575699,3859281⟩,
  ⟨3575661,3859247⟩,
  ⟨3575622,3859212⟩,
  ⟨3575583,3859177⟩,
  ⟨3575545,3859143⟩,
  ⟨3575506,3859108⟩,
  ⟨3575468,3859074⟩,
  ⟨3575429,3859039⟩,
  ⟨3575391,3859004⟩,
  ⟨3575352,3858970⟩,
  ⟨3575314,3858935⟩,
  ⟨3575275,3858901⟩,
  ⟨3575237,3858866⟩,
  ⟨3575198,3858831⟩,
  ⟨3575160,3858797⟩,
  ⟨3575121,3858762⟩,
  ⟨3575083,3858728⟩,
  ⟨3575044,3858693⟩,
  ⟨3575006,3858658⟩,
  ⟨3574967,3858624⟩,
  ⟨3574928,3858589⟩,
  ⟨3574890,3858555⟩,
  ⟨3574851,3858520⟩,
  ⟨3574813,3858485⟩,
  ⟨3574774,3858451⟩,
  ⟨3574736,3858416⟩,
  ⟨3574697,3858382⟩,
  ⟨3574659,3858347⟩
]

theorem screenB577900Block14112_14144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14112 screenB577900Boundary14144 screenB577900Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14112 screenB577900Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14144_14176 : List CellEndpoint := [
  ⟨3574620,3858313⟩,
  ⟨3574582,3858278⟩,
  ⟨3574544,3858243⟩,
  ⟨3574505,3858209⟩,
  ⟨3574467,3858174⟩,
  ⟨3574428,3858140⟩,
  ⟨3574390,3858105⟩,
  ⟨3574351,3858071⟩,
  ⟨3574313,3858036⟩,
  ⟨3574274,3858002⟩,
  ⟨3574236,3857967⟩,
  ⟨3574197,3857933⟩,
  ⟨3574159,3857898⟩,
  ⟨3574120,3857863⟩,
  ⟨3574082,3857829⟩,
  ⟨3574043,3857794⟩,
  ⟨3574005,3857760⟩,
  ⟨3573966,3857725⟩,
  ⟨3573928,3857691⟩,
  ⟨3573890,3857656⟩,
  ⟨3573851,3857622⟩,
  ⟨3573813,3857587⟩,
  ⟨3573774,3857553⟩,
  ⟨3573736,3857518⟩,
  ⟨3573697,3857484⟩,
  ⟨3573659,3857449⟩,
  ⟨3573620,3857415⟩,
  ⟨3573582,3857380⟩,
  ⟨3573544,3857346⟩,
  ⟨3573505,3857311⟩,
  ⟨3573467,3857277⟩,
  ⟨3573428,3857242⟩
]

theorem screenB577900Block14144_14176 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14144 screenB577900Boundary14176 screenB577900Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14144 screenB577900Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14176_14208 : List CellEndpoint := [
  ⟨3573390,3857208⟩,
  ⟨3573351,3857173⟩,
  ⟨3573313,3857139⟩,
  ⟨3573275,3857104⟩,
  ⟨3573236,3857070⟩,
  ⟨3573198,3857035⟩,
  ⟨3573159,3857001⟩,
  ⟨3573121,3856966⟩,
  ⟨3573083,3856932⟩,
  ⟨3573044,3856897⟩,
  ⟨3573006,3856863⟩,
  ⟨3572967,3856828⟩,
  ⟨3572929,3856794⟩,
  ⟨3572891,3856759⟩,
  ⟨3572852,3856725⟩,
  ⟨3572814,3856690⟩,
  ⟨3572775,3856656⟩,
  ⟨3572737,3856621⟩,
  ⟨3572699,3856587⟩,
  ⟨3572660,3856553⟩,
  ⟨3572622,3856518⟩,
  ⟨3572583,3856484⟩,
  ⟨3572545,3856449⟩,
  ⟨3572507,3856415⟩,
  ⟨3572468,3856380⟩,
  ⟨3572430,3856346⟩,
  ⟨3572392,3856311⟩,
  ⟨3572353,3856277⟩,
  ⟨3572315,3856242⟩,
  ⟨3572277,3856208⟩,
  ⟨3572238,3856174⟩,
  ⟨3572200,3856139⟩
]

theorem screenB577900Block14176_14208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14176 screenB577900Boundary14208 screenB577900Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14176 screenB577900Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14208_14240 : List CellEndpoint := [
  ⟨3572161,3856105⟩,
  ⟨3572123,3856070⟩,
  ⟨3572085,3856036⟩,
  ⟨3572046,3856001⟩,
  ⟨3572008,3855967⟩,
  ⟨3571970,3855933⟩,
  ⟨3571931,3855898⟩,
  ⟨3571893,3855864⟩,
  ⟨3571855,3855829⟩,
  ⟨3571816,3855795⟩,
  ⟨3571778,3855761⟩,
  ⟨3571740,3855726⟩,
  ⟨3571701,3855692⟩,
  ⟨3571663,3855657⟩,
  ⟨3571625,3855623⟩,
  ⟨3571586,3855589⟩,
  ⟨3571548,3855554⟩,
  ⟨3571510,3855520⟩,
  ⟨3571471,3855485⟩,
  ⟨3571433,3855451⟩,
  ⟨3571395,3855417⟩,
  ⟨3571356,3855382⟩,
  ⟨3571318,3855348⟩,
  ⟨3571280,3855313⟩,
  ⟨3571241,3855279⟩,
  ⟨3571203,3855245⟩,
  ⟨3571165,3855210⟩,
  ⟨3571126,3855176⟩,
  ⟨3571088,3855142⟩,
  ⟨3571050,3855107⟩,
  ⟨3571012,3855073⟩,
  ⟨3570973,3855039⟩
]

theorem screenB577900Block14208_14240 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14208 screenB577900Boundary14240 screenB577900Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14208 screenB577900Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14240_14272 : List CellEndpoint := [
  ⟨3570935,3855004⟩,
  ⟨3570897,3854970⟩,
  ⟨3570858,3854935⟩,
  ⟨3570820,3854901⟩,
  ⟨3570782,3854867⟩,
  ⟨3570744,3854832⟩,
  ⟨3570705,3854798⟩,
  ⟨3570667,3854764⟩,
  ⟨3570629,3854729⟩,
  ⟨3570590,3854695⟩,
  ⟨3570552,3854661⟩,
  ⟨3570514,3854626⟩,
  ⟨3570476,3854592⟩,
  ⟨3570437,3854558⟩,
  ⟨3570399,3854523⟩,
  ⟨3570361,3854489⟩,
  ⟨3570323,3854455⟩,
  ⟨3570284,3854420⟩,
  ⟨3570246,3854386⟩,
  ⟨3570208,3854352⟩,
  ⟨3570170,3854317⟩,
  ⟨3570131,3854283⟩,
  ⟨3570093,3854249⟩,
  ⟨3570055,3854214⟩,
  ⟨3570017,3854180⟩,
  ⟨3569978,3854146⟩,
  ⟨3569940,3854111⟩,
  ⟨3569902,3854077⟩,
  ⟨3569864,3854043⟩,
  ⟨3569825,3854009⟩,
  ⟨3569787,3853974⟩,
  ⟨3569749,3853940⟩
]

theorem screenB577900Block14240_14272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14240 screenB577900Boundary14272 screenB577900Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14240 screenB577900Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14272_14304 : List CellEndpoint := [
  ⟨3569711,3853906⟩,
  ⟨3569673,3853871⟩,
  ⟨3569634,3853837⟩,
  ⟨3569596,3853803⟩,
  ⟨3569558,3853769⟩,
  ⟨3569520,3853734⟩,
  ⟨3569481,3853700⟩,
  ⟨3569443,3853666⟩,
  ⟨3569405,3853631⟩,
  ⟨3569367,3853597⟩,
  ⟨3569329,3853563⟩,
  ⟨3569290,3853529⟩,
  ⟨3569252,3853494⟩,
  ⟨3569214,3853460⟩,
  ⟨3569176,3853426⟩,
  ⟨3569138,3853392⟩,
  ⟨3569099,3853357⟩,
  ⟨3569061,3853323⟩,
  ⟨3569023,3853289⟩,
  ⟨3568985,3853255⟩,
  ⟨3568947,3853220⟩,
  ⟨3568909,3853186⟩,
  ⟨3568870,3853152⟩,
  ⟨3568832,3853118⟩,
  ⟨3568794,3853083⟩,
  ⟨3568756,3853049⟩,
  ⟨3568718,3853015⟩,
  ⟨3568679,3852981⟩,
  ⟨3568641,3852946⟩,
  ⟨3568603,3852912⟩,
  ⟨3568565,3852878⟩,
  ⟨3568527,3852844⟩
]

theorem screenB577900Block14272_14304 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14272 screenB577900Boundary14304 screenB577900Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14272 screenB577900Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows14304_14336 : List CellEndpoint := [
  ⟨3568489,3852809⟩,
  ⟨3568451,3852775⟩,
  ⟨3568412,3852741⟩,
  ⟨3568374,3852707⟩,
  ⟨3568336,3852673⟩,
  ⟨3568298,3852638⟩,
  ⟨3568260,3852604⟩,
  ⟨3568222,3852570⟩,
  ⟨3568184,3852536⟩,
  ⟨3568145,3852502⟩,
  ⟨3568107,3852467⟩,
  ⟨3568069,3852433⟩,
  ⟨3568031,3852399⟩,
  ⟨3567993,3852365⟩,
  ⟨3567955,3852331⟩,
  ⟨3567917,3852296⟩,
  ⟨3567879,3852262⟩,
  ⟨3567840,3852228⟩,
  ⟨3567802,3852194⟩,
  ⟨3567764,3852160⟩,
  ⟨3567726,3852125⟩,
  ⟨3567688,3852091⟩,
  ⟨3567650,3852057⟩,
  ⟨3567612,3852023⟩,
  ⟨3567574,3851989⟩,
  ⟨3567536,3851955⟩,
  ⟨3567497,3851920⟩,
  ⟨3567459,3851886⟩,
  ⟨3567421,3851852⟩,
  ⟨3567383,3851818⟩,
  ⟨3567345,3851784⟩,
  ⟨3567307,3851750⟩
]

theorem screenB577900Block14304_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14304 screenB577900Boundary14336 screenB577900Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 14304 screenB577900Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows13312_13376 : List CellEndpoint := screenB577900Rows13312_13344++screenB577900Rows13344_13376
theorem screenB577900Block13312_13376 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary13376 screenB577900Rows13312_13376 :=
  screenB577900Block13312_13344.append screenB577900Block13344_13376

def screenB577900Rows13376_13440 : List CellEndpoint := screenB577900Rows13376_13408++screenB577900Rows13408_13440
theorem screenB577900Block13376_13440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13376 screenB577900Boundary13440 screenB577900Rows13376_13440 :=
  screenB577900Block13376_13408.append screenB577900Block13408_13440

def screenB577900Rows13312_13440 : List CellEndpoint := screenB577900Rows13312_13376++screenB577900Rows13376_13440
theorem screenB577900Block13312_13440 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary13440 screenB577900Rows13312_13440 :=
  screenB577900Block13312_13376.append screenB577900Block13376_13440

def screenB577900Rows13440_13504 : List CellEndpoint := screenB577900Rows13440_13472++screenB577900Rows13472_13504
theorem screenB577900Block13440_13504 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13440 screenB577900Boundary13504 screenB577900Rows13440_13504 :=
  screenB577900Block13440_13472.append screenB577900Block13472_13504

def screenB577900Rows13504_13568 : List CellEndpoint := screenB577900Rows13504_13536++screenB577900Rows13536_13568
theorem screenB577900Block13504_13568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13504 screenB577900Boundary13568 screenB577900Rows13504_13568 :=
  screenB577900Block13504_13536.append screenB577900Block13536_13568

def screenB577900Rows13440_13568 : List CellEndpoint := screenB577900Rows13440_13504++screenB577900Rows13504_13568
theorem screenB577900Block13440_13568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13440 screenB577900Boundary13568 screenB577900Rows13440_13568 :=
  screenB577900Block13440_13504.append screenB577900Block13504_13568

def screenB577900Rows13312_13568 : List CellEndpoint := screenB577900Rows13312_13440++screenB577900Rows13440_13568
theorem screenB577900Block13312_13568 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary13568 screenB577900Rows13312_13568 :=
  screenB577900Block13312_13440.append screenB577900Block13440_13568

def screenB577900Rows13568_13632 : List CellEndpoint := screenB577900Rows13568_13600++screenB577900Rows13600_13632
theorem screenB577900Block13568_13632 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13568 screenB577900Boundary13632 screenB577900Rows13568_13632 :=
  screenB577900Block13568_13600.append screenB577900Block13600_13632

def screenB577900Rows13632_13696 : List CellEndpoint := screenB577900Rows13632_13664++screenB577900Rows13664_13696
theorem screenB577900Block13632_13696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13632 screenB577900Boundary13696 screenB577900Rows13632_13696 :=
  screenB577900Block13632_13664.append screenB577900Block13664_13696

def screenB577900Rows13568_13696 : List CellEndpoint := screenB577900Rows13568_13632++screenB577900Rows13632_13696
theorem screenB577900Block13568_13696 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13568 screenB577900Boundary13696 screenB577900Rows13568_13696 :=
  screenB577900Block13568_13632.append screenB577900Block13632_13696

def screenB577900Rows13696_13760 : List CellEndpoint := screenB577900Rows13696_13728++screenB577900Rows13728_13760
theorem screenB577900Block13696_13760 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13696 screenB577900Boundary13760 screenB577900Rows13696_13760 :=
  screenB577900Block13696_13728.append screenB577900Block13728_13760

def screenB577900Rows13760_13824 : List CellEndpoint := screenB577900Rows13760_13792++screenB577900Rows13792_13824
theorem screenB577900Block13760_13824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13760 screenB577900Boundary13824 screenB577900Rows13760_13824 :=
  screenB577900Block13760_13792.append screenB577900Block13792_13824

def screenB577900Rows13696_13824 : List CellEndpoint := screenB577900Rows13696_13760++screenB577900Rows13760_13824
theorem screenB577900Block13696_13824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13696 screenB577900Boundary13824 screenB577900Rows13696_13824 :=
  screenB577900Block13696_13760.append screenB577900Block13760_13824

def screenB577900Rows13568_13824 : List CellEndpoint := screenB577900Rows13568_13696++screenB577900Rows13696_13824
theorem screenB577900Block13568_13824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13568 screenB577900Boundary13824 screenB577900Rows13568_13824 :=
  screenB577900Block13568_13696.append screenB577900Block13696_13824

def screenB577900Rows13312_13824 : List CellEndpoint := screenB577900Rows13312_13568++screenB577900Rows13568_13824
theorem screenB577900Block13312_13824 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary13824 screenB577900Rows13312_13824 :=
  screenB577900Block13312_13568.append screenB577900Block13568_13824

def screenB577900Rows13824_13888 : List CellEndpoint := screenB577900Rows13824_13856++screenB577900Rows13856_13888
theorem screenB577900Block13824_13888 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13824 screenB577900Boundary13888 screenB577900Rows13824_13888 :=
  screenB577900Block13824_13856.append screenB577900Block13856_13888

def screenB577900Rows13888_13952 : List CellEndpoint := screenB577900Rows13888_13920++screenB577900Rows13920_13952
theorem screenB577900Block13888_13952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13888 screenB577900Boundary13952 screenB577900Rows13888_13952 :=
  screenB577900Block13888_13920.append screenB577900Block13920_13952

def screenB577900Rows13824_13952 : List CellEndpoint := screenB577900Rows13824_13888++screenB577900Rows13888_13952
theorem screenB577900Block13824_13952 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13824 screenB577900Boundary13952 screenB577900Rows13824_13952 :=
  screenB577900Block13824_13888.append screenB577900Block13888_13952

def screenB577900Rows13952_14016 : List CellEndpoint := screenB577900Rows13952_13984++screenB577900Rows13984_14016
theorem screenB577900Block13952_14016 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13952 screenB577900Boundary14016 screenB577900Rows13952_14016 :=
  screenB577900Block13952_13984.append screenB577900Block13984_14016

def screenB577900Rows14016_14080 : List CellEndpoint := screenB577900Rows14016_14048++screenB577900Rows14048_14080
theorem screenB577900Block14016_14080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14016 screenB577900Boundary14080 screenB577900Rows14016_14080 :=
  screenB577900Block14016_14048.append screenB577900Block14048_14080

def screenB577900Rows13952_14080 : List CellEndpoint := screenB577900Rows13952_14016++screenB577900Rows14016_14080
theorem screenB577900Block13952_14080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13952 screenB577900Boundary14080 screenB577900Rows13952_14080 :=
  screenB577900Block13952_14016.append screenB577900Block14016_14080

def screenB577900Rows13824_14080 : List CellEndpoint := screenB577900Rows13824_13952++screenB577900Rows13952_14080
theorem screenB577900Block13824_14080 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13824 screenB577900Boundary14080 screenB577900Rows13824_14080 :=
  screenB577900Block13824_13952.append screenB577900Block13952_14080

def screenB577900Rows14080_14144 : List CellEndpoint := screenB577900Rows14080_14112++screenB577900Rows14112_14144
theorem screenB577900Block14080_14144 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14080 screenB577900Boundary14144 screenB577900Rows14080_14144 :=
  screenB577900Block14080_14112.append screenB577900Block14112_14144

def screenB577900Rows14144_14208 : List CellEndpoint := screenB577900Rows14144_14176++screenB577900Rows14176_14208
theorem screenB577900Block14144_14208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14144 screenB577900Boundary14208 screenB577900Rows14144_14208 :=
  screenB577900Block14144_14176.append screenB577900Block14176_14208

def screenB577900Rows14080_14208 : List CellEndpoint := screenB577900Rows14080_14144++screenB577900Rows14144_14208
theorem screenB577900Block14080_14208 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14080 screenB577900Boundary14208 screenB577900Rows14080_14208 :=
  screenB577900Block14080_14144.append screenB577900Block14144_14208

def screenB577900Rows14208_14272 : List CellEndpoint := screenB577900Rows14208_14240++screenB577900Rows14240_14272
theorem screenB577900Block14208_14272 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14208 screenB577900Boundary14272 screenB577900Rows14208_14272 :=
  screenB577900Block14208_14240.append screenB577900Block14240_14272

def screenB577900Rows14272_14336 : List CellEndpoint := screenB577900Rows14272_14304++screenB577900Rows14304_14336
theorem screenB577900Block14272_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14272 screenB577900Boundary14336 screenB577900Rows14272_14336 :=
  screenB577900Block14272_14304.append screenB577900Block14304_14336

def screenB577900Rows14208_14336 : List CellEndpoint := screenB577900Rows14208_14272++screenB577900Rows14272_14336
theorem screenB577900Block14208_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14208 screenB577900Boundary14336 screenB577900Rows14208_14336 :=
  screenB577900Block14208_14272.append screenB577900Block14272_14336

def screenB577900Rows14080_14336 : List CellEndpoint := screenB577900Rows14080_14208++screenB577900Rows14208_14336
theorem screenB577900Block14080_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary14080 screenB577900Boundary14336 screenB577900Rows14080_14336 :=
  screenB577900Block14080_14208.append screenB577900Block14208_14336

def screenB577900Rows13824_14336 : List CellEndpoint := screenB577900Rows13824_14080++screenB577900Rows14080_14336
theorem screenB577900Block13824_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13824 screenB577900Boundary14336 screenB577900Rows13824_14336 :=
  screenB577900Block13824_14080.append screenB577900Block14080_14336

def screenB577900Rows13312_14336 : List CellEndpoint := screenB577900Rows13312_13824++screenB577900Rows13824_14336
theorem screenB577900Block13312_14336 : GridCertificateBlock screenB577900Parameters screenB577900Boundary13312 screenB577900Boundary14336 screenB577900Rows13312_14336 :=
  screenB577900Block13312_13824.append screenB577900Block13824_14336

end V8.RealModel.ScreenGrid
