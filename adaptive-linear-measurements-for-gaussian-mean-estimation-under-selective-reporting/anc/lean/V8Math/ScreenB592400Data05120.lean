import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows05120_05152 : List CellEndpoint := [
  ⟨4086511,4334778⟩,
  ⟨4086420,4334692⟩,
  ⟨4086330,4334607⟩,
  ⟨4086239,4334521⟩,
  ⟨4086149,4334435⟩,
  ⟨4086058,4334349⟩,
  ⟨4085967,4334263⟩,
  ⟨4085877,4334177⟩,
  ⟨4085786,4334091⟩,
  ⟨4085696,4334006⟩,
  ⟨4085605,4333920⟩,
  ⟨4085515,4333834⟩,
  ⟨4085424,4333748⟩,
  ⟨4085334,4333663⟩,
  ⟨4085243,4333577⟩,
  ⟨4085153,4333491⟩,
  ⟨4085063,4333405⟩,
  ⟨4084972,4333320⟩,
  ⟨4084882,4333234⟩,
  ⟨4084791,4333148⟩,
  ⟨4084701,4333063⟩,
  ⟨4084611,4332977⟩,
  ⟨4084520,4332892⟩,
  ⟨4084430,4332806⟩,
  ⟨4084340,4332720⟩,
  ⟨4084249,4332635⟩,
  ⟨4084159,4332549⟩,
  ⟨4084069,4332464⟩,
  ⟨4083979,4332378⟩,
  ⟨4083889,4332293⟩,
  ⟨4083798,4332207⟩,
  ⟨4083708,4332122⟩
]

theorem screenB592400Block05120_05152 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary05152 screenB592400Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5120 screenB592400Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05152_05184 : List CellEndpoint := [
  ⟨4083618,4332036⟩,
  ⟨4083528,4331951⟩,
  ⟨4083438,4331865⟩,
  ⟨4083348,4331780⟩,
  ⟨4083257,4331695⟩,
  ⟨4083167,4331609⟩,
  ⟨4083077,4331524⟩,
  ⟨4082987,4331439⟩,
  ⟨4082897,4331353⟩,
  ⟨4082807,4331268⟩,
  ⟨4082717,4331183⟩,
  ⟨4082627,4331097⟩,
  ⟨4082537,4331012⟩,
  ⟨4082447,4330927⟩,
  ⟨4082357,4330841⟩,
  ⟨4082267,4330756⟩,
  ⟨4082177,4330671⟩,
  ⟨4082088,4330586⟩,
  ⟨4081998,4330501⟩,
  ⟨4081908,4330415⟩,
  ⟨4081818,4330330⟩,
  ⟨4081728,4330245⟩,
  ⟨4081638,4330160⟩,
  ⟨4081548,4330075⟩,
  ⟨4081459,4329990⟩,
  ⟨4081369,4329905⟩,
  ⟨4081279,4329820⟩,
  ⟨4081189,4329735⟩,
  ⟨4081100,4329650⟩,
  ⟨4081010,4329565⟩,
  ⟨4080920,4329480⟩,
  ⟨4080831,4329395⟩
]

theorem screenB592400Block05152_05184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05152 screenB592400Boundary05184 screenB592400Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5152 screenB592400Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05184_05216 : List CellEndpoint := [
  ⟨4080741,4329310⟩,
  ⟨4080651,4329225⟩,
  ⟨4080562,4329140⟩,
  ⟨4080472,4329055⟩,
  ⟨4080382,4328970⟩,
  ⟨4080293,4328885⟩,
  ⟨4080203,4328800⟩,
  ⟨4080114,4328715⟩,
  ⟨4080024,4328630⟩,
  ⟨4079935,4328545⟩,
  ⟨4079845,4328461⟩,
  ⟨4079756,4328376⟩,
  ⟨4079666,4328291⟩,
  ⟨4079577,4328206⟩,
  ⟨4079487,4328121⟩,
  ⟨4079398,4328037⟩,
  ⟨4079308,4327952⟩,
  ⟨4079219,4327867⟩,
  ⟨4079130,4327783⟩,
  ⟨4079040,4327698⟩,
  ⟨4078951,4327613⟩,
  ⟨4078861,4327529⟩,
  ⟨4078772,4327444⟩,
  ⟨4078683,4327359⟩,
  ⟨4078593,4327275⟩,
  ⟨4078504,4327190⟩,
  ⟨4078415,4327105⟩,
  ⟨4078326,4327021⟩,
  ⟨4078236,4326936⟩,
  ⟨4078147,4326852⟩,
  ⟨4078058,4326767⟩,
  ⟨4077969,4326683⟩
]

theorem screenB592400Block05184_05216 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05184 screenB592400Boundary05216 screenB592400Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5184 screenB592400Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05216_05248 : List CellEndpoint := [
  ⟨4077880,4326598⟩,
  ⟨4077790,4326514⟩,
  ⟨4077701,4326429⟩,
  ⟨4077612,4326345⟩,
  ⟨4077523,4326260⟩,
  ⟨4077434,4326176⟩,
  ⟨4077345,4326091⟩,
  ⟨4077256,4326007⟩,
  ⟨4077167,4325923⟩,
  ⟨4077078,4325838⟩,
  ⟨4076989,4325754⟩,
  ⟨4076900,4325670⟩,
  ⟨4076811,4325585⟩,
  ⟨4076722,4325501⟩,
  ⟨4076633,4325417⟩,
  ⟨4076544,4325332⟩,
  ⟨4076455,4325248⟩,
  ⟨4076366,4325164⟩,
  ⟨4076277,4325080⟩,
  ⟨4076188,4324995⟩,
  ⟨4076099,4324911⟩,
  ⟨4076010,4324827⟩,
  ⟨4075922,4324743⟩,
  ⟨4075833,4324659⟩,
  ⟨4075744,4324574⟩,
  ⟨4075655,4324490⟩,
  ⟨4075566,4324406⟩,
  ⟨4075478,4324322⟩,
  ⟨4075389,4324238⟩,
  ⟨4075300,4324154⟩,
  ⟨4075211,4324070⟩,
  ⟨4075123,4323986⟩
]

theorem screenB592400Block05216_05248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05216 screenB592400Boundary05248 screenB592400Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5216 screenB592400Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05248_05280 : List CellEndpoint := [
  ⟨4075034,4323902⟩,
  ⟨4074945,4323818⟩,
  ⟨4074857,4323734⟩,
  ⟨4074768,4323650⟩,
  ⟨4074679,4323566⟩,
  ⟨4074591,4323482⟩,
  ⟨4074502,4323398⟩,
  ⟨4074414,4323314⟩,
  ⟨4074325,4323230⟩,
  ⟨4074237,4323146⟩,
  ⟨4074148,4323062⟩,
  ⟨4074060,4322978⟩,
  ⟨4073971,4322894⟩,
  ⟨4073883,4322811⟩,
  ⟨4073794,4322727⟩,
  ⟨4073706,4322643⟩,
  ⟨4073617,4322559⟩,
  ⟨4073529,4322475⟩,
  ⟨4073440,4322392⟩,
  ⟨4073352,4322308⟩,
  ⟨4073264,4322224⟩,
  ⟨4073175,4322140⟩,
  ⟨4073087,4322057⟩,
  ⟨4072998,4321973⟩,
  ⟨4072910,4321889⟩,
  ⟨4072822,4321806⟩,
  ⟨4072734,4321722⟩,
  ⟨4072645,4321638⟩,
  ⟨4072557,4321555⟩,
  ⟨4072469,4321471⟩,
  ⟨4072380,4321387⟩,
  ⟨4072292,4321304⟩
]

theorem screenB592400Block05248_05280 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05248 screenB592400Boundary05280 screenB592400Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5248 screenB592400Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05280_05312 : List CellEndpoint := [
  ⟨4072204,4321220⟩,
  ⟨4072116,4321137⟩,
  ⟨4072028,4321053⟩,
  ⟨4071940,4320970⟩,
  ⟨4071851,4320886⟩,
  ⟨4071763,4320803⟩,
  ⟨4071675,4320719⟩,
  ⟨4071587,4320636⟩,
  ⟨4071499,4320552⟩,
  ⟨4071411,4320469⟩,
  ⟨4071323,4320385⟩,
  ⟨4071235,4320302⟩,
  ⟨4071147,4320218⟩,
  ⟨4071059,4320135⟩,
  ⟨4070971,4320052⟩,
  ⟨4070883,4319968⟩,
  ⟨4070795,4319885⟩,
  ⟨4070707,4319802⟩,
  ⟨4070619,4319718⟩,
  ⟨4070531,4319635⟩,
  ⟨4070443,4319552⟩,
  ⟨4070355,4319468⟩,
  ⟨4070267,4319385⟩,
  ⟨4070179,4319302⟩,
  ⟨4070092,4319219⟩,
  ⟨4070004,4319135⟩,
  ⟨4069916,4319052⟩,
  ⟨4069828,4318969⟩,
  ⟨4069740,4318886⟩,
  ⟨4069653,4318803⟩,
  ⟨4069565,4318720⟩,
  ⟨4069477,4318636⟩
]

theorem screenB592400Block05280_05312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05280 screenB592400Boundary05312 screenB592400Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5280 screenB592400Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05312_05344 : List CellEndpoint := [
  ⟨4069389,4318553⟩,
  ⟨4069302,4318470⟩,
  ⟨4069214,4318387⟩,
  ⟨4069126,4318304⟩,
  ⟨4069038,4318221⟩,
  ⟨4068951,4318138⟩,
  ⟨4068863,4318055⟩,
  ⟨4068776,4317972⟩,
  ⟨4068688,4317889⟩,
  ⟨4068600,4317806⟩,
  ⟨4068513,4317723⟩,
  ⟨4068425,4317640⟩,
  ⟨4068338,4317557⟩,
  ⟨4068250,4317474⟩,
  ⟨4068163,4317391⟩,
  ⟨4068075,4317308⟩,
  ⟨4067988,4317225⟩,
  ⟨4067900,4317143⟩,
  ⟨4067813,4317060⟩,
  ⟨4067725,4316977⟩,
  ⟨4067638,4316894⟩,
  ⟨4067550,4316811⟩,
  ⟨4067463,4316728⟩,
  ⟨4067376,4316646⟩,
  ⟨4067288,4316563⟩,
  ⟨4067201,4316480⟩,
  ⟨4067113,4316397⟩,
  ⟨4067026,4316315⟩,
  ⟨4066939,4316232⟩,
  ⟨4066851,4316149⟩,
  ⟨4066764,4316066⟩,
  ⟨4066677,4315984⟩
]

theorem screenB592400Block05312_05344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05312 screenB592400Boundary05344 screenB592400Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5312 screenB592400Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05344_05376 : List CellEndpoint := [
  ⟨4066590,4315901⟩,
  ⟨4066502,4315818⟩,
  ⟨4066415,4315736⟩,
  ⟨4066328,4315653⟩,
  ⟨4066241,4315571⟩,
  ⟨4066154,4315488⟩,
  ⟨4066066,4315405⟩,
  ⟨4065979,4315323⟩,
  ⟨4065892,4315240⟩,
  ⟨4065805,4315158⟩,
  ⟨4065718,4315075⟩,
  ⟨4065631,4314993⟩,
  ⟨4065544,4314910⟩,
  ⟨4065457,4314828⟩,
  ⟨4065370,4314745⟩,
  ⟨4065282,4314663⟩,
  ⟨4065195,4314580⟩,
  ⟨4065108,4314498⟩,
  ⟨4065021,4314415⟩,
  ⟨4064934,4314333⟩,
  ⟨4064847,4314251⟩,
  ⟨4064761,4314168⟩,
  ⟨4064674,4314086⟩,
  ⟨4064587,4314004⟩,
  ⟨4064500,4313921⟩,
  ⟨4064413,4313839⟩,
  ⟨4064326,4313757⟩,
  ⟨4064239,4313674⟩,
  ⟨4064152,4313592⟩,
  ⟨4064065,4313510⟩,
  ⟨4063979,4313428⟩,
  ⟨4063892,4313345⟩
]

theorem screenB592400Block05344_05376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05344 screenB592400Boundary05376 screenB592400Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5344 screenB592400Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05376_05408 : List CellEndpoint := [
  ⟨4063805,4313263⟩,
  ⟨4063718,4313181⟩,
  ⟨4063631,4313099⟩,
  ⟨4063545,4313016⟩,
  ⟨4063458,4312934⟩,
  ⟨4063371,4312852⟩,
  ⟨4063284,4312770⟩,
  ⟨4063198,4312688⟩,
  ⟨4063111,4312606⟩,
  ⟨4063024,4312524⟩,
  ⟨4062938,4312442⟩,
  ⟨4062851,4312360⟩,
  ⟨4062765,4312277⟩,
  ⟨4062678,4312195⟩,
  ⟨4062591,4312113⟩,
  ⟨4062505,4312031⟩,
  ⟨4062418,4311949⟩,
  ⟨4062332,4311867⟩,
  ⟨4062245,4311785⟩,
  ⟨4062159,4311703⟩,
  ⟨4062072,4311622⟩,
  ⟨4061986,4311540⟩,
  ⟨4061899,4311458⟩,
  ⟨4061813,4311376⟩,
  ⟨4061726,4311294⟩,
  ⟨4061640,4311212⟩,
  ⟨4061553,4311130⟩,
  ⟨4061467,4311048⟩,
  ⟨4061381,4310966⟩,
  ⟨4061294,4310885⟩,
  ⟨4061208,4310803⟩,
  ⟨4061121,4310721⟩
]

theorem screenB592400Block05376_05408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05376 screenB592400Boundary05408 screenB592400Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5376 screenB592400Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05408_05440 : List CellEndpoint := [
  ⟨4061035,4310639⟩,
  ⟨4060949,4310558⟩,
  ⟨4060862,4310476⟩,
  ⟨4060776,4310394⟩,
  ⟨4060690,4310312⟩,
  ⟨4060604,4310231⟩,
  ⟨4060517,4310149⟩,
  ⟨4060431,4310067⟩,
  ⟨4060345,4309986⟩,
  ⟨4060259,4309904⟩,
  ⟨4060172,4309822⟩,
  ⟨4060086,4309741⟩,
  ⟨4060000,4309659⟩,
  ⟨4059914,4309577⟩,
  ⟨4059828,4309496⟩,
  ⟨4059742,4309414⟩,
  ⟨4059656,4309333⟩,
  ⟨4059570,4309251⟩,
  ⟨4059483,4309170⟩,
  ⟨4059397,4309088⟩,
  ⟨4059311,4309007⟩,
  ⟨4059225,4308925⟩,
  ⟨4059139,4308844⟩,
  ⟨4059053,4308762⟩,
  ⟨4058967,4308681⟩,
  ⟨4058881,4308599⟩,
  ⟨4058795,4308518⟩,
  ⟨4058709,4308436⟩,
  ⟨4058623,4308355⟩,
  ⟨4058537,4308274⟩,
  ⟨4058452,4308192⟩,
  ⟨4058366,4308111⟩
]

theorem screenB592400Block05408_05440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05408 screenB592400Boundary05440 screenB592400Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5408 screenB592400Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05440_05472 : List CellEndpoint := [
  ⟨4058280,4308030⟩,
  ⟨4058194,4307948⟩,
  ⟨4058108,4307867⟩,
  ⟨4058022,4307786⟩,
  ⟨4057936,4307704⟩,
  ⟨4057851,4307623⟩,
  ⟨4057765,4307542⟩,
  ⟨4057679,4307461⟩,
  ⟨4057593,4307379⟩,
  ⟨4057507,4307298⟩,
  ⟨4057422,4307217⟩,
  ⟨4057336,4307136⟩,
  ⟨4057250,4307054⟩,
  ⟨4057165,4306973⟩,
  ⟨4057079,4306892⟩,
  ⟨4056993,4306811⟩,
  ⟨4056908,4306730⟩,
  ⟨4056822,4306649⟩,
  ⟨4056736,4306568⟩,
  ⟨4056651,4306487⟩,
  ⟨4056565,4306406⟩,
  ⟨4056479,4306324⟩,
  ⟨4056394,4306243⟩,
  ⟨4056308,4306162⟩,
  ⟨4056223,4306081⟩,
  ⟨4056137,4306000⟩,
  ⟨4056052,4305919⟩,
  ⟨4055966,4305838⟩,
  ⟨4055881,4305757⟩,
  ⟨4055795,4305676⟩,
  ⟨4055710,4305596⟩,
  ⟨4055624,4305515⟩
]

theorem screenB592400Block05440_05472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05440 screenB592400Boundary05472 screenB592400Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5440 screenB592400Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05472_05504 : List CellEndpoint := [
  ⟨4055539,4305434⟩,
  ⟨4055454,4305353⟩,
  ⟨4055368,4305272⟩,
  ⟨4055283,4305191⟩,
  ⟨4055197,4305110⟩,
  ⟨4055112,4305029⟩,
  ⟨4055027,4304948⟩,
  ⟨4054941,4304868⟩,
  ⟨4054856,4304787⟩,
  ⟨4054771,4304706⟩,
  ⟨4054685,4304625⟩,
  ⟨4054600,4304545⟩,
  ⟨4054515,4304464⟩,
  ⟨4054430,4304383⟩,
  ⟨4054344,4304302⟩,
  ⟨4054259,4304222⟩,
  ⟨4054174,4304141⟩,
  ⟨4054089,4304060⟩,
  ⟨4054004,4303980⟩,
  ⟨4053918,4303899⟩,
  ⟨4053833,4303818⟩,
  ⟨4053748,4303738⟩,
  ⟨4053663,4303657⟩,
  ⟨4053578,4303576⟩,
  ⟨4053493,4303496⟩,
  ⟨4053408,4303415⟩,
  ⟨4053323,4303335⟩,
  ⟨4053238,4303254⟩,
  ⟨4053152,4303174⟩,
  ⟨4053067,4303093⟩,
  ⟨4052982,4303013⟩,
  ⟨4052897,4302932⟩
]

theorem screenB592400Block05472_05504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05472 screenB592400Boundary05504 screenB592400Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5472 screenB592400Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05504_05536 : List CellEndpoint := [
  ⟨4052812,4302852⟩,
  ⟨4052727,4302771⟩,
  ⟨4052642,4302691⟩,
  ⟨4052558,4302610⟩,
  ⟨4052473,4302530⟩,
  ⟨4052388,4302449⟩,
  ⟨4052303,4302369⟩,
  ⟨4052218,4302289⟩,
  ⟨4052133,4302208⟩,
  ⟨4052048,4302128⟩,
  ⟨4051963,4302047⟩,
  ⟨4051878,4301967⟩,
  ⟨4051794,4301887⟩,
  ⟨4051709,4301806⟩,
  ⟨4051624,4301726⟩,
  ⟨4051539,4301646⟩,
  ⟨4051454,4301566⟩,
  ⟨4051370,4301485⟩,
  ⟨4051285,4301405⟩,
  ⟨4051200,4301325⟩,
  ⟨4051116,4301245⟩,
  ⟨4051031,4301164⟩,
  ⟨4050946,4301084⟩,
  ⟨4050861,4301004⟩,
  ⟨4050777,4300924⟩,
  ⟨4050692,4300844⟩,
  ⟨4050608,4300764⟩,
  ⟨4050523,4300683⟩,
  ⟨4050438,4300603⟩,
  ⟨4050354,4300523⟩,
  ⟨4050269,4300443⟩,
  ⟨4050185,4300363⟩
]

theorem screenB592400Block05504_05536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05504 screenB592400Boundary05536 screenB592400Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5504 screenB592400Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05536_05568 : List CellEndpoint := [
  ⟨4050100,4300283⟩,
  ⟨4050015,4300203⟩,
  ⟨4049931,4300123⟩,
  ⟨4049846,4300043⟩,
  ⟨4049762,4299963⟩,
  ⟨4049677,4299883⟩,
  ⟨4049593,4299803⟩,
  ⟨4049509,4299723⟩,
  ⟨4049424,4299643⟩,
  ⟨4049340,4299563⟩,
  ⟨4049255,4299483⟩,
  ⟨4049171,4299403⟩,
  ⟨4049086,4299323⟩,
  ⟨4049002,4299243⟩,
  ⟨4048918,4299163⟩,
  ⟨4048833,4299084⟩,
  ⟨4048749,4299004⟩,
  ⟨4048665,4298924⟩,
  ⟨4048580,4298844⟩,
  ⟨4048496,4298764⟩,
  ⟨4048412,4298684⟩,
  ⟨4048328,4298605⟩,
  ⟨4048243,4298525⟩,
  ⟨4048159,4298445⟩,
  ⟨4048075,4298365⟩,
  ⟨4047991,4298286⟩,
  ⟨4047906,4298206⟩,
  ⟨4047822,4298126⟩,
  ⟨4047738,4298046⟩,
  ⟨4047654,4297967⟩,
  ⟨4047570,4297887⟩,
  ⟨4047486,4297807⟩
]

theorem screenB592400Block05536_05568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05536 screenB592400Boundary05568 screenB592400Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5536 screenB592400Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05568_05600 : List CellEndpoint := [
  ⟨4047402,4297728⟩,
  ⟨4047317,4297648⟩,
  ⟨4047233,4297569⟩,
  ⟨4047149,4297489⟩,
  ⟨4047065,4297409⟩,
  ⟨4046981,4297330⟩,
  ⟨4046897,4297250⟩,
  ⟨4046813,4297171⟩,
  ⟨4046729,4297091⟩,
  ⟨4046645,4297012⟩,
  ⟨4046561,4296932⟩,
  ⟨4046477,4296853⟩,
  ⟨4046393,4296773⟩,
  ⟨4046309,4296694⟩,
  ⟨4046225,4296614⟩,
  ⟨4046141,4296535⟩,
  ⟨4046057,4296455⟩,
  ⟨4045974,4296376⟩,
  ⟨4045890,4296296⟩,
  ⟨4045806,4296217⟩,
  ⟨4045722,4296138⟩,
  ⟨4045638,4296058⟩,
  ⟨4045554,4295979⟩,
  ⟨4045471,4295899⟩,
  ⟨4045387,4295820⟩,
  ⟨4045303,4295741⟩,
  ⟨4045219,4295662⟩,
  ⟨4045135,4295582⟩,
  ⟨4045052,4295503⟩,
  ⟨4044968,4295424⟩,
  ⟨4044884,4295344⟩,
  ⟨4044801,4295265⟩
]

theorem screenB592400Block05568_05600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05568 screenB592400Boundary05600 screenB592400Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5568 screenB592400Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05600_05632 : List CellEndpoint := [
  ⟨4044717,4295186⟩,
  ⟨4044633,4295107⟩,
  ⟨4044550,4295027⟩,
  ⟨4044466,4294948⟩,
  ⟨4044382,4294869⟩,
  ⟨4044299,4294790⟩,
  ⟨4044215,4294711⟩,
  ⟨4044131,4294632⟩,
  ⟨4044048,4294552⟩,
  ⟨4043964,4294473⟩,
  ⟨4043881,4294394⟩,
  ⟨4043797,4294315⟩,
  ⟨4043714,4294236⟩,
  ⟨4043630,4294157⟩,
  ⟨4043547,4294078⟩,
  ⟨4043463,4293999⟩,
  ⟨4043380,4293920⟩,
  ⟨4043296,4293841⟩,
  ⟨4043213,4293762⟩,
  ⟨4043129,4293683⟩,
  ⟨4043046,4293604⟩,
  ⟨4042963,4293525⟩,
  ⟨4042879,4293446⟩,
  ⟨4042796,4293367⟩,
  ⟨4042712,4293288⟩,
  ⟨4042629,4293209⟩,
  ⟨4042546,4293130⟩,
  ⟨4042462,4293051⟩,
  ⟨4042379,4292973⟩,
  ⟨4042296,4292894⟩,
  ⟨4042212,4292815⟩,
  ⟨4042129,4292736⟩
]

theorem screenB592400Block05600_05632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05600 screenB592400Boundary05632 screenB592400Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5600 screenB592400Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05632_05664 : List CellEndpoint := [
  ⟨4042046,4292657⟩,
  ⟨4041963,4292578⟩,
  ⟨4041879,4292500⟩,
  ⟨4041796,4292421⟩,
  ⟨4041713,4292342⟩,
  ⟨4041630,4292263⟩,
  ⟨4041547,4292184⟩,
  ⟨4041463,4292106⟩,
  ⟨4041380,4292027⟩,
  ⟨4041297,4291948⟩,
  ⟨4041214,4291870⟩,
  ⟨4041131,4291791⟩,
  ⟨4041048,4291712⟩,
  ⟨4040965,4291634⟩,
  ⟨4040882,4291555⟩,
  ⟨4040799,4291476⟩,
  ⟨4040716,4291398⟩,
  ⟨4040632,4291319⟩,
  ⟨4040549,4291240⟩,
  ⟨4040466,4291162⟩,
  ⟨4040383,4291083⟩,
  ⟨4040300,4291005⟩,
  ⟨4040217,4290926⟩,
  ⟨4040134,4290848⟩,
  ⟨4040052,4290769⟩,
  ⟨4039969,4290691⟩,
  ⟨4039886,4290612⟩,
  ⟨4039803,4290534⟩,
  ⟨4039720,4290455⟩,
  ⟨4039637,4290377⟩,
  ⟨4039554,4290298⟩,
  ⟨4039471,4290220⟩
]

theorem screenB592400Block05632_05664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05632 screenB592400Boundary05664 screenB592400Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5632 screenB592400Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05664_05696 : List CellEndpoint := [
  ⟨4039388,4290141⟩,
  ⟨4039306,4290063⟩,
  ⟨4039223,4289985⟩,
  ⟨4039140,4289906⟩,
  ⟨4039057,4289828⟩,
  ⟨4038974,4289749⟩,
  ⟨4038892,4289671⟩,
  ⟨4038809,4289593⟩,
  ⟨4038726,4289514⟩,
  ⟨4038643,4289436⟩,
  ⟨4038561,4289358⟩,
  ⟨4038478,4289279⟩,
  ⟨4038395,4289201⟩,
  ⟨4038313,4289123⟩,
  ⟨4038230,4289045⟩,
  ⟨4038147,4288966⟩,
  ⟨4038065,4288888⟩,
  ⟨4037982,4288810⟩,
  ⟨4037899,4288732⟩,
  ⟨4037817,4288654⟩,
  ⟨4037734,4288575⟩,
  ⟨4037652,4288497⟩,
  ⟨4037569,4288419⟩,
  ⟨4037487,4288341⟩,
  ⟨4037404,4288263⟩,
  ⟨4037322,4288185⟩,
  ⟨4037239,4288107⟩,
  ⟨4037157,4288029⟩,
  ⟨4037074,4287951⟩,
  ⟨4036992,4287872⟩,
  ⟨4036909,4287794⟩,
  ⟨4036827,4287716⟩
]

theorem screenB592400Block05664_05696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05664 screenB592400Boundary05696 screenB592400Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5664 screenB592400Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05696_05728 : List CellEndpoint := [
  ⟨4036744,4287638⟩,
  ⟨4036662,4287560⟩,
  ⟨4036579,4287482⟩,
  ⟨4036497,4287404⟩,
  ⟨4036415,4287326⟩,
  ⟨4036332,4287248⟩,
  ⟨4036250,4287170⟩,
  ⟨4036168,4287093⟩,
  ⟨4036085,4287015⟩,
  ⟨4036003,4286937⟩,
  ⟨4035921,4286859⟩,
  ⟨4035838,4286781⟩,
  ⟨4035756,4286703⟩,
  ⟨4035674,4286625⟩,
  ⟨4035592,4286547⟩,
  ⟨4035509,4286469⟩,
  ⟨4035427,4286392⟩,
  ⟨4035345,4286314⟩,
  ⟨4035263,4286236⟩,
  ⟨4035181,4286158⟩,
  ⟨4035098,4286080⟩,
  ⟨4035016,4286003⟩,
  ⟨4034934,4285925⟩,
  ⟨4034852,4285847⟩,
  ⟨4034770,4285769⟩,
  ⟨4034688,4285692⟩,
  ⟨4034606,4285614⟩,
  ⟨4034524,4285536⟩,
  ⟨4034442,4285459⟩,
  ⟨4034360,4285381⟩,
  ⟨4034277,4285303⟩,
  ⟨4034195,4285226⟩
]

theorem screenB592400Block05696_05728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05696 screenB592400Boundary05728 screenB592400Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5696 screenB592400Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05728_05760 : List CellEndpoint := [
  ⟨4034113,4285148⟩,
  ⟨4034031,4285070⟩,
  ⟨4033949,4284993⟩,
  ⟨4033867,4284915⟩,
  ⟨4033785,4284838⟩,
  ⟨4033704,4284760⟩,
  ⟨4033622,4284683⟩,
  ⟨4033540,4284605⟩,
  ⟨4033458,4284528⟩,
  ⟨4033376,4284450⟩,
  ⟨4033294,4284372⟩,
  ⟨4033212,4284295⟩,
  ⟨4033130,4284217⟩,
  ⟨4033048,4284140⟩,
  ⟨4032967,4284063⟩,
  ⟨4032885,4283985⟩,
  ⟨4032803,4283908⟩,
  ⟨4032721,4283830⟩,
  ⟨4032639,4283753⟩,
  ⟨4032558,4283675⟩,
  ⟨4032476,4283598⟩,
  ⟨4032394,4283521⟩,
  ⟨4032312,4283443⟩,
  ⟨4032231,4283366⟩,
  ⟨4032149,4283289⟩,
  ⟨4032067,4283211⟩,
  ⟨4031985,4283134⟩,
  ⟨4031904,4283057⟩,
  ⟨4031822,4282979⟩,
  ⟨4031740,4282902⟩,
  ⟨4031659,4282825⟩,
  ⟨4031577,4282748⟩
]

theorem screenB592400Block05728_05760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05728 screenB592400Boundary05760 screenB592400Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5728 screenB592400Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05760_05792 : List CellEndpoint := [
  ⟨4031496,4282670⟩,
  ⟨4031414,4282593⟩,
  ⟨4031332,4282516⟩,
  ⟨4031251,4282439⟩,
  ⟨4031169,4282362⟩,
  ⟨4031088,4282284⟩,
  ⟨4031006,4282207⟩,
  ⟨4030925,4282130⟩,
  ⟨4030843,4282053⟩,
  ⟨4030762,4281976⟩,
  ⟨4030680,4281899⟩,
  ⟨4030599,4281822⟩,
  ⟨4030517,4281744⟩,
  ⟨4030436,4281667⟩,
  ⟨4030354,4281590⟩,
  ⟨4030273,4281513⟩,
  ⟨4030192,4281436⟩,
  ⟨4030110,4281359⟩,
  ⟨4030029,4281282⟩,
  ⟨4029947,4281205⟩,
  ⟨4029866,4281128⟩,
  ⟨4029785,4281051⟩,
  ⟨4029703,4280974⟩,
  ⟨4029622,4280897⟩,
  ⟨4029541,4280820⟩,
  ⟨4029459,4280743⟩,
  ⟨4029378,4280666⟩,
  ⟨4029297,4280590⟩,
  ⟨4029216,4280513⟩,
  ⟨4029134,4280436⟩,
  ⟨4029053,4280359⟩,
  ⟨4028972,4280282⟩
]

theorem screenB592400Block05760_05792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05760 screenB592400Boundary05792 screenB592400Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5760 screenB592400Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05792_05824 : List CellEndpoint := [
  ⟨4028891,4280205⟩,
  ⟨4028809,4280128⟩,
  ⟨4028728,4280051⟩,
  ⟨4028647,4279975⟩,
  ⟨4028566,4279898⟩,
  ⟨4028485,4279821⟩,
  ⟨4028404,4279744⟩,
  ⟨4028323,4279667⟩,
  ⟨4028241,4279591⟩,
  ⟨4028160,4279514⟩,
  ⟨4028079,4279437⟩,
  ⟨4027998,4279361⟩,
  ⟨4027917,4279284⟩,
  ⟨4027836,4279207⟩,
  ⟨4027755,4279130⟩,
  ⟨4027674,4279054⟩,
  ⟨4027593,4278977⟩,
  ⟨4027512,4278900⟩,
  ⟨4027431,4278824⟩,
  ⟨4027350,4278747⟩,
  ⟨4027269,4278671⟩,
  ⟨4027188,4278594⟩,
  ⟨4027107,4278517⟩,
  ⟨4027026,4278441⟩,
  ⟨4026945,4278364⟩,
  ⟨4026865,4278288⟩,
  ⟨4026784,4278211⟩,
  ⟨4026703,4278135⟩,
  ⟨4026622,4278058⟩,
  ⟨4026541,4277982⟩,
  ⟨4026460,4277905⟩,
  ⟨4026379,4277829⟩
]

theorem screenB592400Block05792_05824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05792 screenB592400Boundary05824 screenB592400Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5792 screenB592400Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05824_05856 : List CellEndpoint := [
  ⟨4026299,4277752⟩,
  ⟨4026218,4277676⟩,
  ⟨4026137,4277599⟩,
  ⟨4026056,4277523⟩,
  ⟨4025975,4277446⟩,
  ⟨4025895,4277370⟩,
  ⟨4025814,4277294⟩,
  ⟨4025733,4277217⟩,
  ⟨4025653,4277141⟩,
  ⟨4025572,4277064⟩,
  ⟨4025491,4276988⟩,
  ⟨4025410,4276912⟩,
  ⟨4025330,4276835⟩,
  ⟨4025249,4276759⟩,
  ⟨4025169,4276683⟩,
  ⟨4025088,4276607⟩,
  ⟨4025007,4276530⟩,
  ⟨4024927,4276454⟩,
  ⟨4024846,4276378⟩,
  ⟨4024766,4276301⟩,
  ⟨4024685,4276225⟩,
  ⟨4024604,4276149⟩,
  ⟨4024524,4276073⟩,
  ⟨4024443,4275997⟩,
  ⟨4024363,4275920⟩,
  ⟨4024282,4275844⟩,
  ⟨4024202,4275768⟩,
  ⟨4024121,4275692⟩,
  ⟨4024041,4275616⟩,
  ⟨4023960,4275540⟩,
  ⟨4023880,4275464⟩,
  ⟨4023800,4275387⟩
]

theorem screenB592400Block05824_05856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05824 screenB592400Boundary05856 screenB592400Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5824 screenB592400Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05856_05888 : List CellEndpoint := [
  ⟨4023719,4275311⟩,
  ⟨4023639,4275235⟩,
  ⟨4023558,4275159⟩,
  ⟨4023478,4275083⟩,
  ⟨4023398,4275007⟩,
  ⟨4023317,4274931⟩,
  ⟨4023237,4274855⟩,
  ⟨4023157,4274779⟩,
  ⟨4023076,4274703⟩,
  ⟨4022996,4274627⟩,
  ⟨4022916,4274551⟩,
  ⟨4022835,4274475⟩,
  ⟨4022755,4274399⟩,
  ⟨4022675,4274323⟩,
  ⟨4022595,4274247⟩,
  ⟨4022514,4274171⟩,
  ⟨4022434,4274095⟩,
  ⟨4022354,4274020⟩,
  ⟨4022274,4273944⟩,
  ⟨4022194,4273868⟩,
  ⟨4022113,4273792⟩,
  ⟨4022033,4273716⟩,
  ⟨4021953,4273640⟩,
  ⟨4021873,4273564⟩,
  ⟨4021793,4273489⟩,
  ⟨4021713,4273413⟩,
  ⟨4021633,4273337⟩,
  ⟨4021552,4273261⟩,
  ⟨4021472,4273186⟩,
  ⟨4021392,4273110⟩,
  ⟨4021312,4273034⟩,
  ⟨4021232,4272958⟩
]

theorem screenB592400Block05856_05888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05856 screenB592400Boundary05888 screenB592400Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5856 screenB592400Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05888_05920 : List CellEndpoint := [
  ⟨4021152,4272883⟩,
  ⟨4021072,4272807⟩,
  ⟨4020992,4272731⟩,
  ⟨4020912,4272655⟩,
  ⟨4020832,4272580⟩,
  ⟨4020752,4272504⟩,
  ⟨4020672,4272429⟩,
  ⟨4020592,4272353⟩,
  ⟨4020512,4272277⟩,
  ⟨4020433,4272202⟩,
  ⟨4020353,4272126⟩,
  ⟨4020273,4272050⟩,
  ⟨4020193,4271975⟩,
  ⟨4020113,4271899⟩,
  ⟨4020033,4271824⟩,
  ⟨4019953,4271748⟩,
  ⟨4019873,4271673⟩,
  ⟨4019794,4271597⟩,
  ⟨4019714,4271522⟩,
  ⟨4019634,4271446⟩,
  ⟨4019554,4271371⟩,
  ⟨4019474,4271295⟩,
  ⟨4019395,4271220⟩,
  ⟨4019315,4271144⟩,
  ⟨4019235,4271069⟩,
  ⟨4019155,4270993⟩,
  ⟨4019076,4270918⟩,
  ⟨4018996,4270843⟩,
  ⟨4018916,4270767⟩,
  ⟨4018837,4270692⟩,
  ⟨4018757,4270616⟩,
  ⟨4018677,4270541⟩
]

theorem screenB592400Block05888_05920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05888 screenB592400Boundary05920 screenB592400Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5888 screenB592400Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05920_05952 : List CellEndpoint := [
  ⟨4018598,4270466⟩,
  ⟨4018518,4270390⟩,
  ⟨4018438,4270315⟩,
  ⟨4018359,4270240⟩,
  ⟨4018279,4270164⟩,
  ⟨4018200,4270089⟩,
  ⟨4018120,4270014⟩,
  ⟨4018041,4269939⟩,
  ⟨4017961,4269863⟩,
  ⟨4017881,4269788⟩,
  ⟨4017802,4269713⟩,
  ⟨4017722,4269638⟩,
  ⟨4017643,4269562⟩,
  ⟨4017563,4269487⟩,
  ⟨4017484,4269412⟩,
  ⟨4017404,4269337⟩,
  ⟨4017325,4269262⟩,
  ⟨4017246,4269187⟩,
  ⟨4017166,4269111⟩,
  ⟨4017087,4269036⟩,
  ⟨4017007,4268961⟩,
  ⟨4016928,4268886⟩,
  ⟨4016849,4268811⟩,
  ⟨4016769,4268736⟩,
  ⟨4016690,4268661⟩,
  ⟨4016611,4268586⟩,
  ⟨4016531,4268511⟩,
  ⟨4016452,4268436⟩,
  ⟨4016373,4268361⟩,
  ⟨4016293,4268286⟩,
  ⟨4016214,4268211⟩,
  ⟨4016135,4268136⟩
]

theorem screenB592400Block05920_05952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05920 screenB592400Boundary05952 screenB592400Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5920 screenB592400Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05952_05984 : List CellEndpoint := [
  ⟨4016055,4268061⟩,
  ⟨4015976,4267986⟩,
  ⟨4015897,4267911⟩,
  ⟨4015818,4267836⟩,
  ⟨4015738,4267761⟩,
  ⟨4015659,4267686⟩,
  ⟨4015580,4267611⟩,
  ⟨4015501,4267536⟩,
  ⟨4015422,4267461⟩,
  ⟨4015343,4267386⟩,
  ⟨4015263,4267311⟩,
  ⟨4015184,4267237⟩,
  ⟨4015105,4267162⟩,
  ⟨4015026,4267087⟩,
  ⟨4014947,4267012⟩,
  ⟨4014868,4266937⟩,
  ⟨4014789,4266863⟩,
  ⟨4014710,4266788⟩,
  ⟨4014631,4266713⟩,
  ⟨4014552,4266638⟩,
  ⟨4014473,4266563⟩,
  ⟨4014394,4266489⟩,
  ⟨4014315,4266414⟩,
  ⟨4014236,4266339⟩,
  ⟨4014157,4266265⟩,
  ⟨4014078,4266190⟩,
  ⟨4013999,4266115⟩,
  ⟨4013920,4266040⟩,
  ⟨4013841,4265966⟩,
  ⟨4013762,4265891⟩,
  ⟨4013683,4265817⟩,
  ⟨4013604,4265742⟩
]

theorem screenB592400Block05952_05984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05952 screenB592400Boundary05984 screenB592400Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5952 screenB592400Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05984_06016 : List CellEndpoint := [
  ⟨4013525,4265667⟩,
  ⟨4013446,4265593⟩,
  ⟨4013368,4265518⟩,
  ⟨4013289,4265443⟩,
  ⟨4013210,4265369⟩,
  ⟨4013131,4265294⟩,
  ⟨4013052,4265220⟩,
  ⟨4012973,4265145⟩,
  ⟨4012895,4265071⟩,
  ⟨4012816,4264996⟩,
  ⟨4012737,4264922⟩,
  ⟨4012658,4264847⟩,
  ⟨4012580,4264773⟩,
  ⟨4012501,4264698⟩,
  ⟨4012422,4264624⟩,
  ⟨4012343,4264549⟩,
  ⟨4012265,4264475⟩,
  ⟨4012186,4264400⟩,
  ⟨4012107,4264326⟩,
  ⟨4012029,4264252⟩,
  ⟨4011950,4264177⟩,
  ⟨4011871,4264103⟩,
  ⟨4011793,4264029⟩,
  ⟨4011714,4263954⟩,
  ⟨4011636,4263880⟩,
  ⟨4011557,4263805⟩,
  ⟨4011478,4263731⟩,
  ⟨4011400,4263657⟩,
  ⟨4011321,4263583⟩,
  ⟨4011243,4263508⟩,
  ⟨4011164,4263434⟩,
  ⟨4011086,4263360⟩
]

theorem screenB592400Block05984_06016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05984 screenB592400Boundary06016 screenB592400Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 5984 screenB592400Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06016_06048 : List CellEndpoint := [
  ⟨4011007,4263285⟩,
  ⟨4010929,4263211⟩,
  ⟨4010850,4263137⟩,
  ⟨4010772,4263063⟩,
  ⟨4010693,4262989⟩,
  ⟨4010615,4262914⟩,
  ⟨4010536,4262840⟩,
  ⟨4010458,4262766⟩,
  ⟨4010379,4262692⟩,
  ⟨4010301,4262618⟩,
  ⟨4010223,4262543⟩,
  ⟨4010144,4262469⟩,
  ⟨4010066,4262395⟩,
  ⟨4009988,4262321⟩,
  ⟨4009909,4262247⟩,
  ⟨4009831,4262173⟩,
  ⟨4009753,4262099⟩,
  ⟨4009674,4262025⟩,
  ⟨4009596,4261951⟩,
  ⟨4009518,4261877⟩,
  ⟨4009439,4261803⟩,
  ⟨4009361,4261729⟩,
  ⟨4009283,4261655⟩,
  ⟨4009205,4261581⟩,
  ⟨4009126,4261507⟩,
  ⟨4009048,4261433⟩,
  ⟨4008970,4261359⟩,
  ⟨4008892,4261285⟩,
  ⟨4008814,4261211⟩,
  ⟨4008735,4261137⟩,
  ⟨4008657,4261063⟩,
  ⟨4008579,4260989⟩
]

theorem screenB592400Block06016_06048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06016 screenB592400Boundary06048 screenB592400Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6016 screenB592400Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06048_06080 : List CellEndpoint := [
  ⟨4008501,4260915⟩,
  ⟨4008423,4260841⟩,
  ⟨4008345,4260767⟩,
  ⟨4008267,4260693⟩,
  ⟨4008188,4260620⟩,
  ⟨4008110,4260546⟩,
  ⟨4008032,4260472⟩,
  ⟨4007954,4260398⟩,
  ⟨4007876,4260324⟩,
  ⟨4007798,4260250⟩,
  ⟨4007720,4260177⟩,
  ⟨4007642,4260103⟩,
  ⟨4007564,4260029⟩,
  ⟨4007486,4259955⟩,
  ⟨4007408,4259882⟩,
  ⟨4007330,4259808⟩,
  ⟨4007252,4259734⟩,
  ⟨4007174,4259660⟩,
  ⟨4007096,4259587⟩,
  ⟨4007018,4259513⟩,
  ⟨4006940,4259439⟩,
  ⟨4006863,4259366⟩,
  ⟨4006785,4259292⟩,
  ⟨4006707,4259218⟩,
  ⟨4006629,4259145⟩,
  ⟨4006551,4259071⟩,
  ⟨4006473,4258997⟩,
  ⟨4006395,4258924⟩,
  ⟨4006318,4258850⟩,
  ⟨4006240,4258777⟩,
  ⟨4006162,4258703⟩,
  ⟨4006084,4258629⟩
]

theorem screenB592400Block06048_06080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06048 screenB592400Boundary06080 screenB592400Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6048 screenB592400Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06080_06112 : List CellEndpoint := [
  ⟨4006006,4258556⟩,
  ⟨4005929,4258482⟩,
  ⟨4005851,4258409⟩,
  ⟨4005773,4258335⟩,
  ⟨4005695,4258262⟩,
  ⟨4005618,4258188⟩,
  ⟨4005540,4258115⟩,
  ⟨4005462,4258041⟩,
  ⟨4005385,4257968⟩,
  ⟨4005307,4257894⟩,
  ⟨4005229,4257821⟩,
  ⟨4005152,4257748⟩,
  ⟨4005074,4257674⟩,
  ⟨4004996,4257601⟩,
  ⟨4004919,4257527⟩,
  ⟨4004841,4257454⟩,
  ⟨4004764,4257381⟩,
  ⟨4004686,4257307⟩,
  ⟨4004608,4257234⟩,
  ⟨4004531,4257161⟩,
  ⟨4004453,4257087⟩,
  ⟨4004376,4257014⟩,
  ⟨4004298,4256941⟩,
  ⟨4004221,4256867⟩,
  ⟨4004143,4256794⟩,
  ⟨4004066,4256721⟩,
  ⟨4003988,4256647⟩,
  ⟨4003911,4256574⟩,
  ⟨4003833,4256501⟩,
  ⟨4003756,4256428⟩,
  ⟨4003678,4256354⟩,
  ⟨4003601,4256281⟩
]

theorem screenB592400Block06080_06112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06080 screenB592400Boundary06112 screenB592400Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6080 screenB592400Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows06112_06144 : List CellEndpoint := [
  ⟨4003524,4256208⟩,
  ⟨4003446,4256135⟩,
  ⟨4003369,4256062⟩,
  ⟨4003291,4255988⟩,
  ⟨4003214,4255915⟩,
  ⟨4003137,4255842⟩,
  ⟨4003059,4255769⟩,
  ⟨4002982,4255696⟩,
  ⟨4002905,4255623⟩,
  ⟨4002827,4255550⟩,
  ⟨4002750,4255477⟩,
  ⟨4002673,4255404⟩,
  ⟨4002595,4255330⟩,
  ⟨4002518,4255257⟩,
  ⟨4002441,4255184⟩,
  ⟨4002364,4255111⟩,
  ⟨4002286,4255038⟩,
  ⟨4002209,4254965⟩,
  ⟨4002132,4254892⟩,
  ⟨4002055,4254819⟩,
  ⟨4001978,4254746⟩,
  ⟨4001900,4254673⟩,
  ⟨4001823,4254600⟩,
  ⟨4001746,4254527⟩,
  ⟨4001669,4254454⟩,
  ⟨4001592,4254381⟩,
  ⟨4001515,4254309⟩,
  ⟨4001438,4254236⟩,
  ⟨4001361,4254163⟩,
  ⟨4001283,4254090⟩,
  ⟨4001206,4254017⟩,
  ⟨4001129,4253944⟩
]

theorem screenB592400Block06112_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06112 screenB592400Boundary06144 screenB592400Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 6112 screenB592400Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows05120_05184 : List CellEndpoint := screenB592400Rows05120_05152++screenB592400Rows05152_05184
theorem screenB592400Block05120_05184 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary05184 screenB592400Rows05120_05184 :=
  screenB592400Block05120_05152.append screenB592400Block05152_05184

def screenB592400Rows05184_05248 : List CellEndpoint := screenB592400Rows05184_05216++screenB592400Rows05216_05248
theorem screenB592400Block05184_05248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05184 screenB592400Boundary05248 screenB592400Rows05184_05248 :=
  screenB592400Block05184_05216.append screenB592400Block05216_05248

def screenB592400Rows05120_05248 : List CellEndpoint := screenB592400Rows05120_05184++screenB592400Rows05184_05248
theorem screenB592400Block05120_05248 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary05248 screenB592400Rows05120_05248 :=
  screenB592400Block05120_05184.append screenB592400Block05184_05248

def screenB592400Rows05248_05312 : List CellEndpoint := screenB592400Rows05248_05280++screenB592400Rows05280_05312
theorem screenB592400Block05248_05312 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05248 screenB592400Boundary05312 screenB592400Rows05248_05312 :=
  screenB592400Block05248_05280.append screenB592400Block05280_05312

def screenB592400Rows05312_05376 : List CellEndpoint := screenB592400Rows05312_05344++screenB592400Rows05344_05376
theorem screenB592400Block05312_05376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05312 screenB592400Boundary05376 screenB592400Rows05312_05376 :=
  screenB592400Block05312_05344.append screenB592400Block05344_05376

def screenB592400Rows05248_05376 : List CellEndpoint := screenB592400Rows05248_05312++screenB592400Rows05312_05376
theorem screenB592400Block05248_05376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05248 screenB592400Boundary05376 screenB592400Rows05248_05376 :=
  screenB592400Block05248_05312.append screenB592400Block05312_05376

def screenB592400Rows05120_05376 : List CellEndpoint := screenB592400Rows05120_05248++screenB592400Rows05248_05376
theorem screenB592400Block05120_05376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary05376 screenB592400Rows05120_05376 :=
  screenB592400Block05120_05248.append screenB592400Block05248_05376

def screenB592400Rows05376_05440 : List CellEndpoint := screenB592400Rows05376_05408++screenB592400Rows05408_05440
theorem screenB592400Block05376_05440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05376 screenB592400Boundary05440 screenB592400Rows05376_05440 :=
  screenB592400Block05376_05408.append screenB592400Block05408_05440

def screenB592400Rows05440_05504 : List CellEndpoint := screenB592400Rows05440_05472++screenB592400Rows05472_05504
theorem screenB592400Block05440_05504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05440 screenB592400Boundary05504 screenB592400Rows05440_05504 :=
  screenB592400Block05440_05472.append screenB592400Block05472_05504

def screenB592400Rows05376_05504 : List CellEndpoint := screenB592400Rows05376_05440++screenB592400Rows05440_05504
theorem screenB592400Block05376_05504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05376 screenB592400Boundary05504 screenB592400Rows05376_05504 :=
  screenB592400Block05376_05440.append screenB592400Block05440_05504

def screenB592400Rows05504_05568 : List CellEndpoint := screenB592400Rows05504_05536++screenB592400Rows05536_05568
theorem screenB592400Block05504_05568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05504 screenB592400Boundary05568 screenB592400Rows05504_05568 :=
  screenB592400Block05504_05536.append screenB592400Block05536_05568

def screenB592400Rows05568_05632 : List CellEndpoint := screenB592400Rows05568_05600++screenB592400Rows05600_05632
theorem screenB592400Block05568_05632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05568 screenB592400Boundary05632 screenB592400Rows05568_05632 :=
  screenB592400Block05568_05600.append screenB592400Block05600_05632

def screenB592400Rows05504_05632 : List CellEndpoint := screenB592400Rows05504_05568++screenB592400Rows05568_05632
theorem screenB592400Block05504_05632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05504 screenB592400Boundary05632 screenB592400Rows05504_05632 :=
  screenB592400Block05504_05568.append screenB592400Block05568_05632

def screenB592400Rows05376_05632 : List CellEndpoint := screenB592400Rows05376_05504++screenB592400Rows05504_05632
theorem screenB592400Block05376_05632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05376 screenB592400Boundary05632 screenB592400Rows05376_05632 :=
  screenB592400Block05376_05504.append screenB592400Block05504_05632

def screenB592400Rows05120_05632 : List CellEndpoint := screenB592400Rows05120_05376++screenB592400Rows05376_05632
theorem screenB592400Block05120_05632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary05632 screenB592400Rows05120_05632 :=
  screenB592400Block05120_05376.append screenB592400Block05376_05632

def screenB592400Rows05632_05696 : List CellEndpoint := screenB592400Rows05632_05664++screenB592400Rows05664_05696
theorem screenB592400Block05632_05696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05632 screenB592400Boundary05696 screenB592400Rows05632_05696 :=
  screenB592400Block05632_05664.append screenB592400Block05664_05696

def screenB592400Rows05696_05760 : List CellEndpoint := screenB592400Rows05696_05728++screenB592400Rows05728_05760
theorem screenB592400Block05696_05760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05696 screenB592400Boundary05760 screenB592400Rows05696_05760 :=
  screenB592400Block05696_05728.append screenB592400Block05728_05760

def screenB592400Rows05632_05760 : List CellEndpoint := screenB592400Rows05632_05696++screenB592400Rows05696_05760
theorem screenB592400Block05632_05760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05632 screenB592400Boundary05760 screenB592400Rows05632_05760 :=
  screenB592400Block05632_05696.append screenB592400Block05696_05760

def screenB592400Rows05760_05824 : List CellEndpoint := screenB592400Rows05760_05792++screenB592400Rows05792_05824
theorem screenB592400Block05760_05824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05760 screenB592400Boundary05824 screenB592400Rows05760_05824 :=
  screenB592400Block05760_05792.append screenB592400Block05792_05824

def screenB592400Rows05824_05888 : List CellEndpoint := screenB592400Rows05824_05856++screenB592400Rows05856_05888
theorem screenB592400Block05824_05888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05824 screenB592400Boundary05888 screenB592400Rows05824_05888 :=
  screenB592400Block05824_05856.append screenB592400Block05856_05888

def screenB592400Rows05760_05888 : List CellEndpoint := screenB592400Rows05760_05824++screenB592400Rows05824_05888
theorem screenB592400Block05760_05888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05760 screenB592400Boundary05888 screenB592400Rows05760_05888 :=
  screenB592400Block05760_05824.append screenB592400Block05824_05888

def screenB592400Rows05632_05888 : List CellEndpoint := screenB592400Rows05632_05760++screenB592400Rows05760_05888
theorem screenB592400Block05632_05888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05632 screenB592400Boundary05888 screenB592400Rows05632_05888 :=
  screenB592400Block05632_05760.append screenB592400Block05760_05888

def screenB592400Rows05888_05952 : List CellEndpoint := screenB592400Rows05888_05920++screenB592400Rows05920_05952
theorem screenB592400Block05888_05952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05888 screenB592400Boundary05952 screenB592400Rows05888_05952 :=
  screenB592400Block05888_05920.append screenB592400Block05920_05952

def screenB592400Rows05952_06016 : List CellEndpoint := screenB592400Rows05952_05984++screenB592400Rows05984_06016
theorem screenB592400Block05952_06016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05952 screenB592400Boundary06016 screenB592400Rows05952_06016 :=
  screenB592400Block05952_05984.append screenB592400Block05984_06016

def screenB592400Rows05888_06016 : List CellEndpoint := screenB592400Rows05888_05952++screenB592400Rows05952_06016
theorem screenB592400Block05888_06016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05888 screenB592400Boundary06016 screenB592400Rows05888_06016 :=
  screenB592400Block05888_05952.append screenB592400Block05952_06016

def screenB592400Rows06016_06080 : List CellEndpoint := screenB592400Rows06016_06048++screenB592400Rows06048_06080
theorem screenB592400Block06016_06080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06016 screenB592400Boundary06080 screenB592400Rows06016_06080 :=
  screenB592400Block06016_06048.append screenB592400Block06048_06080

def screenB592400Rows06080_06144 : List CellEndpoint := screenB592400Rows06080_06112++screenB592400Rows06112_06144
theorem screenB592400Block06080_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06080 screenB592400Boundary06144 screenB592400Rows06080_06144 :=
  screenB592400Block06080_06112.append screenB592400Block06112_06144

def screenB592400Rows06016_06144 : List CellEndpoint := screenB592400Rows06016_06080++screenB592400Rows06080_06144
theorem screenB592400Block06016_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary06016 screenB592400Boundary06144 screenB592400Rows06016_06144 :=
  screenB592400Block06016_06080.append screenB592400Block06080_06144

def screenB592400Rows05888_06144 : List CellEndpoint := screenB592400Rows05888_06016++screenB592400Rows06016_06144
theorem screenB592400Block05888_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05888 screenB592400Boundary06144 screenB592400Rows05888_06144 :=
  screenB592400Block05888_06016.append screenB592400Block06016_06144

def screenB592400Rows05632_06144 : List CellEndpoint := screenB592400Rows05632_05888++screenB592400Rows05888_06144
theorem screenB592400Block05632_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05632 screenB592400Boundary06144 screenB592400Rows05632_06144 :=
  screenB592400Block05632_05888.append screenB592400Block05888_06144

def screenB592400Rows05120_06144 : List CellEndpoint := screenB592400Rows05120_05632++screenB592400Rows05632_06144
theorem screenB592400Block05120_06144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary05120 screenB592400Boundary06144 screenB592400Rows05120_06144 :=
  screenB592400Block05120_05632.append screenB592400Block05632_06144

end V8.RealModel.ScreenGrid
