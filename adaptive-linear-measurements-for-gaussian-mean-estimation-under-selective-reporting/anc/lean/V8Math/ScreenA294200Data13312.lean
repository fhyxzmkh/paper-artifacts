import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows13312_13344 : List CellEndpoint := [
  ⟨3416018,3709112⟩,
  ⟨3415975,3709074⟩,
  ⟨3415933,3709036⟩,
  ⟨3415891,3708998⟩,
  ⟨3415848,3708960⟩,
  ⟨3415806,3708922⟩,
  ⟨3415764,3708884⟩,
  ⟨3415721,3708846⟩,
  ⟨3415679,3708808⟩,
  ⟨3415637,3708770⟩,
  ⟨3415595,3708732⟩,
  ⟨3415552,3708694⟩,
  ⟨3415510,3708656⟩,
  ⟨3415468,3708618⟩,
  ⟨3415425,3708580⟩,
  ⟨3415383,3708542⟩,
  ⟨3415341,3708504⟩,
  ⟨3415299,3708466⟩,
  ⟨3415256,3708428⟩,
  ⟨3415214,3708390⟩,
  ⟨3415172,3708352⟩,
  ⟨3415130,3708314⟩,
  ⟨3415087,3708276⟩,
  ⟨3415045,3708238⟩,
  ⟨3415003,3708200⟩,
  ⟨3414961,3708162⟩,
  ⟨3414918,3708124⟩,
  ⟨3414876,3708086⟩,
  ⟨3414834,3708048⟩,
  ⟨3414792,3708010⟩,
  ⟨3414749,3707972⟩,
  ⟨3414707,3707934⟩
]

theorem screenA294200Block13312_13344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary13344 screenA294200Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13312 screenA294200Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13344_13376 : List CellEndpoint := [
  ⟨3414665,3707896⟩,
  ⟨3414623,3707858⟩,
  ⟨3414580,3707820⟩,
  ⟨3414538,3707782⟩,
  ⟨3414496,3707744⟩,
  ⟨3414454,3707706⟩,
  ⟨3414412,3707668⟩,
  ⟨3414369,3707630⟩,
  ⟨3414327,3707592⟩,
  ⟨3414285,3707554⟩,
  ⟨3414243,3707516⟩,
  ⟨3414200,3707478⟩,
  ⟨3414158,3707440⟩,
  ⟨3414116,3707402⟩,
  ⟨3414074,3707365⟩,
  ⟨3414032,3707327⟩,
  ⟨3413989,3707289⟩,
  ⟨3413947,3707251⟩,
  ⟨3413905,3707213⟩,
  ⟨3413863,3707175⟩,
  ⟨3413821,3707137⟩,
  ⟨3413779,3707099⟩,
  ⟨3413736,3707061⟩,
  ⟨3413694,3707023⟩,
  ⟨3413652,3706985⟩,
  ⟨3413610,3706947⟩,
  ⟨3413568,3706910⟩,
  ⟨3413526,3706872⟩,
  ⟨3413483,3706834⟩,
  ⟨3413441,3706796⟩,
  ⟨3413399,3706758⟩,
  ⟨3413357,3706720⟩
]

theorem screenA294200Block13344_13376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13344 screenA294200Boundary13376 screenA294200Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13344 screenA294200Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13376_13408 : List CellEndpoint := [
  ⟨3413315,3706682⟩,
  ⟨3413273,3706644⟩,
  ⟨3413230,3706606⟩,
  ⟨3413188,3706569⟩,
  ⟨3413146,3706531⟩,
  ⟨3413104,3706493⟩,
  ⟨3413062,3706455⟩,
  ⟨3413020,3706417⟩,
  ⟨3412978,3706379⟩,
  ⟨3412935,3706341⟩,
  ⟨3412893,3706303⟩,
  ⟨3412851,3706266⟩,
  ⟨3412809,3706228⟩,
  ⟨3412767,3706190⟩,
  ⟨3412725,3706152⟩,
  ⟨3412683,3706114⟩,
  ⟨3412641,3706076⟩,
  ⟨3412599,3706039⟩,
  ⟨3412556,3706001⟩,
  ⟨3412514,3705963⟩,
  ⟨3412472,3705925⟩,
  ⟨3412430,3705887⟩,
  ⟨3412388,3705849⟩,
  ⟨3412346,3705812⟩,
  ⟨3412304,3705774⟩,
  ⟨3412262,3705736⟩,
  ⟨3412220,3705698⟩,
  ⟨3412178,3705660⟩,
  ⟨3412136,3705622⟩,
  ⟨3412093,3705585⟩,
  ⟨3412051,3705547⟩,
  ⟨3412009,3705509⟩
]

theorem screenA294200Block13376_13408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13376 screenA294200Boundary13408 screenA294200Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13376 screenA294200Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13408_13440 : List CellEndpoint := [
  ⟨3411967,3705471⟩,
  ⟨3411925,3705433⟩,
  ⟨3411883,3705396⟩,
  ⟨3411841,3705358⟩,
  ⟨3411799,3705320⟩,
  ⟨3411757,3705282⟩,
  ⟨3411715,3705244⟩,
  ⟨3411673,3705207⟩,
  ⟨3411631,3705169⟩,
  ⟨3411589,3705131⟩,
  ⟨3411547,3705093⟩,
  ⟨3411505,3705055⟩,
  ⟨3411463,3705018⟩,
  ⟨3411421,3704980⟩,
  ⟨3411378,3704942⟩,
  ⟨3411336,3704904⟩,
  ⟨3411294,3704867⟩,
  ⟨3411252,3704829⟩,
  ⟨3411210,3704791⟩,
  ⟨3411168,3704753⟩,
  ⟨3411126,3704716⟩,
  ⟨3411084,3704678⟩,
  ⟨3411042,3704640⟩,
  ⟨3411000,3704602⟩,
  ⟨3410958,3704565⟩,
  ⟨3410916,3704527⟩,
  ⟨3410874,3704489⟩,
  ⟨3410832,3704451⟩,
  ⟨3410790,3704414⟩,
  ⟨3410748,3704376⟩,
  ⟨3410706,3704338⟩,
  ⟨3410664,3704300⟩
]

theorem screenA294200Block13408_13440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13408 screenA294200Boundary13440 screenA294200Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13408 screenA294200Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13440_13472 : List CellEndpoint := [
  ⟨3410622,3704263⟩,
  ⟨3410580,3704225⟩,
  ⟨3410538,3704187⟩,
  ⟨3410496,3704149⟩,
  ⟨3410454,3704112⟩,
  ⟨3410412,3704074⟩,
  ⟨3410370,3704036⟩,
  ⟨3410328,3703999⟩,
  ⟨3410286,3703961⟩,
  ⟨3410244,3703923⟩,
  ⟨3410202,3703886⟩,
  ⟨3410160,3703848⟩,
  ⟨3410118,3703810⟩,
  ⟨3410076,3703772⟩,
  ⟨3410034,3703735⟩,
  ⟨3409992,3703697⟩,
  ⟨3409950,3703659⟩,
  ⟨3409908,3703622⟩,
  ⟨3409866,3703584⟩,
  ⟨3409824,3703546⟩,
  ⟨3409782,3703509⟩,
  ⟨3409740,3703471⟩,
  ⟨3409698,3703433⟩,
  ⟨3409656,3703396⟩,
  ⟨3409615,3703358⟩,
  ⟨3409573,3703320⟩,
  ⟨3409531,3703283⟩,
  ⟨3409489,3703245⟩,
  ⟨3409447,3703207⟩,
  ⟨3409405,3703170⟩,
  ⟨3409363,3703132⟩,
  ⟨3409321,3703094⟩
]

theorem screenA294200Block13440_13472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13440 screenA294200Boundary13472 screenA294200Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13440 screenA294200Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13472_13504 : List CellEndpoint := [
  ⟨3409279,3703057⟩,
  ⟨3409237,3703019⟩,
  ⟨3409195,3702981⟩,
  ⟨3409153,3702944⟩,
  ⟨3409111,3702906⟩,
  ⟨3409069,3702868⟩,
  ⟨3409028,3702831⟩,
  ⟨3408986,3702793⟩,
  ⟨3408944,3702756⟩,
  ⟨3408902,3702718⟩,
  ⟨3408860,3702680⟩,
  ⟨3408818,3702643⟩,
  ⟨3408776,3702605⟩,
  ⟨3408734,3702567⟩,
  ⟨3408692,3702530⟩,
  ⟨3408650,3702492⟩,
  ⟨3408609,3702455⟩,
  ⟨3408567,3702417⟩,
  ⟨3408525,3702379⟩,
  ⟨3408483,3702342⟩,
  ⟨3408441,3702304⟩,
  ⟨3408399,3702267⟩,
  ⟨3408357,3702229⟩,
  ⟨3408315,3702191⟩,
  ⟨3408274,3702154⟩,
  ⟨3408232,3702116⟩,
  ⟨3408190,3702079⟩,
  ⟨3408148,3702041⟩,
  ⟨3408106,3702004⟩,
  ⟨3408064,3701966⟩,
  ⟨3408022,3701928⟩,
  ⟨3407981,3701891⟩
]

theorem screenA294200Block13472_13504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13472 screenA294200Boundary13504 screenA294200Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13472 screenA294200Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13504_13536 : List CellEndpoint := [
  ⟨3407939,3701853⟩,
  ⟨3407897,3701816⟩,
  ⟨3407855,3701778⟩,
  ⟨3407813,3701741⟩,
  ⟨3407771,3701703⟩,
  ⟨3407730,3701665⟩,
  ⟨3407688,3701628⟩,
  ⟨3407646,3701590⟩,
  ⟨3407604,3701553⟩,
  ⟨3407562,3701515⟩,
  ⟨3407520,3701478⟩,
  ⟨3407479,3701440⟩,
  ⟨3407437,3701403⟩,
  ⟨3407395,3701365⟩,
  ⟨3407353,3701328⟩,
  ⟨3407311,3701290⟩,
  ⟨3407270,3701252⟩,
  ⟨3407228,3701215⟩,
  ⟨3407186,3701177⟩,
  ⟨3407144,3701140⟩,
  ⟨3407102,3701102⟩,
  ⟨3407061,3701065⟩,
  ⟨3407019,3701027⟩,
  ⟨3406977,3700990⟩,
  ⟨3406935,3700952⟩,
  ⟨3406893,3700915⟩,
  ⟨3406852,3700877⟩,
  ⟨3406810,3700840⟩,
  ⟨3406768,3700802⟩,
  ⟨3406726,3700765⟩,
  ⟨3406685,3700727⟩,
  ⟨3406643,3700690⟩
]

theorem screenA294200Block13504_13536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13504 screenA294200Boundary13536 screenA294200Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13504 screenA294200Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13536_13568 : List CellEndpoint := [
  ⟨3406601,3700652⟩,
  ⟨3406559,3700615⟩,
  ⟨3406517,3700577⟩,
  ⟨3406476,3700540⟩,
  ⟨3406434,3700502⟩,
  ⟨3406392,3700465⟩,
  ⟨3406350,3700427⟩,
  ⟨3406309,3700390⟩,
  ⟨3406267,3700352⟩,
  ⟨3406225,3700315⟩,
  ⟨3406183,3700278⟩,
  ⟨3406142,3700240⟩,
  ⟨3406100,3700203⟩,
  ⟨3406058,3700165⟩,
  ⟨3406017,3700128⟩,
  ⟨3405975,3700090⟩,
  ⟨3405933,3700053⟩,
  ⟨3405891,3700015⟩,
  ⟨3405850,3699978⟩,
  ⟨3405808,3699940⟩,
  ⟨3405766,3699903⟩,
  ⟨3405724,3699866⟩,
  ⟨3405683,3699828⟩,
  ⟨3405641,3699791⟩,
  ⟨3405599,3699753⟩,
  ⟨3405558,3699716⟩,
  ⟨3405516,3699678⟩,
  ⟨3405474,3699641⟩,
  ⟨3405432,3699603⟩,
  ⟨3405391,3699566⟩,
  ⟨3405349,3699529⟩,
  ⟨3405307,3699491⟩
]

theorem screenA294200Block13536_13568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13536 screenA294200Boundary13568 screenA294200Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13536 screenA294200Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13568_13600 : List CellEndpoint := [
  ⟨3405266,3699454⟩,
  ⟨3405224,3699416⟩,
  ⟨3405182,3699379⟩,
  ⟨3405141,3699342⟩,
  ⟨3405099,3699304⟩,
  ⟨3405057,3699267⟩,
  ⟨3405015,3699229⟩,
  ⟨3404974,3699192⟩,
  ⟨3404932,3699155⟩,
  ⟨3404890,3699117⟩,
  ⟨3404849,3699080⟩,
  ⟨3404807,3699042⟩,
  ⟨3404765,3699005⟩,
  ⟨3404724,3698968⟩,
  ⟨3404682,3698930⟩,
  ⟨3404640,3698893⟩,
  ⟨3404599,3698856⟩,
  ⟨3404557,3698818⟩,
  ⟨3404515,3698781⟩,
  ⟨3404474,3698743⟩,
  ⟨3404432,3698706⟩,
  ⟨3404391,3698669⟩,
  ⟨3404349,3698631⟩,
  ⟨3404307,3698594⟩,
  ⟨3404266,3698557⟩,
  ⟨3404224,3698519⟩,
  ⟨3404182,3698482⟩,
  ⟨3404141,3698445⟩,
  ⟨3404099,3698407⟩,
  ⟨3404057,3698370⟩,
  ⟨3404016,3698333⟩,
  ⟨3403974,3698295⟩
]

theorem screenA294200Block13568_13600 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13568 screenA294200Boundary13600 screenA294200Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13568 screenA294200Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13600_13632 : List CellEndpoint := [
  ⟨3403933,3698258⟩,
  ⟨3403891,3698221⟩,
  ⟨3403849,3698183⟩,
  ⟨3403808,3698146⟩,
  ⟨3403766,3698109⟩,
  ⟨3403724,3698071⟩,
  ⟨3403683,3698034⟩,
  ⟨3403641,3697997⟩,
  ⟨3403600,3697959⟩,
  ⟨3403558,3697922⟩,
  ⟨3403516,3697885⟩,
  ⟨3403475,3697847⟩,
  ⟨3403433,3697810⟩,
  ⟨3403392,3697773⟩,
  ⟨3403350,3697735⟩,
  ⟨3403308,3697698⟩,
  ⟨3403267,3697661⟩,
  ⟨3403225,3697623⟩,
  ⟨3403184,3697586⟩,
  ⟨3403142,3697549⟩,
  ⟨3403101,3697512⟩,
  ⟨3403059,3697474⟩,
  ⟨3403017,3697437⟩,
  ⟨3402976,3697400⟩,
  ⟨3402934,3697362⟩,
  ⟨3402893,3697325⟩,
  ⟨3402851,3697288⟩,
  ⟨3402810,3697251⟩,
  ⟨3402768,3697213⟩,
  ⟨3402727,3697176⟩,
  ⟨3402685,3697139⟩,
  ⟨3402643,3697102⟩
]

theorem screenA294200Block13600_13632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13600 screenA294200Boundary13632 screenA294200Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13600 screenA294200Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13632_13664 : List CellEndpoint := [
  ⟨3402602,3697064⟩,
  ⟨3402560,3697027⟩,
  ⟨3402519,3696990⟩,
  ⟨3402477,3696953⟩,
  ⟨3402436,3696915⟩,
  ⟨3402394,3696878⟩,
  ⟨3402353,3696841⟩,
  ⟨3402311,3696804⟩,
  ⟨3402270,3696766⟩,
  ⟨3402228,3696729⟩,
  ⟨3402187,3696692⟩,
  ⟨3402145,3696655⟩,
  ⟨3402104,3696617⟩,
  ⟨3402062,3696580⟩,
  ⟨3402020,3696543⟩,
  ⟨3401979,3696506⟩,
  ⟨3401937,3696468⟩,
  ⟨3401896,3696431⟩,
  ⟨3401854,3696394⟩,
  ⟨3401813,3696357⟩,
  ⟨3401771,3696320⟩,
  ⟨3401730,3696282⟩,
  ⟨3401688,3696245⟩,
  ⟨3401647,3696208⟩,
  ⟨3401606,3696171⟩,
  ⟨3401564,3696134⟩,
  ⟨3401523,3696096⟩,
  ⟨3401481,3696059⟩,
  ⟨3401440,3696022⟩,
  ⟨3401398,3695985⟩,
  ⟨3401357,3695948⟩,
  ⟨3401315,3695910⟩
]

theorem screenA294200Block13632_13664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13632 screenA294200Boundary13664 screenA294200Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13632 screenA294200Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13664_13696 : List CellEndpoint := [
  ⟨3401274,3695873⟩,
  ⟨3401232,3695836⟩,
  ⟨3401191,3695799⟩,
  ⟨3401149,3695762⟩,
  ⟨3401108,3695725⟩,
  ⟨3401066,3695687⟩,
  ⟨3401025,3695650⟩,
  ⟨3400983,3695613⟩,
  ⟨3400942,3695576⟩,
  ⟨3400901,3695539⟩,
  ⟨3400859,3695502⟩,
  ⟨3400818,3695464⟩,
  ⟨3400776,3695427⟩,
  ⟨3400735,3695390⟩,
  ⟨3400693,3695353⟩,
  ⟨3400652,3695316⟩,
  ⟨3400611,3695279⟩,
  ⟨3400569,3695242⟩,
  ⟨3400528,3695204⟩,
  ⟨3400486,3695167⟩,
  ⟨3400445,3695130⟩,
  ⟨3400403,3695093⟩,
  ⟨3400362,3695056⟩,
  ⟨3400321,3695019⟩,
  ⟨3400279,3694982⟩,
  ⟨3400238,3694944⟩,
  ⟨3400196,3694907⟩,
  ⟨3400155,3694870⟩,
  ⟨3400113,3694833⟩,
  ⟨3400072,3694796⟩,
  ⟨3400031,3694759⟩,
  ⟨3399989,3694722⟩
]

theorem screenA294200Block13664_13696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13664 screenA294200Boundary13696 screenA294200Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13664 screenA294200Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13696_13728 : List CellEndpoint := [
  ⟨3399948,3694685⟩,
  ⟨3399906,3694648⟩,
  ⟨3399865,3694610⟩,
  ⟨3399824,3694573⟩,
  ⟨3399782,3694536⟩,
  ⟨3399741,3694499⟩,
  ⟨3399699,3694462⟩,
  ⟨3399658,3694425⟩,
  ⟨3399617,3694388⟩,
  ⟨3399575,3694351⟩,
  ⟨3399534,3694314⟩,
  ⟨3399493,3694277⟩,
  ⟨3399451,3694240⟩,
  ⟨3399410,3694202⟩,
  ⟨3399369,3694165⟩,
  ⟨3399327,3694128⟩,
  ⟨3399286,3694091⟩,
  ⟨3399244,3694054⟩,
  ⟨3399203,3694017⟩,
  ⟨3399162,3693980⟩,
  ⟨3399120,3693943⟩,
  ⟨3399079,3693906⟩,
  ⟨3399038,3693869⟩,
  ⟨3398996,3693832⟩,
  ⟨3398955,3693795⟩,
  ⟨3398914,3693758⟩,
  ⟨3398872,3693721⟩,
  ⟨3398831,3693684⟩,
  ⟨3398790,3693647⟩,
  ⟨3398748,3693610⟩,
  ⟨3398707,3693573⟩,
  ⟨3398666,3693536⟩
]

theorem screenA294200Block13696_13728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13696 screenA294200Boundary13728 screenA294200Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13696 screenA294200Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13728_13760 : List CellEndpoint := [
  ⟨3398624,3693498⟩,
  ⟨3398583,3693461⟩,
  ⟨3398542,3693424⟩,
  ⟨3398500,3693387⟩,
  ⟨3398459,3693350⟩,
  ⟨3398418,3693313⟩,
  ⟨3398376,3693276⟩,
  ⟨3398335,3693239⟩,
  ⟨3398294,3693202⟩,
  ⟨3398253,3693165⟩,
  ⟨3398211,3693128⟩,
  ⟨3398170,3693091⟩,
  ⟨3398129,3693054⟩,
  ⟨3398087,3693017⟩,
  ⟨3398046,3692980⟩,
  ⟨3398005,3692943⟩,
  ⟨3397964,3692906⟩,
  ⟨3397922,3692869⟩,
  ⟨3397881,3692832⟩,
  ⟨3397840,3692795⟩,
  ⟨3397798,3692758⟩,
  ⟨3397757,3692721⟩,
  ⟨3397716,3692684⟩,
  ⟨3397675,3692647⟩,
  ⟨3397633,3692610⟩,
  ⟨3397592,3692573⟩,
  ⟨3397551,3692536⟩,
  ⟨3397510,3692500⟩,
  ⟨3397468,3692463⟩,
  ⟨3397427,3692426⟩,
  ⟨3397386,3692389⟩,
  ⟨3397345,3692352⟩
]

theorem screenA294200Block13728_13760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13728 screenA294200Boundary13760 screenA294200Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13728 screenA294200Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13760_13792 : List CellEndpoint := [
  ⟨3397303,3692315⟩,
  ⟨3397262,3692278⟩,
  ⟨3397221,3692241⟩,
  ⟨3397180,3692204⟩,
  ⟨3397138,3692167⟩,
  ⟨3397097,3692130⟩,
  ⟨3397056,3692093⟩,
  ⟨3397015,3692056⟩,
  ⟨3396973,3692019⟩,
  ⟨3396932,3691982⟩,
  ⟨3396891,3691945⟩,
  ⟨3396850,3691908⟩,
  ⟨3396808,3691871⟩,
  ⟨3396767,3691835⟩,
  ⟨3396726,3691798⟩,
  ⟨3396685,3691761⟩,
  ⟨3396644,3691724⟩,
  ⟨3396602,3691687⟩,
  ⟨3396561,3691650⟩,
  ⟨3396520,3691613⟩,
  ⟨3396479,3691576⟩,
  ⟨3396438,3691539⟩,
  ⟨3396396,3691502⟩,
  ⟨3396355,3691465⟩,
  ⟨3396314,3691428⟩,
  ⟨3396273,3691392⟩,
  ⟨3396232,3691355⟩,
  ⟨3396190,3691318⟩,
  ⟨3396149,3691281⟩,
  ⟨3396108,3691244⟩,
  ⟨3396067,3691207⟩,
  ⟨3396026,3691170⟩
]

theorem screenA294200Block13760_13792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13760 screenA294200Boundary13792 screenA294200Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13760 screenA294200Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13792_13824 : List CellEndpoint := [
  ⟨3395985,3691133⟩,
  ⟨3395943,3691096⟩,
  ⟨3395902,3691060⟩,
  ⟨3395861,3691023⟩,
  ⟨3395820,3690986⟩,
  ⟨3395779,3690949⟩,
  ⟨3395738,3690912⟩,
  ⟨3395696,3690875⟩,
  ⟨3395655,3690838⟩,
  ⟨3395614,3690802⟩,
  ⟨3395573,3690765⟩,
  ⟨3395532,3690728⟩,
  ⟨3395491,3690691⟩,
  ⟨3395449,3690654⟩,
  ⟨3395408,3690617⟩,
  ⟨3395367,3690580⟩,
  ⟨3395326,3690544⟩,
  ⟨3395285,3690507⟩,
  ⟨3395244,3690470⟩,
  ⟨3395203,3690433⟩,
  ⟨3395161,3690396⟩,
  ⟨3395120,3690359⟩,
  ⟨3395079,3690323⟩,
  ⟨3395038,3690286⟩,
  ⟨3394997,3690249⟩,
  ⟨3394956,3690212⟩,
  ⟨3394915,3690175⟩,
  ⟨3394874,3690138⟩,
  ⟨3394833,3690102⟩,
  ⟨3394791,3690065⟩,
  ⟨3394750,3690028⟩,
  ⟨3394709,3689991⟩
]

theorem screenA294200Block13792_13824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13792 screenA294200Boundary13824 screenA294200Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 13792 screenA294200Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows13312_13376 : List CellEndpoint := screenA294200Rows13312_13344++screenA294200Rows13344_13376
theorem screenA294200Block13312_13376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary13376 screenA294200Rows13312_13376 :=
  screenA294200Block13312_13344.append screenA294200Block13344_13376

def screenA294200Rows13376_13440 : List CellEndpoint := screenA294200Rows13376_13408++screenA294200Rows13408_13440
theorem screenA294200Block13376_13440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13376 screenA294200Boundary13440 screenA294200Rows13376_13440 :=
  screenA294200Block13376_13408.append screenA294200Block13408_13440

def screenA294200Rows13312_13440 : List CellEndpoint := screenA294200Rows13312_13376++screenA294200Rows13376_13440
theorem screenA294200Block13312_13440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary13440 screenA294200Rows13312_13440 :=
  screenA294200Block13312_13376.append screenA294200Block13376_13440

def screenA294200Rows13440_13504 : List CellEndpoint := screenA294200Rows13440_13472++screenA294200Rows13472_13504
theorem screenA294200Block13440_13504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13440 screenA294200Boundary13504 screenA294200Rows13440_13504 :=
  screenA294200Block13440_13472.append screenA294200Block13472_13504

def screenA294200Rows13504_13568 : List CellEndpoint := screenA294200Rows13504_13536++screenA294200Rows13536_13568
theorem screenA294200Block13504_13568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13504 screenA294200Boundary13568 screenA294200Rows13504_13568 :=
  screenA294200Block13504_13536.append screenA294200Block13536_13568

def screenA294200Rows13440_13568 : List CellEndpoint := screenA294200Rows13440_13504++screenA294200Rows13504_13568
theorem screenA294200Block13440_13568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13440 screenA294200Boundary13568 screenA294200Rows13440_13568 :=
  screenA294200Block13440_13504.append screenA294200Block13504_13568

def screenA294200Rows13312_13568 : List CellEndpoint := screenA294200Rows13312_13440++screenA294200Rows13440_13568
theorem screenA294200Block13312_13568 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary13568 screenA294200Rows13312_13568 :=
  screenA294200Block13312_13440.append screenA294200Block13440_13568

def screenA294200Rows13568_13632 : List CellEndpoint := screenA294200Rows13568_13600++screenA294200Rows13600_13632
theorem screenA294200Block13568_13632 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13568 screenA294200Boundary13632 screenA294200Rows13568_13632 :=
  screenA294200Block13568_13600.append screenA294200Block13600_13632

def screenA294200Rows13632_13696 : List CellEndpoint := screenA294200Rows13632_13664++screenA294200Rows13664_13696
theorem screenA294200Block13632_13696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13632 screenA294200Boundary13696 screenA294200Rows13632_13696 :=
  screenA294200Block13632_13664.append screenA294200Block13664_13696

def screenA294200Rows13568_13696 : List CellEndpoint := screenA294200Rows13568_13632++screenA294200Rows13632_13696
theorem screenA294200Block13568_13696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13568 screenA294200Boundary13696 screenA294200Rows13568_13696 :=
  screenA294200Block13568_13632.append screenA294200Block13632_13696

def screenA294200Rows13696_13760 : List CellEndpoint := screenA294200Rows13696_13728++screenA294200Rows13728_13760
theorem screenA294200Block13696_13760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13696 screenA294200Boundary13760 screenA294200Rows13696_13760 :=
  screenA294200Block13696_13728.append screenA294200Block13728_13760

def screenA294200Rows13760_13824 : List CellEndpoint := screenA294200Rows13760_13792++screenA294200Rows13792_13824
theorem screenA294200Block13760_13824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13760 screenA294200Boundary13824 screenA294200Rows13760_13824 :=
  screenA294200Block13760_13792.append screenA294200Block13792_13824

def screenA294200Rows13696_13824 : List CellEndpoint := screenA294200Rows13696_13760++screenA294200Rows13760_13824
theorem screenA294200Block13696_13824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13696 screenA294200Boundary13824 screenA294200Rows13696_13824 :=
  screenA294200Block13696_13760.append screenA294200Block13760_13824

def screenA294200Rows13568_13824 : List CellEndpoint := screenA294200Rows13568_13696++screenA294200Rows13696_13824
theorem screenA294200Block13568_13824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13568 screenA294200Boundary13824 screenA294200Rows13568_13824 :=
  screenA294200Block13568_13696.append screenA294200Block13696_13824

def screenA294200Rows13312_13824 : List CellEndpoint := screenA294200Rows13312_13568++screenA294200Rows13568_13824
theorem screenA294200Block13312_13824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary13312 screenA294200Boundary13824 screenA294200Rows13312_13824 :=
  screenA294200Block13312_13568.append screenA294200Block13568_13824

end V8.RealModel.ScreenGrid
