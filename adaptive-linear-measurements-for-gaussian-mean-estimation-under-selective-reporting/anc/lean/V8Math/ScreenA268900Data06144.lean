import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows06144_06176 : List CellEndpoint := [
  ⟨3798352,4062622⟩,
  ⟨3798272,4062546⟩,
  ⟨3798191,4062470⟩,
  ⟨3798110,4062394⟩,
  ⟨3798029,4062318⟩,
  ⟨3797949,4062243⟩,
  ⟨3797868,4062167⟩,
  ⟨3797787,4062091⟩,
  ⟨3797707,4062015⟩,
  ⟨3797626,4061939⟩,
  ⟨3797545,4061863⟩,
  ⟨3797465,4061787⟩,
  ⟨3797384,4061711⟩,
  ⟨3797303,4061636⟩,
  ⟨3797223,4061560⟩,
  ⟨3797142,4061484⟩,
  ⟨3797062,4061408⟩,
  ⟨3796981,4061332⟩,
  ⟨3796900,4061257⟩,
  ⟨3796820,4061181⟩,
  ⟨3796739,4061105⟩,
  ⟨3796659,4061029⟩,
  ⟨3796578,4060954⟩,
  ⟨3796498,4060878⟩,
  ⟨3796417,4060802⟩,
  ⟨3796337,4060727⟩,
  ⟨3796256,4060651⟩,
  ⟨3796176,4060575⟩,
  ⟨3796095,4060500⟩,
  ⟨3796015,4060424⟩,
  ⟨3795934,4060348⟩,
  ⟨3795854,4060273⟩
]

theorem screenA268900Block06144_06176 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06144 screenA268900Boundary06176 screenA268900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6144 screenA268900Rows06144_06176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06176_06208 : List CellEndpoint := [
  ⟨3795774,4060197⟩,
  ⟨3795693,4060121⟩,
  ⟨3795613,4060046⟩,
  ⟨3795532,4059970⟩,
  ⟨3795452,4059895⟩,
  ⟨3795372,4059819⟩,
  ⟨3795291,4059744⟩,
  ⟨3795211,4059668⟩,
  ⟨3795131,4059593⟩,
  ⟨3795050,4059517⟩,
  ⟨3794970,4059442⟩,
  ⟨3794890,4059366⟩,
  ⟨3794810,4059291⟩,
  ⟨3794729,4059215⟩,
  ⟨3794649,4059140⟩,
  ⟨3794569,4059064⟩,
  ⟨3794489,4058989⟩,
  ⟨3794408,4058913⟩,
  ⟨3794328,4058838⟩,
  ⟨3794248,4058762⟩,
  ⟨3794168,4058687⟩,
  ⟨3794088,4058612⟩,
  ⟨3794008,4058536⟩,
  ⟨3793927,4058461⟩,
  ⟨3793847,4058386⟩,
  ⟨3793767,4058310⟩,
  ⟨3793687,4058235⟩,
  ⟨3793607,4058160⟩,
  ⟨3793527,4058084⟩,
  ⟨3793447,4058009⟩,
  ⟨3793367,4057934⟩,
  ⟨3793287,4057858⟩
]

theorem screenA268900Block06176_06208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06176 screenA268900Boundary06208 screenA268900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6176 screenA268900Rows06176_06208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06208_06240 : List CellEndpoint := [
  ⟨3793207,4057783⟩,
  ⟨3793127,4057708⟩,
  ⟨3793046,4057633⟩,
  ⟨3792966,4057557⟩,
  ⟨3792886,4057482⟩,
  ⟨3792806,4057407⟩,
  ⟨3792727,4057332⟩,
  ⟨3792647,4057257⟩,
  ⟨3792567,4057181⟩,
  ⟨3792487,4057106⟩,
  ⟨3792407,4057031⟩,
  ⟨3792327,4056956⟩,
  ⟨3792247,4056881⟩,
  ⟨3792167,4056806⟩,
  ⟨3792087,4056731⟩,
  ⟨3792007,4056656⟩,
  ⟨3791927,4056580⟩,
  ⟨3791847,4056505⟩,
  ⟨3791768,4056430⟩,
  ⟨3791688,4056355⟩,
  ⟨3791608,4056280⟩,
  ⟨3791528,4056205⟩,
  ⟨3791448,4056130⟩,
  ⟨3791369,4056055⟩,
  ⟨3791289,4055980⟩,
  ⟨3791209,4055905⟩,
  ⟨3791129,4055830⟩,
  ⟨3791050,4055755⟩,
  ⟨3790970,4055680⟩,
  ⟨3790890,4055605⟩,
  ⟨3790810,4055530⟩,
  ⟨3790731,4055455⟩
]

theorem screenA268900Block06208_06240 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06208 screenA268900Boundary06240 screenA268900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6208 screenA268900Rows06208_06240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06240_06272 : List CellEndpoint := [
  ⟨3790651,4055380⟩,
  ⟨3790571,4055306⟩,
  ⟨3790492,4055231⟩,
  ⟨3790412,4055156⟩,
  ⟨3790332,4055081⟩,
  ⟨3790253,4055006⟩,
  ⟨3790173,4054931⟩,
  ⟨3790093,4054856⟩,
  ⟨3790014,4054781⟩,
  ⟨3789934,4054707⟩,
  ⟨3789855,4054632⟩,
  ⟨3789775,4054557⟩,
  ⟨3789696,4054482⟩,
  ⟨3789616,4054407⟩,
  ⟨3789536,4054333⟩,
  ⟨3789457,4054258⟩,
  ⟨3789377,4054183⟩,
  ⟨3789298,4054108⟩,
  ⟨3789218,4054034⟩,
  ⟨3789139,4053959⟩,
  ⟨3789060,4053884⟩,
  ⟨3788980,4053810⟩,
  ⟨3788901,4053735⟩,
  ⟨3788821,4053660⟩,
  ⟨3788742,4053586⟩,
  ⟨3788662,4053511⟩,
  ⟨3788583,4053436⟩,
  ⟨3788504,4053362⟩,
  ⟨3788424,4053287⟩,
  ⟨3788345,4053212⟩,
  ⟨3788265,4053138⟩,
  ⟨3788186,4053063⟩
]

theorem screenA268900Block06240_06272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06240 screenA268900Boundary06272 screenA268900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6240 screenA268900Rows06240_06272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06272_06304 : List CellEndpoint := [
  ⟨3788107,4052989⟩,
  ⟨3788027,4052914⟩,
  ⟨3787948,4052840⟩,
  ⟨3787869,4052765⟩,
  ⟨3787790,4052690⟩,
  ⟨3787710,4052616⟩,
  ⟨3787631,4052541⟩,
  ⟨3787552,4052467⟩,
  ⟨3787473,4052392⟩,
  ⟨3787393,4052318⟩,
  ⟨3787314,4052243⟩,
  ⟨3787235,4052169⟩,
  ⟨3787156,4052095⟩,
  ⟨3787076,4052020⟩,
  ⟨3786997,4051946⟩,
  ⟨3786918,4051871⟩,
  ⟨3786839,4051797⟩,
  ⟨3786760,4051723⟩,
  ⟨3786681,4051648⟩,
  ⟨3786602,4051574⟩,
  ⟨3786522,4051499⟩,
  ⟨3786443,4051425⟩,
  ⟨3786364,4051351⟩,
  ⟨3786285,4051276⟩,
  ⟨3786206,4051202⟩,
  ⟨3786127,4051128⟩,
  ⟨3786048,4051053⟩,
  ⟨3785969,4050979⟩,
  ⟨3785890,4050905⟩,
  ⟨3785811,4050831⟩,
  ⟨3785732,4050756⟩,
  ⟨3785653,4050682⟩
]

theorem screenA268900Block06272_06304 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06272 screenA268900Boundary06304 screenA268900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6272 screenA268900Rows06272_06304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06304_06336 : List CellEndpoint := [
  ⟨3785574,4050608⟩,
  ⟨3785495,4050534⟩,
  ⟨3785416,4050459⟩,
  ⟨3785337,4050385⟩,
  ⟨3785258,4050311⟩,
  ⟨3785179,4050237⟩,
  ⟨3785100,4050163⟩,
  ⟨3785021,4050088⟩,
  ⟨3784943,4050014⟩,
  ⟨3784864,4049940⟩,
  ⟨3784785,4049866⟩,
  ⟨3784706,4049792⟩,
  ⟨3784627,4049718⟩,
  ⟨3784548,4049644⟩,
  ⟨3784469,4049570⟩,
  ⟨3784391,4049496⟩,
  ⟨3784312,4049421⟩,
  ⟨3784233,4049347⟩,
  ⟨3784154,4049273⟩,
  ⟨3784075,4049199⟩,
  ⟨3783997,4049125⟩,
  ⟨3783918,4049051⟩,
  ⟨3783839,4048977⟩,
  ⟨3783760,4048903⟩,
  ⟨3783682,4048829⟩,
  ⟨3783603,4048755⟩,
  ⟨3783524,4048681⟩,
  ⟨3783446,4048607⟩,
  ⟨3783367,4048533⟩,
  ⟨3783288,4048460⟩,
  ⟨3783210,4048386⟩,
  ⟨3783131,4048312⟩
]

theorem screenA268900Block06304_06336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06304 screenA268900Boundary06336 screenA268900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6304 screenA268900Rows06304_06336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06336_06368 : List CellEndpoint := [
  ⟨3783052,4048238⟩,
  ⟨3782974,4048164⟩,
  ⟨3782895,4048090⟩,
  ⟨3782817,4048016⟩,
  ⟨3782738,4047942⟩,
  ⟨3782659,4047868⟩,
  ⟨3782581,4047795⟩,
  ⟨3782502,4047721⟩,
  ⟨3782424,4047647⟩,
  ⟨3782345,4047573⟩,
  ⟨3782267,4047499⟩,
  ⟨3782188,4047426⟩,
  ⟨3782110,4047352⟩,
  ⟨3782031,4047278⟩,
  ⟨3781953,4047204⟩,
  ⟨3781874,4047131⟩,
  ⟨3781796,4047057⟩,
  ⟨3781717,4046983⟩,
  ⟨3781639,4046909⟩,
  ⟨3781560,4046836⟩,
  ⟨3781482,4046762⟩,
  ⟨3781404,4046688⟩,
  ⟨3781325,4046615⟩,
  ⟨3781247,4046541⟩,
  ⟨3781168,4046467⟩,
  ⟨3781090,4046394⟩,
  ⟨3781012,4046320⟩,
  ⟨3780933,4046246⟩,
  ⟨3780855,4046173⟩,
  ⟨3780777,4046099⟩,
  ⟨3780698,4046026⟩,
  ⟨3780620,4045952⟩
]

theorem screenA268900Block06336_06368 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06336 screenA268900Boundary06368 screenA268900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6336 screenA268900Rows06336_06368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06368_06400 : List CellEndpoint := [
  ⟨3780542,4045878⟩,
  ⟨3780464,4045805⟩,
  ⟨3780385,4045731⟩,
  ⟨3780307,4045658⟩,
  ⟨3780229,4045584⟩,
  ⟨3780151,4045511⟩,
  ⟨3780072,4045437⟩,
  ⟨3779994,4045364⟩,
  ⟨3779916,4045290⟩,
  ⟨3779838,4045217⟩,
  ⟨3779760,4045143⟩,
  ⟨3779681,4045070⟩,
  ⟨3779603,4044996⟩,
  ⟨3779525,4044923⟩,
  ⟨3779447,4044850⟩,
  ⟨3779369,4044776⟩,
  ⟨3779291,4044703⟩,
  ⟨3779213,4044629⟩,
  ⟨3779134,4044556⟩,
  ⟨3779056,4044483⟩,
  ⟨3778978,4044409⟩,
  ⟨3778900,4044336⟩,
  ⟨3778822,4044263⟩,
  ⟨3778744,4044189⟩,
  ⟨3778666,4044116⟩,
  ⟨3778588,4044043⟩,
  ⟨3778510,4043969⟩,
  ⟨3778432,4043896⟩,
  ⟨3778354,4043823⟩,
  ⟨3778276,4043749⟩,
  ⟨3778198,4043676⟩,
  ⟨3778120,4043603⟩
]

theorem screenA268900Block06368_06400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06368 screenA268900Boundary06400 screenA268900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6368 screenA268900Rows06368_06400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06144_06208 : List CellEndpoint := screenA268900Rows06144_06176++screenA268900Rows06176_06208
theorem screenA268900Block06144_06208 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06144 screenA268900Boundary06208 screenA268900Rows06144_06208 :=
  screenA268900Block06144_06176.append screenA268900Block06176_06208

def screenA268900Rows06208_06272 : List CellEndpoint := screenA268900Rows06208_06240++screenA268900Rows06240_06272
theorem screenA268900Block06208_06272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06208 screenA268900Boundary06272 screenA268900Rows06208_06272 :=
  screenA268900Block06208_06240.append screenA268900Block06240_06272

def screenA268900Rows06144_06272 : List CellEndpoint := screenA268900Rows06144_06208++screenA268900Rows06208_06272
theorem screenA268900Block06144_06272 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06144 screenA268900Boundary06272 screenA268900Rows06144_06272 :=
  screenA268900Block06144_06208.append screenA268900Block06208_06272

def screenA268900Rows06272_06336 : List CellEndpoint := screenA268900Rows06272_06304++screenA268900Rows06304_06336
theorem screenA268900Block06272_06336 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06272 screenA268900Boundary06336 screenA268900Rows06272_06336 :=
  screenA268900Block06272_06304.append screenA268900Block06304_06336

def screenA268900Rows06336_06400 : List CellEndpoint := screenA268900Rows06336_06368++screenA268900Rows06368_06400
theorem screenA268900Block06336_06400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06336 screenA268900Boundary06400 screenA268900Rows06336_06400 :=
  screenA268900Block06336_06368.append screenA268900Block06368_06400

def screenA268900Rows06272_06400 : List CellEndpoint := screenA268900Rows06272_06336++screenA268900Rows06336_06400
theorem screenA268900Block06272_06400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06272 screenA268900Boundary06400 screenA268900Rows06272_06400 :=
  screenA268900Block06272_06336.append screenA268900Block06336_06400

def screenA268900Rows06144_06400 : List CellEndpoint := screenA268900Rows06144_06272++screenA268900Rows06272_06400
theorem screenA268900Block06144_06400 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06144 screenA268900Boundary06400 screenA268900Rows06144_06400 :=
  screenA268900Block06144_06272.append screenA268900Block06272_06400

end V8.RealModel.ScreenGrid
