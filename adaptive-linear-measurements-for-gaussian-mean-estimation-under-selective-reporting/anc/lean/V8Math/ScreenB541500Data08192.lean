import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows08192_08224 : List CellEndpoint := [
  ⟨3840184,4102373⟩,
  ⟨3840123,4102316⟩,
  ⟨3840063,4102260⟩,
  ⟨3840003,4102203⟩,
  ⟨3839942,4102147⟩,
  ⟨3839882,4102090⟩,
  ⟨3839822,4102034⟩,
  ⟨3839762,4101977⟩,
  ⟨3839701,4101921⟩,
  ⟨3839641,4101865⟩,
  ⟨3839581,4101808⟩,
  ⟨3839521,4101752⟩,
  ⟨3839461,4101695⟩,
  ⟨3839400,4101639⟩,
  ⟨3839340,4101583⟩,
  ⟨3839280,4101526⟩,
  ⟨3839220,4101470⟩,
  ⟨3839159,4101413⟩,
  ⟨3839099,4101357⟩,
  ⟨3839039,4101301⟩,
  ⟨3838979,4101244⟩,
  ⟨3838919,4101188⟩,
  ⟨3838859,4101132⟩,
  ⟨3838798,4101075⟩,
  ⟨3838738,4101019⟩,
  ⟨3838678,4100963⟩,
  ⟨3838618,4100906⟩,
  ⟨3838558,4100850⟩,
  ⟨3838498,4100794⟩,
  ⟨3838438,4100738⟩,
  ⟨3838378,4100681⟩,
  ⟨3838317,4100625⟩
]

theorem screenB541500Block08192_08224 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary08224 screenB541500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8192 screenB541500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08224_08256 : List CellEndpoint := [
  ⟨3838257,4100569⟩,
  ⟨3838197,4100512⟩,
  ⟨3838137,4100456⟩,
  ⟨3838077,4100400⟩,
  ⟨3838017,4100344⟩,
  ⟨3837957,4100287⟩,
  ⟨3837897,4100231⟩,
  ⟨3837837,4100175⟩,
  ⟨3837777,4100119⟩,
  ⟨3837717,4100062⟩,
  ⟨3837657,4100006⟩,
  ⟨3837596,4099950⟩,
  ⟨3837536,4099894⟩,
  ⟨3837476,4099838⟩,
  ⟨3837416,4099781⟩,
  ⟨3837356,4099725⟩,
  ⟨3837296,4099669⟩,
  ⟨3837236,4099613⟩,
  ⟨3837176,4099557⟩,
  ⟨3837116,4099501⟩,
  ⟨3837056,4099444⟩,
  ⟨3836996,4099388⟩,
  ⟨3836936,4099332⟩,
  ⟨3836876,4099276⟩,
  ⟨3836816,4099220⟩,
  ⟨3836756,4099164⟩,
  ⟨3836696,4099108⟩,
  ⟨3836637,4099052⟩,
  ⟨3836577,4098995⟩,
  ⟨3836517,4098939⟩,
  ⟨3836457,4098883⟩,
  ⟨3836397,4098827⟩
]

theorem screenB541500Block08224_08256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08224 screenB541500Boundary08256 screenB541500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8224 screenB541500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08256_08288 : List CellEndpoint := [
  ⟨3836337,4098771⟩,
  ⟨3836277,4098715⟩,
  ⟨3836217,4098659⟩,
  ⟨3836157,4098603⟩,
  ⟨3836097,4098547⟩,
  ⟨3836037,4098491⟩,
  ⟨3835978,4098435⟩,
  ⟨3835918,4098379⟩,
  ⟨3835858,4098323⟩,
  ⟨3835798,4098267⟩,
  ⟨3835738,4098211⟩,
  ⟨3835678,4098155⟩,
  ⟨3835618,4098099⟩,
  ⟨3835559,4098043⟩,
  ⟨3835499,4097987⟩,
  ⟨3835439,4097931⟩,
  ⟨3835379,4097875⟩,
  ⟨3835319,4097819⟩,
  ⟨3835259,4097763⟩,
  ⟨3835200,4097707⟩,
  ⟨3835140,4097651⟩,
  ⟨3835080,4097595⟩,
  ⟨3835020,4097539⟩,
  ⟨3834961,4097483⟩,
  ⟨3834901,4097427⟩,
  ⟨3834841,4097371⟩,
  ⟨3834781,4097315⟩,
  ⟨3834722,4097259⟩,
  ⟨3834662,4097203⟩,
  ⟨3834602,4097147⟩,
  ⟨3834542,4097091⟩,
  ⟨3834483,4097036⟩
]

theorem screenB541500Block08256_08288 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08256 screenB541500Boundary08288 screenB541500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8256 screenB541500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08288_08320 : List CellEndpoint := [
  ⟨3834423,4096980⟩,
  ⟨3834363,4096924⟩,
  ⟨3834303,4096868⟩,
  ⟨3834244,4096812⟩,
  ⟨3834184,4096756⟩,
  ⟨3834124,4096700⟩,
  ⟨3834065,4096644⟩,
  ⟨3834005,4096589⟩,
  ⟨3833945,4096533⟩,
  ⟨3833886,4096477⟩,
  ⟨3833826,4096421⟩,
  ⟨3833766,4096365⟩,
  ⟨3833707,4096309⟩,
  ⟨3833647,4096254⟩,
  ⟨3833588,4096198⟩,
  ⟨3833528,4096142⟩,
  ⟨3833468,4096086⟩,
  ⟨3833409,4096031⟩,
  ⟨3833349,4095975⟩,
  ⟨3833290,4095919⟩,
  ⟨3833230,4095863⟩,
  ⟨3833170,4095807⟩,
  ⟨3833111,4095752⟩,
  ⟨3833051,4095696⟩,
  ⟨3832992,4095640⟩,
  ⟨3832932,4095584⟩,
  ⟨3832873,4095529⟩,
  ⟨3832813,4095473⟩,
  ⟨3832754,4095417⟩,
  ⟨3832694,4095362⟩,
  ⟨3832634,4095306⟩,
  ⟨3832575,4095250⟩
]

theorem screenB541500Block08288_08320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08288 screenB541500Boundary08320 screenB541500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8288 screenB541500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08320_08352 : List CellEndpoint := [
  ⟨3832515,4095194⟩,
  ⟨3832456,4095139⟩,
  ⟨3832396,4095083⟩,
  ⟨3832337,4095027⟩,
  ⟨3832277,4094972⟩,
  ⟨3832218,4094916⟩,
  ⟨3832158,4094860⟩,
  ⟨3832099,4094805⟩,
  ⟨3832040,4094749⟩,
  ⟨3831980,4094694⟩,
  ⟨3831921,4094638⟩,
  ⟨3831861,4094582⟩,
  ⟨3831802,4094527⟩,
  ⟨3831742,4094471⟩,
  ⟨3831683,4094415⟩,
  ⟨3831623,4094360⟩,
  ⟨3831564,4094304⟩,
  ⟨3831505,4094249⟩,
  ⟨3831445,4094193⟩,
  ⟨3831386,4094137⟩,
  ⟨3831326,4094082⟩,
  ⟨3831267,4094026⟩,
  ⟨3831208,4093971⟩,
  ⟨3831148,4093915⟩,
  ⟨3831089,4093860⟩,
  ⟨3831030,4093804⟩,
  ⟨3830970,4093749⟩,
  ⟨3830911,4093693⟩,
  ⟨3830851,4093637⟩,
  ⟨3830792,4093582⟩,
  ⟨3830733,4093526⟩,
  ⟨3830673,4093471⟩
]

theorem screenB541500Block08320_08352 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08320 screenB541500Boundary08352 screenB541500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8320 screenB541500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08352_08384 : List CellEndpoint := [
  ⟨3830614,4093415⟩,
  ⟨3830555,4093360⟩,
  ⟨3830495,4093304⟩,
  ⟨3830436,4093249⟩,
  ⟨3830377,4093194⟩,
  ⟨3830318,4093138⟩,
  ⟨3830258,4093083⟩,
  ⟨3830199,4093027⟩,
  ⟨3830140,4092972⟩,
  ⟨3830080,4092916⟩,
  ⟨3830021,4092861⟩,
  ⟨3829962,4092805⟩,
  ⟨3829903,4092750⟩,
  ⟨3829843,4092694⟩,
  ⟨3829784,4092639⟩,
  ⟨3829725,4092584⟩,
  ⟨3829666,4092528⟩,
  ⟨3829606,4092473⟩,
  ⟨3829547,4092417⟩,
  ⟨3829488,4092362⟩,
  ⟨3829429,4092307⟩,
  ⟨3829369,4092251⟩,
  ⟨3829310,4092196⟩,
  ⟨3829251,4092141⟩,
  ⟨3829192,4092085⟩,
  ⟨3829133,4092030⟩,
  ⟨3829074,4091974⟩,
  ⟨3829014,4091919⟩,
  ⟨3828955,4091864⟩,
  ⟨3828896,4091808⟩,
  ⟨3828837,4091753⟩,
  ⟨3828778,4091698⟩
]

theorem screenB541500Block08352_08384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08352 screenB541500Boundary08384 screenB541500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8352 screenB541500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08384_08416 : List CellEndpoint := [
  ⟨3828719,4091643⟩,
  ⟨3828659,4091587⟩,
  ⟨3828600,4091532⟩,
  ⟨3828541,4091477⟩,
  ⟨3828482,4091421⟩,
  ⟨3828423,4091366⟩,
  ⟨3828364,4091311⟩,
  ⟨3828305,4091256⟩,
  ⟨3828246,4091200⟩,
  ⟨3828187,4091145⟩,
  ⟨3828128,4091090⟩,
  ⟨3828068,4091034⟩,
  ⟨3828009,4090979⟩,
  ⟨3827950,4090924⟩,
  ⟨3827891,4090869⟩,
  ⟨3827832,4090814⟩,
  ⟨3827773,4090758⟩,
  ⟨3827714,4090703⟩,
  ⟨3827655,4090648⟩,
  ⟨3827596,4090593⟩,
  ⟨3827537,4090538⟩,
  ⟨3827478,4090482⟩,
  ⟨3827419,4090427⟩,
  ⟨3827360,4090372⟩,
  ⟨3827301,4090317⟩,
  ⟨3827242,4090262⟩,
  ⟨3827183,4090206⟩,
  ⟨3827124,4090151⟩,
  ⟨3827065,4090096⟩,
  ⟨3827006,4090041⟩,
  ⟨3826947,4089986⟩,
  ⟨3826888,4089931⟩
]

theorem screenB541500Block08384_08416 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08384 screenB541500Boundary08416 screenB541500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8384 screenB541500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08416_08448 : List CellEndpoint := [
  ⟨3826829,4089876⟩,
  ⟨3826770,4089821⟩,
  ⟨3826712,4089765⟩,
  ⟨3826653,4089710⟩,
  ⟨3826594,4089655⟩,
  ⟨3826535,4089600⟩,
  ⟨3826476,4089545⟩,
  ⟨3826417,4089490⟩,
  ⟨3826358,4089435⟩,
  ⟨3826299,4089380⟩,
  ⟨3826240,4089325⟩,
  ⟨3826181,4089270⟩,
  ⟨3826123,4089215⟩,
  ⟨3826064,4089160⟩,
  ⟨3826005,4089105⟩,
  ⟨3825946,4089050⟩,
  ⟨3825887,4088994⟩,
  ⟨3825828,4088939⟩,
  ⟨3825770,4088884⟩,
  ⟨3825711,4088829⟩,
  ⟨3825652,4088774⟩,
  ⟨3825593,4088719⟩,
  ⟨3825534,4088664⟩,
  ⟨3825475,4088609⟩,
  ⟨3825417,4088554⟩,
  ⟨3825358,4088499⟩,
  ⟨3825299,4088445⟩,
  ⟨3825240,4088390⟩,
  ⟨3825181,4088335⟩,
  ⟨3825123,4088280⟩,
  ⟨3825064,4088225⟩,
  ⟨3825005,4088170⟩
]

theorem screenB541500Block08416_08448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08416 screenB541500Boundary08448 screenB541500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8416 screenB541500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08448_08480 : List CellEndpoint := [
  ⟨3824946,4088115⟩,
  ⟨3824888,4088060⟩,
  ⟨3824829,4088005⟩,
  ⟨3824770,4087950⟩,
  ⟨3824711,4087895⟩,
  ⟨3824653,4087840⟩,
  ⟨3824594,4087785⟩,
  ⟨3824535,4087730⟩,
  ⟨3824477,4087676⟩,
  ⟨3824418,4087621⟩,
  ⟨3824359,4087566⟩,
  ⟨3824301,4087511⟩,
  ⟨3824242,4087456⟩,
  ⟨3824183,4087401⟩,
  ⟨3824124,4087346⟩,
  ⟨3824066,4087291⟩,
  ⟨3824007,4087237⟩,
  ⟨3823949,4087182⟩,
  ⟨3823890,4087127⟩,
  ⟨3823831,4087072⟩,
  ⟨3823773,4087017⟩,
  ⟨3823714,4086963⟩,
  ⟨3823655,4086908⟩,
  ⟨3823597,4086853⟩,
  ⟨3823538,4086798⟩,
  ⟨3823479,4086743⟩,
  ⟨3823421,4086689⟩,
  ⟨3823362,4086634⟩,
  ⟨3823304,4086579⟩,
  ⟨3823245,4086524⟩,
  ⟨3823187,4086469⟩,
  ⟨3823128,4086415⟩
]

theorem screenB541500Block08448_08480 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08448 screenB541500Boundary08480 screenB541500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8448 screenB541500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08480_08512 : List CellEndpoint := [
  ⟨3823069,4086360⟩,
  ⟨3823011,4086305⟩,
  ⟨3822952,4086250⟩,
  ⟨3822894,4086196⟩,
  ⟨3822835,4086141⟩,
  ⟨3822777,4086086⟩,
  ⟨3822718,4086032⟩,
  ⟨3822660,4085977⟩,
  ⟨3822601,4085922⟩,
  ⟨3822542,4085867⟩,
  ⟨3822484,4085813⟩,
  ⟨3822425,4085758⟩,
  ⟨3822367,4085703⟩,
  ⟨3822308,4085649⟩,
  ⟨3822250,4085594⟩,
  ⟨3822191,4085539⟩,
  ⟨3822133,4085485⟩,
  ⟨3822075,4085430⟩,
  ⟨3822016,4085375⟩,
  ⟨3821958,4085321⟩,
  ⟨3821899,4085266⟩,
  ⟨3821841,4085212⟩,
  ⟨3821782,4085157⟩,
  ⟨3821724,4085102⟩,
  ⟨3821665,4085048⟩,
  ⟨3821607,4084993⟩,
  ⟨3821549,4084938⟩,
  ⟨3821490,4084884⟩,
  ⟨3821432,4084829⟩,
  ⟨3821373,4084775⟩,
  ⟨3821315,4084720⟩,
  ⟨3821257,4084666⟩
]

theorem screenB541500Block08480_08512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08480 screenB541500Boundary08512 screenB541500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8480 screenB541500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08512_08544 : List CellEndpoint := [
  ⟨3821198,4084611⟩,
  ⟨3821140,4084556⟩,
  ⟨3821081,4084502⟩,
  ⟨3821023,4084447⟩,
  ⟨3820965,4084393⟩,
  ⟨3820906,4084338⟩,
  ⟨3820848,4084284⟩,
  ⟨3820790,4084229⟩,
  ⟨3820731,4084175⟩,
  ⟨3820673,4084120⟩,
  ⟨3820615,4084066⟩,
  ⟨3820556,4084011⟩,
  ⟨3820498,4083957⟩,
  ⟨3820440,4083902⟩,
  ⟨3820381,4083848⟩,
  ⟨3820323,4083793⟩,
  ⟨3820265,4083739⟩,
  ⟨3820207,4083684⟩,
  ⟨3820148,4083630⟩,
  ⟨3820090,4083575⟩,
  ⟨3820032,4083521⟩,
  ⟨3819973,4083466⟩,
  ⟨3819915,4083412⟩,
  ⟨3819857,4083358⟩,
  ⟨3819799,4083303⟩,
  ⟨3819740,4083249⟩,
  ⟨3819682,4083194⟩,
  ⟨3819624,4083140⟩,
  ⟨3819566,4083086⟩,
  ⟨3819508,4083031⟩,
  ⟨3819449,4082977⟩,
  ⟨3819391,4082922⟩
]

theorem screenB541500Block08512_08544 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08512 screenB541500Boundary08544 screenB541500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8512 screenB541500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08544_08576 : List CellEndpoint := [
  ⟨3819333,4082868⟩,
  ⟨3819275,4082814⟩,
  ⟨3819217,4082759⟩,
  ⟨3819158,4082705⟩,
  ⟨3819100,4082650⟩,
  ⟨3819042,4082596⟩,
  ⟨3818984,4082542⟩,
  ⟨3818926,4082487⟩,
  ⟨3818868,4082433⟩,
  ⟨3818809,4082379⟩,
  ⟨3818751,4082324⟩,
  ⟨3818693,4082270⟩,
  ⟨3818635,4082216⟩,
  ⟨3818577,4082162⟩,
  ⟨3818519,4082107⟩,
  ⟨3818461,4082053⟩,
  ⟨3818403,4081999⟩,
  ⟨3818344,4081944⟩,
  ⟨3818286,4081890⟩,
  ⟨3818228,4081836⟩,
  ⟨3818170,4081782⟩,
  ⟨3818112,4081727⟩,
  ⟨3818054,4081673⟩,
  ⟨3817996,4081619⟩,
  ⟨3817938,4081565⟩,
  ⟨3817880,4081510⟩,
  ⟨3817822,4081456⟩,
  ⟨3817764,4081402⟩,
  ⟨3817706,4081348⟩,
  ⟨3817648,4081293⟩,
  ⟨3817590,4081239⟩,
  ⟨3817532,4081185⟩
]

theorem screenB541500Block08544_08576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08544 screenB541500Boundary08576 screenB541500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8544 screenB541500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08576_08608 : List CellEndpoint := [
  ⟨3817474,4081131⟩,
  ⟨3817416,4081077⟩,
  ⟨3817358,4081022⟩,
  ⟨3817300,4080968⟩,
  ⟨3817242,4080914⟩,
  ⟨3817184,4080860⟩,
  ⟨3817126,4080806⟩,
  ⟨3817068,4080752⟩,
  ⟨3817010,4080697⟩,
  ⟨3816952,4080643⟩,
  ⟨3816894,4080589⟩,
  ⟨3816836,4080535⟩,
  ⟨3816778,4080481⟩,
  ⟨3816720,4080427⟩,
  ⟨3816662,4080373⟩,
  ⟨3816604,4080318⟩,
  ⟨3816546,4080264⟩,
  ⟨3816488,4080210⟩,
  ⟨3816430,4080156⟩,
  ⟨3816372,4080102⟩,
  ⟨3816315,4080048⟩,
  ⟨3816257,4079994⟩,
  ⟨3816199,4079940⟩,
  ⟨3816141,4079886⟩,
  ⟨3816083,4079832⟩,
  ⟨3816025,4079778⟩,
  ⟨3815967,4079724⟩,
  ⟨3815909,4079670⟩,
  ⟨3815852,4079615⟩,
  ⟨3815794,4079561⟩,
  ⟨3815736,4079507⟩,
  ⟨3815678,4079453⟩
]

theorem screenB541500Block08576_08608 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08576 screenB541500Boundary08608 screenB541500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8576 screenB541500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08608_08640 : List CellEndpoint := [
  ⟨3815620,4079399⟩,
  ⟨3815562,4079345⟩,
  ⟨3815505,4079291⟩,
  ⟨3815447,4079237⟩,
  ⟨3815389,4079183⟩,
  ⟨3815331,4079129⟩,
  ⟨3815273,4079075⟩,
  ⟨3815215,4079021⟩,
  ⟨3815158,4078967⟩,
  ⟨3815100,4078913⟩,
  ⟨3815042,4078859⟩,
  ⟨3814984,4078806⟩,
  ⟨3814927,4078752⟩,
  ⟨3814869,4078698⟩,
  ⟨3814811,4078644⟩,
  ⟨3814753,4078590⟩,
  ⟨3814696,4078536⟩,
  ⟨3814638,4078482⟩,
  ⟨3814580,4078428⟩,
  ⟨3814522,4078374⟩,
  ⟨3814465,4078320⟩,
  ⟨3814407,4078266⟩,
  ⟨3814349,4078212⟩,
  ⟨3814292,4078158⟩,
  ⟨3814234,4078105⟩,
  ⟨3814176,4078051⟩,
  ⟨3814118,4077997⟩,
  ⟨3814061,4077943⟩,
  ⟨3814003,4077889⟩,
  ⟨3813945,4077835⟩,
  ⟨3813888,4077781⟩,
  ⟨3813830,4077728⟩
]

theorem screenB541500Block08608_08640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08608 screenB541500Boundary08640 screenB541500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8608 screenB541500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08640_08672 : List CellEndpoint := [
  ⟨3813772,4077674⟩,
  ⟨3813715,4077620⟩,
  ⟨3813657,4077566⟩,
  ⟨3813600,4077512⟩,
  ⟨3813542,4077458⟩,
  ⟨3813484,4077405⟩,
  ⟨3813427,4077351⟩,
  ⟨3813369,4077297⟩,
  ⟨3813311,4077243⟩,
  ⟨3813254,4077189⟩,
  ⟨3813196,4077136⟩,
  ⟨3813139,4077082⟩,
  ⟨3813081,4077028⟩,
  ⟨3813023,4076974⟩,
  ⟨3812966,4076921⟩,
  ⟨3812908,4076867⟩,
  ⟨3812851,4076813⟩,
  ⟨3812793,4076759⟩,
  ⟨3812736,4076706⟩,
  ⟨3812678,4076652⟩,
  ⟨3812621,4076598⟩,
  ⟨3812563,4076544⟩,
  ⟨3812505,4076491⟩,
  ⟨3812448,4076437⟩,
  ⟨3812390,4076383⟩,
  ⟨3812333,4076330⟩,
  ⟨3812275,4076276⟩,
  ⟨3812218,4076222⟩,
  ⟨3812160,4076168⟩,
  ⟨3812103,4076115⟩,
  ⟨3812045,4076061⟩,
  ⟨3811988,4076007⟩
]

theorem screenB541500Block08640_08672 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08640 screenB541500Boundary08672 screenB541500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8640 screenB541500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08672_08704 : List CellEndpoint := [
  ⟨3811930,4075954⟩,
  ⟨3811873,4075900⟩,
  ⟨3811816,4075847⟩,
  ⟨3811758,4075793⟩,
  ⟨3811701,4075739⟩,
  ⟨3811643,4075686⟩,
  ⟨3811586,4075632⟩,
  ⟨3811528,4075578⟩,
  ⟨3811471,4075525⟩,
  ⟨3811413,4075471⟩,
  ⟨3811356,4075418⟩,
  ⟨3811299,4075364⟩,
  ⟨3811241,4075310⟩,
  ⟨3811184,4075257⟩,
  ⟨3811126,4075203⟩,
  ⟨3811069,4075150⟩,
  ⟨3811012,4075096⟩,
  ⟨3810954,4075042⟩,
  ⟨3810897,4074989⟩,
  ⟨3810840,4074935⟩,
  ⟨3810782,4074882⟩,
  ⟨3810725,4074828⟩,
  ⟨3810667,4074775⟩,
  ⟨3810610,4074721⟩,
  ⟨3810553,4074668⟩,
  ⟨3810495,4074614⟩,
  ⟨3810438,4074561⟩,
  ⟨3810381,4074507⟩,
  ⟨3810323,4074454⟩,
  ⟨3810266,4074400⟩,
  ⟨3810209,4074347⟩,
  ⟨3810151,4074293⟩
]

theorem screenB541500Block08672_08704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08672 screenB541500Boundary08704 screenB541500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8672 screenB541500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08704_08736 : List CellEndpoint := [
  ⟨3810094,4074240⟩,
  ⟨3810037,4074186⟩,
  ⟨3809980,4074133⟩,
  ⟨3809922,4074079⟩,
  ⟨3809865,4074026⟩,
  ⟨3809808,4073972⟩,
  ⟨3809751,4073919⟩,
  ⟨3809693,4073865⟩,
  ⟨3809636,4073812⟩,
  ⟨3809579,4073758⟩,
  ⟨3809522,4073705⟩,
  ⟨3809464,4073652⟩,
  ⟨3809407,4073598⟩,
  ⟨3809350,4073545⟩,
  ⟨3809293,4073491⟩,
  ⟨3809235,4073438⟩,
  ⟨3809178,4073385⟩,
  ⟨3809121,4073331⟩,
  ⟨3809064,4073278⟩,
  ⟨3809007,4073224⟩,
  ⟨3808949,4073171⟩,
  ⟨3808892,4073118⟩,
  ⟨3808835,4073064⟩,
  ⟨3808778,4073011⟩,
  ⟨3808721,4072958⟩,
  ⟨3808664,4072904⟩,
  ⟨3808606,4072851⟩,
  ⟨3808549,4072798⟩,
  ⟨3808492,4072744⟩,
  ⟨3808435,4072691⟩,
  ⟨3808378,4072638⟩,
  ⟨3808321,4072584⟩
]

theorem screenB541500Block08704_08736 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08704 screenB541500Boundary08736 screenB541500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8704 screenB541500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08736_08768 : List CellEndpoint := [
  ⟨3808264,4072531⟩,
  ⟨3808207,4072478⟩,
  ⟨3808149,4072424⟩,
  ⟨3808092,4072371⟩,
  ⟨3808035,4072318⟩,
  ⟨3807978,4072265⟩,
  ⟨3807921,4072211⟩,
  ⟨3807864,4072158⟩,
  ⟨3807807,4072105⟩,
  ⟨3807750,4072051⟩,
  ⟨3807693,4071998⟩,
  ⟨3807636,4071945⟩,
  ⟨3807579,4071892⟩,
  ⟨3807522,4071838⟩,
  ⟨3807465,4071785⟩,
  ⟨3807408,4071732⟩,
  ⟨3807350,4071679⟩,
  ⟨3807293,4071626⟩,
  ⟨3807236,4071572⟩,
  ⟨3807179,4071519⟩,
  ⟨3807122,4071466⟩,
  ⟨3807065,4071413⟩,
  ⟨3807008,4071360⟩,
  ⟨3806951,4071306⟩,
  ⟨3806894,4071253⟩,
  ⟨3806837,4071200⟩,
  ⟨3806780,4071147⟩,
  ⟨3806723,4071094⟩,
  ⟨3806666,4071041⟩,
  ⟨3806610,4070987⟩,
  ⟨3806553,4070934⟩,
  ⟨3806496,4070881⟩
]

theorem screenB541500Block08736_08768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08736 screenB541500Boundary08768 screenB541500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8736 screenB541500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08768_08800 : List CellEndpoint := [
  ⟨3806439,4070828⟩,
  ⟨3806382,4070775⟩,
  ⟨3806325,4070722⟩,
  ⟨3806268,4070669⟩,
  ⟨3806211,4070616⟩,
  ⟨3806154,4070562⟩,
  ⟨3806097,4070509⟩,
  ⟨3806040,4070456⟩,
  ⟨3805983,4070403⟩,
  ⟨3805926,4070350⟩,
  ⟨3805869,4070297⟩,
  ⟨3805813,4070244⟩,
  ⟨3805756,4070191⟩,
  ⟨3805699,4070138⟩,
  ⟨3805642,4070085⟩,
  ⟨3805585,4070032⟩,
  ⟨3805528,4069979⟩,
  ⟨3805471,4069926⟩,
  ⟨3805415,4069873⟩,
  ⟨3805358,4069819⟩,
  ⟨3805301,4069766⟩,
  ⟨3805244,4069713⟩,
  ⟨3805187,4069660⟩,
  ⟨3805130,4069607⟩,
  ⟨3805074,4069554⟩,
  ⟨3805017,4069501⟩,
  ⟨3804960,4069448⟩,
  ⟨3804903,4069395⟩,
  ⟨3804846,4069342⟩,
  ⟨3804790,4069289⟩,
  ⟨3804733,4069236⟩,
  ⟨3804676,4069184⟩
]

theorem screenB541500Block08768_08800 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08768 screenB541500Boundary08800 screenB541500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8768 screenB541500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08800_08832 : List CellEndpoint := [
  ⟨3804619,4069131⟩,
  ⟨3804562,4069078⟩,
  ⟨3804506,4069025⟩,
  ⟨3804449,4068972⟩,
  ⟨3804392,4068919⟩,
  ⟨3804335,4068866⟩,
  ⟨3804279,4068813⟩,
  ⟨3804222,4068760⟩,
  ⟨3804165,4068707⟩,
  ⟨3804108,4068654⟩,
  ⟨3804052,4068601⟩,
  ⟨3803995,4068548⟩,
  ⟨3803938,4068495⟩,
  ⟨3803882,4068443⟩,
  ⟨3803825,4068390⟩,
  ⟨3803768,4068337⟩,
  ⟨3803712,4068284⟩,
  ⟨3803655,4068231⟩,
  ⟨3803598,4068178⟩,
  ⟨3803542,4068125⟩,
  ⟨3803485,4068072⟩,
  ⟨3803428,4068020⟩,
  ⟨3803372,4067967⟩,
  ⟨3803315,4067914⟩,
  ⟨3803258,4067861⟩,
  ⟨3803202,4067808⟩,
  ⟨3803145,4067755⟩,
  ⟨3803088,4067703⟩,
  ⟨3803032,4067650⟩,
  ⟨3802975,4067597⟩,
  ⟨3802919,4067544⟩,
  ⟨3802862,4067491⟩
]

theorem screenB541500Block08800_08832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08800 screenB541500Boundary08832 screenB541500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8800 screenB541500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08832_08864 : List CellEndpoint := [
  ⟨3802805,4067439⟩,
  ⟨3802749,4067386⟩,
  ⟨3802692,4067333⟩,
  ⟨3802636,4067280⟩,
  ⟨3802579,4067228⟩,
  ⟨3802522,4067175⟩,
  ⟨3802466,4067122⟩,
  ⟨3802409,4067069⟩,
  ⟨3802353,4067017⟩,
  ⟨3802296,4066964⟩,
  ⟨3802240,4066911⟩,
  ⟨3802183,4066858⟩,
  ⟨3802127,4066806⟩,
  ⟨3802070,4066753⟩,
  ⟨3802014,4066700⟩,
  ⟨3801957,4066647⟩,
  ⟨3801901,4066595⟩,
  ⟨3801844,4066542⟩,
  ⟨3801788,4066489⟩,
  ⟨3801731,4066437⟩,
  ⟨3801675,4066384⟩,
  ⟨3801618,4066331⟩,
  ⟨3801562,4066279⟩,
  ⟨3801505,4066226⟩,
  ⟨3801449,4066173⟩,
  ⟨3801392,4066121⟩,
  ⟨3801336,4066068⟩,
  ⟨3801279,4066015⟩,
  ⟨3801223,4065963⟩,
  ⟨3801166,4065910⟩,
  ⟨3801110,4065857⟩,
  ⟨3801053,4065805⟩
]

theorem screenB541500Block08832_08864 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08832 screenB541500Boundary08864 screenB541500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8832 screenB541500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08864_08896 : List CellEndpoint := [
  ⟨3800997,4065752⟩,
  ⟨3800941,4065700⟩,
  ⟨3800884,4065647⟩,
  ⟨3800828,4065594⟩,
  ⟨3800771,4065542⟩,
  ⟨3800715,4065489⟩,
  ⟨3800659,4065437⟩,
  ⟨3800602,4065384⟩,
  ⟨3800546,4065331⟩,
  ⟨3800489,4065279⟩,
  ⟨3800433,4065226⟩,
  ⟨3800377,4065174⟩,
  ⟨3800320,4065121⟩,
  ⟨3800264,4065069⟩,
  ⟨3800207,4065016⟩,
  ⟨3800151,4064964⟩,
  ⟨3800095,4064911⟩,
  ⟨3800038,4064859⟩,
  ⟨3799982,4064806⟩,
  ⟨3799926,4064753⟩,
  ⟨3799869,4064701⟩,
  ⟨3799813,4064648⟩,
  ⟨3799757,4064596⟩,
  ⟨3799701,4064543⟩,
  ⟨3799644,4064491⟩,
  ⟨3799588,4064439⟩,
  ⟨3799532,4064386⟩,
  ⟨3799475,4064334⟩,
  ⟨3799419,4064281⟩,
  ⟨3799363,4064229⟩,
  ⟨3799307,4064176⟩,
  ⟨3799250,4064124⟩
]

theorem screenB541500Block08864_08896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08864 screenB541500Boundary08896 screenB541500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8864 screenB541500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08896_08928 : List CellEndpoint := [
  ⟨3799194,4064071⟩,
  ⟨3799138,4064019⟩,
  ⟨3799082,4063966⟩,
  ⟨3799025,4063914⟩,
  ⟨3798969,4063862⟩,
  ⟨3798913,4063809⟩,
  ⟨3798857,4063757⟩,
  ⟨3798800,4063704⟩,
  ⟨3798744,4063652⟩,
  ⟨3798688,4063599⟩,
  ⟨3798632,4063547⟩,
  ⟨3798576,4063495⟩,
  ⟨3798519,4063442⟩,
  ⟨3798463,4063390⟩,
  ⟨3798407,4063338⟩,
  ⟨3798351,4063285⟩,
  ⟨3798295,4063233⟩,
  ⟨3798238,4063180⟩,
  ⟨3798182,4063128⟩,
  ⟨3798126,4063076⟩,
  ⟨3798070,4063023⟩,
  ⟨3798014,4062971⟩,
  ⟨3797958,4062919⟩,
  ⟨3797901,4062866⟩,
  ⟨3797845,4062814⟩,
  ⟨3797789,4062762⟩,
  ⟨3797733,4062709⟩,
  ⟨3797677,4062657⟩,
  ⟨3797621,4062605⟩,
  ⟨3797565,4062553⟩,
  ⟨3797509,4062500⟩,
  ⟨3797453,4062448⟩
]

theorem screenB541500Block08896_08928 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08896 screenB541500Boundary08928 screenB541500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8896 screenB541500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08928_08960 : List CellEndpoint := [
  ⟨3797396,4062396⟩,
  ⟨3797340,4062343⟩,
  ⟨3797284,4062291⟩,
  ⟨3797228,4062239⟩,
  ⟨3797172,4062187⟩,
  ⟨3797116,4062134⟩,
  ⟨3797060,4062082⟩,
  ⟨3797004,4062030⟩,
  ⟨3796948,4061978⟩,
  ⟨3796892,4061925⟩,
  ⟨3796836,4061873⟩,
  ⟨3796780,4061821⟩,
  ⟨3796724,4061769⟩,
  ⟨3796668,4061717⟩,
  ⟨3796612,4061664⟩,
  ⟨3796556,4061612⟩,
  ⟨3796500,4061560⟩,
  ⟨3796444,4061508⟩,
  ⟨3796388,4061456⟩,
  ⟨3796332,4061403⟩,
  ⟨3796276,4061351⟩,
  ⟨3796220,4061299⟩,
  ⟨3796164,4061247⟩,
  ⟨3796108,4061195⟩,
  ⟨3796052,4061143⟩,
  ⟨3795996,4061090⟩,
  ⟨3795940,4061038⟩,
  ⟨3795884,4060986⟩,
  ⟨3795828,4060934⟩,
  ⟨3795772,4060882⟩,
  ⟨3795716,4060830⟩,
  ⟨3795660,4060778⟩
]

theorem screenB541500Block08928_08960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08928 screenB541500Boundary08960 screenB541500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8928 screenB541500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08960_08992 : List CellEndpoint := [
  ⟨3795604,4060726⟩,
  ⟨3795548,4060673⟩,
  ⟨3795493,4060621⟩,
  ⟨3795437,4060569⟩,
  ⟨3795381,4060517⟩,
  ⟨3795325,4060465⟩,
  ⟨3795269,4060413⟩,
  ⟨3795213,4060361⟩,
  ⟨3795157,4060309⟩,
  ⟨3795101,4060257⟩,
  ⟨3795045,4060205⟩,
  ⟨3794990,4060153⟩,
  ⟨3794934,4060101⟩,
  ⟨3794878,4060049⟩,
  ⟨3794822,4059996⟩,
  ⟨3794766,4059944⟩,
  ⟨3794710,4059892⟩,
  ⟨3794654,4059840⟩,
  ⟨3794599,4059788⟩,
  ⟨3794543,4059736⟩,
  ⟨3794487,4059684⟩,
  ⟨3794431,4059632⟩,
  ⟨3794375,4059580⟩,
  ⟨3794320,4059528⟩,
  ⟨3794264,4059476⟩,
  ⟨3794208,4059424⟩,
  ⟨3794152,4059372⟩,
  ⟨3794096,4059320⟩,
  ⟨3794041,4059268⟩,
  ⟨3793985,4059217⟩,
  ⟨3793929,4059165⟩,
  ⟨3793873,4059113⟩
]

theorem screenB541500Block08960_08992 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08960 screenB541500Boundary08992 screenB541500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8960 screenB541500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08992_09024 : List CellEndpoint := [
  ⟨3793817,4059061⟩,
  ⟨3793762,4059009⟩,
  ⟨3793706,4058957⟩,
  ⟨3793650,4058905⟩,
  ⟨3793594,4058853⟩,
  ⟨3793539,4058801⟩,
  ⟨3793483,4058749⟩,
  ⟨3793427,4058697⟩,
  ⟨3793372,4058645⟩,
  ⟨3793316,4058593⟩,
  ⟨3793260,4058541⟩,
  ⟨3793204,4058490⟩,
  ⟨3793149,4058438⟩,
  ⟨3793093,4058386⟩,
  ⟨3793037,4058334⟩,
  ⟨3792982,4058282⟩,
  ⟨3792926,4058230⟩,
  ⟨3792870,4058178⟩,
  ⟨3792815,4058127⟩,
  ⟨3792759,4058075⟩,
  ⟨3792703,4058023⟩,
  ⟨3792648,4057971⟩,
  ⟨3792592,4057919⟩,
  ⟨3792536,4057867⟩,
  ⟨3792481,4057815⟩,
  ⟨3792425,4057764⟩,
  ⟨3792370,4057712⟩,
  ⟨3792314,4057660⟩,
  ⟨3792258,4057608⟩,
  ⟨3792203,4057556⟩,
  ⟨3792147,4057505⟩,
  ⟨3792092,4057453⟩
]

theorem screenB541500Block08992_09024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08992 screenB541500Boundary09024 screenB541500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 8992 screenB541500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09024_09056 : List CellEndpoint := [
  ⟨3792036,4057401⟩,
  ⟨3791980,4057349⟩,
  ⟨3791925,4057298⟩,
  ⟨3791869,4057246⟩,
  ⟨3791814,4057194⟩,
  ⟨3791758,4057142⟩,
  ⟨3791703,4057091⟩,
  ⟨3791647,4057039⟩,
  ⟨3791591,4056987⟩,
  ⟨3791536,4056935⟩,
  ⟨3791480,4056884⟩,
  ⟨3791425,4056832⟩,
  ⟨3791369,4056780⟩,
  ⟨3791314,4056728⟩,
  ⟨3791258,4056677⟩,
  ⟨3791203,4056625⟩,
  ⟨3791147,4056573⟩,
  ⟨3791092,4056522⟩,
  ⟨3791036,4056470⟩,
  ⟨3790981,4056418⟩,
  ⟨3790925,4056367⟩,
  ⟨3790870,4056315⟩,
  ⟨3790814,4056263⟩,
  ⟨3790759,4056212⟩,
  ⟨3790703,4056160⟩,
  ⟨3790648,4056108⟩,
  ⟨3790592,4056057⟩,
  ⟨3790537,4056005⟩,
  ⟨3790481,4055953⟩,
  ⟨3790426,4055902⟩,
  ⟨3790371,4055850⟩,
  ⟨3790315,4055798⟩
]

theorem screenB541500Block09024_09056 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09024 screenB541500Boundary09056 screenB541500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9024 screenB541500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09056_09088 : List CellEndpoint := [
  ⟨3790260,4055747⟩,
  ⟨3790204,4055695⟩,
  ⟨3790149,4055644⟩,
  ⟨3790093,4055592⟩,
  ⟨3790038,4055540⟩,
  ⟨3789983,4055489⟩,
  ⟨3789927,4055437⟩,
  ⟨3789872,4055386⟩,
  ⟨3789816,4055334⟩,
  ⟨3789761,4055282⟩,
  ⟨3789706,4055231⟩,
  ⟨3789650,4055179⟩,
  ⟨3789595,4055128⟩,
  ⟨3789540,4055076⟩,
  ⟨3789484,4055025⟩,
  ⟨3789429,4054973⟩,
  ⟨3789374,4054922⟩,
  ⟨3789318,4054870⟩,
  ⟨3789263,4054819⟩,
  ⟨3789208,4054767⟩,
  ⟨3789152,4054716⟩,
  ⟨3789097,4054664⟩,
  ⟨3789042,4054613⟩,
  ⟨3788986,4054561⟩,
  ⟨3788931,4054510⟩,
  ⟨3788876,4054458⟩,
  ⟨3788820,4054407⟩,
  ⟨3788765,4054355⟩,
  ⟨3788710,4054304⟩,
  ⟨3788654,4054252⟩,
  ⟨3788599,4054201⟩,
  ⟨3788544,4054149⟩
]

theorem screenB541500Block09056_09088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09056 screenB541500Boundary09088 screenB541500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9056 screenB541500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09088_09120 : List CellEndpoint := [
  ⟨3788489,4054098⟩,
  ⟨3788433,4054046⟩,
  ⟨3788378,4053995⟩,
  ⟨3788323,4053943⟩,
  ⟨3788268,4053892⟩,
  ⟨3788212,4053841⟩,
  ⟨3788157,4053789⟩,
  ⟨3788102,4053738⟩,
  ⟨3788047,4053686⟩,
  ⟨3787991,4053635⟩,
  ⟨3787936,4053583⟩,
  ⟨3787881,4053532⟩,
  ⟨3787826,4053481⟩,
  ⟨3787771,4053429⟩,
  ⟨3787715,4053378⟩,
  ⟨3787660,4053327⟩,
  ⟨3787605,4053275⟩,
  ⟨3787550,4053224⟩,
  ⟨3787495,4053172⟩,
  ⟨3787440,4053121⟩,
  ⟨3787384,4053070⟩,
  ⟨3787329,4053018⟩,
  ⟨3787274,4052967⟩,
  ⟨3787219,4052916⟩,
  ⟨3787164,4052864⟩,
  ⟨3787109,4052813⟩,
  ⟨3787053,4052762⟩,
  ⟨3786998,4052710⟩,
  ⟨3786943,4052659⟩,
  ⟨3786888,4052608⟩,
  ⟨3786833,4052556⟩,
  ⟨3786778,4052505⟩
]

theorem screenB541500Block09088_09120 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09088 screenB541500Boundary09120 screenB541500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9088 screenB541500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09120_09152 : List CellEndpoint := [
  ⟨3786723,4052454⟩,
  ⟨3786668,4052403⟩,
  ⟨3786613,4052351⟩,
  ⟨3786557,4052300⟩,
  ⟨3786502,4052249⟩,
  ⟨3786447,4052197⟩,
  ⟨3786392,4052146⟩,
  ⟨3786337,4052095⟩,
  ⟨3786282,4052044⟩,
  ⟨3786227,4051992⟩,
  ⟨3786172,4051941⟩,
  ⟨3786117,4051890⟩,
  ⟨3786062,4051839⟩,
  ⟨3786007,4051788⟩,
  ⟨3785952,4051736⟩,
  ⟨3785897,4051685⟩,
  ⟨3785842,4051634⟩,
  ⟨3785787,4051583⟩,
  ⟨3785732,4051531⟩,
  ⟨3785677,4051480⟩,
  ⟨3785622,4051429⟩,
  ⟨3785567,4051378⟩,
  ⟨3785512,4051327⟩,
  ⟨3785457,4051276⟩,
  ⟨3785402,4051224⟩,
  ⟨3785347,4051173⟩,
  ⟨3785292,4051122⟩,
  ⟨3785237,4051071⟩,
  ⟨3785182,4051020⟩,
  ⟨3785127,4050969⟩,
  ⟨3785072,4050917⟩,
  ⟨3785017,4050866⟩
]

theorem screenB541500Block09120_09152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09120 screenB541500Boundary09152 screenB541500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9120 screenB541500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09152_09184 : List CellEndpoint := [
  ⟨3784962,4050815⟩,
  ⟨3784907,4050764⟩,
  ⟨3784852,4050713⟩,
  ⟨3784797,4050662⟩,
  ⟨3784742,4050611⟩,
  ⟨3784687,4050560⟩,
  ⟨3784632,4050508⟩,
  ⟨3784578,4050457⟩,
  ⟨3784523,4050406⟩,
  ⟨3784468,4050355⟩,
  ⟨3784413,4050304⟩,
  ⟨3784358,4050253⟩,
  ⟨3784303,4050202⟩,
  ⟨3784248,4050151⟩,
  ⟨3784193,4050100⟩,
  ⟨3784138,4050049⟩,
  ⟨3784084,4049998⟩,
  ⟨3784029,4049947⟩,
  ⟨3783974,4049896⟩,
  ⟨3783919,4049845⟩,
  ⟨3783864,4049794⟩,
  ⟨3783809,4049743⟩,
  ⟨3783755,4049692⟩,
  ⟨3783700,4049640⟩,
  ⟨3783645,4049589⟩,
  ⟨3783590,4049538⟩,
  ⟨3783535,4049487⟩,
  ⟨3783480,4049436⟩,
  ⟨3783426,4049385⟩,
  ⟨3783371,4049334⟩,
  ⟨3783316,4049284⟩,
  ⟨3783261,4049233⟩
]

theorem screenB541500Block09152_09184 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09152 screenB541500Boundary09184 screenB541500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9152 screenB541500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows09184_09216 : List CellEndpoint := [
  ⟨3783206,4049182⟩,
  ⟨3783152,4049131⟩,
  ⟨3783097,4049080⟩,
  ⟨3783042,4049029⟩,
  ⟨3782987,4048978⟩,
  ⟨3782933,4048927⟩,
  ⟨3782878,4048876⟩,
  ⟨3782823,4048825⟩,
  ⟨3782768,4048774⟩,
  ⟨3782714,4048723⟩,
  ⟨3782659,4048672⟩,
  ⟨3782604,4048621⟩,
  ⟨3782549,4048570⟩,
  ⟨3782495,4048519⟩,
  ⟨3782440,4048468⟩,
  ⟨3782385,4048418⟩,
  ⟨3782331,4048367⟩,
  ⟨3782276,4048316⟩,
  ⟨3782221,4048265⟩,
  ⟨3782166,4048214⟩,
  ⟨3782112,4048163⟩,
  ⟨3782057,4048112⟩,
  ⟨3782002,4048061⟩,
  ⟨3781948,4048011⟩,
  ⟨3781893,4047960⟩,
  ⟨3781838,4047909⟩,
  ⟨3781784,4047858⟩,
  ⟨3781729,4047807⟩,
  ⟨3781674,4047756⟩,
  ⟨3781620,4047706⟩,
  ⟨3781565,4047655⟩,
  ⟨3781511,4047604⟩
]

theorem screenB541500Block09184_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09184 screenB541500Boundary09216 screenB541500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 9184 screenB541500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows08192_08256 : List CellEndpoint := screenB541500Rows08192_08224++screenB541500Rows08224_08256
theorem screenB541500Block08192_08256 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary08256 screenB541500Rows08192_08256 :=
  screenB541500Block08192_08224.append screenB541500Block08224_08256

def screenB541500Rows08256_08320 : List CellEndpoint := screenB541500Rows08256_08288++screenB541500Rows08288_08320
theorem screenB541500Block08256_08320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08256 screenB541500Boundary08320 screenB541500Rows08256_08320 :=
  screenB541500Block08256_08288.append screenB541500Block08288_08320

def screenB541500Rows08192_08320 : List CellEndpoint := screenB541500Rows08192_08256++screenB541500Rows08256_08320
theorem screenB541500Block08192_08320 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary08320 screenB541500Rows08192_08320 :=
  screenB541500Block08192_08256.append screenB541500Block08256_08320

def screenB541500Rows08320_08384 : List CellEndpoint := screenB541500Rows08320_08352++screenB541500Rows08352_08384
theorem screenB541500Block08320_08384 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08320 screenB541500Boundary08384 screenB541500Rows08320_08384 :=
  screenB541500Block08320_08352.append screenB541500Block08352_08384

def screenB541500Rows08384_08448 : List CellEndpoint := screenB541500Rows08384_08416++screenB541500Rows08416_08448
theorem screenB541500Block08384_08448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08384 screenB541500Boundary08448 screenB541500Rows08384_08448 :=
  screenB541500Block08384_08416.append screenB541500Block08416_08448

def screenB541500Rows08320_08448 : List CellEndpoint := screenB541500Rows08320_08384++screenB541500Rows08384_08448
theorem screenB541500Block08320_08448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08320 screenB541500Boundary08448 screenB541500Rows08320_08448 :=
  screenB541500Block08320_08384.append screenB541500Block08384_08448

def screenB541500Rows08192_08448 : List CellEndpoint := screenB541500Rows08192_08320++screenB541500Rows08320_08448
theorem screenB541500Block08192_08448 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary08448 screenB541500Rows08192_08448 :=
  screenB541500Block08192_08320.append screenB541500Block08320_08448

def screenB541500Rows08448_08512 : List CellEndpoint := screenB541500Rows08448_08480++screenB541500Rows08480_08512
theorem screenB541500Block08448_08512 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08448 screenB541500Boundary08512 screenB541500Rows08448_08512 :=
  screenB541500Block08448_08480.append screenB541500Block08480_08512

def screenB541500Rows08512_08576 : List CellEndpoint := screenB541500Rows08512_08544++screenB541500Rows08544_08576
theorem screenB541500Block08512_08576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08512 screenB541500Boundary08576 screenB541500Rows08512_08576 :=
  screenB541500Block08512_08544.append screenB541500Block08544_08576

def screenB541500Rows08448_08576 : List CellEndpoint := screenB541500Rows08448_08512++screenB541500Rows08512_08576
theorem screenB541500Block08448_08576 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08448 screenB541500Boundary08576 screenB541500Rows08448_08576 :=
  screenB541500Block08448_08512.append screenB541500Block08512_08576

def screenB541500Rows08576_08640 : List CellEndpoint := screenB541500Rows08576_08608++screenB541500Rows08608_08640
theorem screenB541500Block08576_08640 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08576 screenB541500Boundary08640 screenB541500Rows08576_08640 :=
  screenB541500Block08576_08608.append screenB541500Block08608_08640

def screenB541500Rows08640_08704 : List CellEndpoint := screenB541500Rows08640_08672++screenB541500Rows08672_08704
theorem screenB541500Block08640_08704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08640 screenB541500Boundary08704 screenB541500Rows08640_08704 :=
  screenB541500Block08640_08672.append screenB541500Block08672_08704

def screenB541500Rows08576_08704 : List CellEndpoint := screenB541500Rows08576_08640++screenB541500Rows08640_08704
theorem screenB541500Block08576_08704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08576 screenB541500Boundary08704 screenB541500Rows08576_08704 :=
  screenB541500Block08576_08640.append screenB541500Block08640_08704

def screenB541500Rows08448_08704 : List CellEndpoint := screenB541500Rows08448_08576++screenB541500Rows08576_08704
theorem screenB541500Block08448_08704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08448 screenB541500Boundary08704 screenB541500Rows08448_08704 :=
  screenB541500Block08448_08576.append screenB541500Block08576_08704

def screenB541500Rows08192_08704 : List CellEndpoint := screenB541500Rows08192_08448++screenB541500Rows08448_08704
theorem screenB541500Block08192_08704 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary08704 screenB541500Rows08192_08704 :=
  screenB541500Block08192_08448.append screenB541500Block08448_08704

def screenB541500Rows08704_08768 : List CellEndpoint := screenB541500Rows08704_08736++screenB541500Rows08736_08768
theorem screenB541500Block08704_08768 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08704 screenB541500Boundary08768 screenB541500Rows08704_08768 :=
  screenB541500Block08704_08736.append screenB541500Block08736_08768

def screenB541500Rows08768_08832 : List CellEndpoint := screenB541500Rows08768_08800++screenB541500Rows08800_08832
theorem screenB541500Block08768_08832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08768 screenB541500Boundary08832 screenB541500Rows08768_08832 :=
  screenB541500Block08768_08800.append screenB541500Block08800_08832

def screenB541500Rows08704_08832 : List CellEndpoint := screenB541500Rows08704_08768++screenB541500Rows08768_08832
theorem screenB541500Block08704_08832 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08704 screenB541500Boundary08832 screenB541500Rows08704_08832 :=
  screenB541500Block08704_08768.append screenB541500Block08768_08832

def screenB541500Rows08832_08896 : List CellEndpoint := screenB541500Rows08832_08864++screenB541500Rows08864_08896
theorem screenB541500Block08832_08896 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08832 screenB541500Boundary08896 screenB541500Rows08832_08896 :=
  screenB541500Block08832_08864.append screenB541500Block08864_08896

def screenB541500Rows08896_08960 : List CellEndpoint := screenB541500Rows08896_08928++screenB541500Rows08928_08960
theorem screenB541500Block08896_08960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08896 screenB541500Boundary08960 screenB541500Rows08896_08960 :=
  screenB541500Block08896_08928.append screenB541500Block08928_08960

def screenB541500Rows08832_08960 : List CellEndpoint := screenB541500Rows08832_08896++screenB541500Rows08896_08960
theorem screenB541500Block08832_08960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08832 screenB541500Boundary08960 screenB541500Rows08832_08960 :=
  screenB541500Block08832_08896.append screenB541500Block08896_08960

def screenB541500Rows08704_08960 : List CellEndpoint := screenB541500Rows08704_08832++screenB541500Rows08832_08960
theorem screenB541500Block08704_08960 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08704 screenB541500Boundary08960 screenB541500Rows08704_08960 :=
  screenB541500Block08704_08832.append screenB541500Block08832_08960

def screenB541500Rows08960_09024 : List CellEndpoint := screenB541500Rows08960_08992++screenB541500Rows08992_09024
theorem screenB541500Block08960_09024 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08960 screenB541500Boundary09024 screenB541500Rows08960_09024 :=
  screenB541500Block08960_08992.append screenB541500Block08992_09024

def screenB541500Rows09024_09088 : List CellEndpoint := screenB541500Rows09024_09056++screenB541500Rows09056_09088
theorem screenB541500Block09024_09088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09024 screenB541500Boundary09088 screenB541500Rows09024_09088 :=
  screenB541500Block09024_09056.append screenB541500Block09056_09088

def screenB541500Rows08960_09088 : List CellEndpoint := screenB541500Rows08960_09024++screenB541500Rows09024_09088
theorem screenB541500Block08960_09088 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08960 screenB541500Boundary09088 screenB541500Rows08960_09088 :=
  screenB541500Block08960_09024.append screenB541500Block09024_09088

def screenB541500Rows09088_09152 : List CellEndpoint := screenB541500Rows09088_09120++screenB541500Rows09120_09152
theorem screenB541500Block09088_09152 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09088 screenB541500Boundary09152 screenB541500Rows09088_09152 :=
  screenB541500Block09088_09120.append screenB541500Block09120_09152

def screenB541500Rows09152_09216 : List CellEndpoint := screenB541500Rows09152_09184++screenB541500Rows09184_09216
theorem screenB541500Block09152_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09152 screenB541500Boundary09216 screenB541500Rows09152_09216 :=
  screenB541500Block09152_09184.append screenB541500Block09184_09216

def screenB541500Rows09088_09216 : List CellEndpoint := screenB541500Rows09088_09152++screenB541500Rows09152_09216
theorem screenB541500Block09088_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary09088 screenB541500Boundary09216 screenB541500Rows09088_09216 :=
  screenB541500Block09088_09152.append screenB541500Block09152_09216

def screenB541500Rows08960_09216 : List CellEndpoint := screenB541500Rows08960_09088++screenB541500Rows09088_09216
theorem screenB541500Block08960_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08960 screenB541500Boundary09216 screenB541500Rows08960_09216 :=
  screenB541500Block08960_09088.append screenB541500Block09088_09216

def screenB541500Rows08704_09216 : List CellEndpoint := screenB541500Rows08704_08960++screenB541500Rows08960_09216
theorem screenB541500Block08704_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08704 screenB541500Boundary09216 screenB541500Rows08704_09216 :=
  screenB541500Block08704_08960.append screenB541500Block08960_09216

def screenB541500Rows08192_09216 : List CellEndpoint := screenB541500Rows08192_08704++screenB541500Rows08704_09216
theorem screenB541500Block08192_09216 : GridCertificateBlock screenB541500Parameters screenB541500Boundary08192 screenB541500Boundary09216 screenB541500Rows08192_09216 :=
  screenB541500Block08192_08704.append screenB541500Block08704_09216

end V8.RealModel.ScreenGrid
