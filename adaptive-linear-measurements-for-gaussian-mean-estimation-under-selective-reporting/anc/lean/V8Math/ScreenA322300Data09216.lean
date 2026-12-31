import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows09216_09248 : List CellEndpoint := [
  ⟨3641636,3916314⟩,
  ⟨3641580,3916262⟩,
  ⟨3641523,3916209⟩,
  ⟨3641467,3916157⟩,
  ⟨3641410,3916105⟩,
  ⟨3641354,3916052⟩,
  ⟨3641298,3916000⟩,
  ⟨3641241,3915948⟩,
  ⟨3641185,3915895⟩,
  ⟨3641128,3915843⟩,
  ⟨3641072,3915791⟩,
  ⟨3641015,3915739⟩,
  ⟨3640959,3915686⟩,
  ⟨3640903,3915634⟩,
  ⟨3640846,3915582⟩,
  ⟨3640790,3915529⟩,
  ⟨3640733,3915477⟩,
  ⟨3640677,3915425⟩,
  ⟨3640621,3915373⟩,
  ⟨3640564,3915320⟩,
  ⟨3640508,3915268⟩,
  ⟨3640451,3915216⟩,
  ⟨3640395,3915164⟩,
  ⟨3640339,3915111⟩,
  ⟨3640282,3915059⟩,
  ⟨3640226,3915007⟩,
  ⟨3640170,3914955⟩,
  ⟨3640113,3914903⟩,
  ⟨3640057,3914850⟩,
  ⟨3640001,3914798⟩,
  ⟨3639944,3914746⟩,
  ⟨3639888,3914694⟩
]

theorem screenA322300Block09216_09248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary09248 screenA322300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9216 screenA322300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09248_09280 : List CellEndpoint := [
  ⟨3639832,3914642⟩,
  ⟨3639775,3914589⟩,
  ⟨3639719,3914537⟩,
  ⟨3639663,3914485⟩,
  ⟨3639606,3914433⟩,
  ⟨3639550,3914381⟩,
  ⟨3639494,3914329⟩,
  ⟨3639438,3914276⟩,
  ⟨3639381,3914224⟩,
  ⟨3639325,3914172⟩,
  ⟨3639269,3914120⟩,
  ⟨3639213,3914068⟩,
  ⟨3639156,3914016⟩,
  ⟨3639100,3913964⟩,
  ⟨3639044,3913911⟩,
  ⟨3638988,3913859⟩,
  ⟨3638931,3913807⟩,
  ⟨3638875,3913755⟩,
  ⟨3638819,3913703⟩,
  ⟨3638763,3913651⟩,
  ⟨3638706,3913599⟩,
  ⟨3638650,3913547⟩,
  ⟨3638594,3913495⟩,
  ⟨3638538,3913443⟩,
  ⟨3638482,3913391⟩,
  ⟨3638425,3913339⟩,
  ⟨3638369,3913286⟩,
  ⟨3638313,3913234⟩,
  ⟨3638257,3913182⟩,
  ⟨3638201,3913130⟩,
  ⟨3638144,3913078⟩,
  ⟨3638088,3913026⟩
]

theorem screenA322300Block09248_09280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09248 screenA322300Boundary09280 screenA322300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9248 screenA322300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09280_09312 : List CellEndpoint := [
  ⟨3638032,3912974⟩,
  ⟨3637976,3912922⟩,
  ⟨3637920,3912870⟩,
  ⟨3637864,3912818⟩,
  ⟨3637808,3912766⟩,
  ⟨3637751,3912714⟩,
  ⟨3637695,3912662⟩,
  ⟨3637639,3912610⟩,
  ⟨3637583,3912558⟩,
  ⟨3637527,3912506⟩,
  ⟨3637471,3912454⟩,
  ⟨3637415,3912402⟩,
  ⟨3637359,3912350⟩,
  ⟨3637302,3912298⟩,
  ⟨3637246,3912246⟩,
  ⟨3637190,3912194⟩,
  ⟨3637134,3912143⟩,
  ⟨3637078,3912091⟩,
  ⟨3637022,3912039⟩,
  ⟨3636966,3911987⟩,
  ⟨3636910,3911935⟩,
  ⟨3636854,3911883⟩,
  ⟨3636798,3911831⟩,
  ⟨3636742,3911779⟩,
  ⟨3636686,3911727⟩,
  ⟨3636630,3911675⟩,
  ⟨3636574,3911623⟩,
  ⟨3636518,3911571⟩,
  ⟨3636462,3911520⟩,
  ⟨3636406,3911468⟩,
  ⟨3636350,3911416⟩,
  ⟨3636294,3911364⟩
]

theorem screenA322300Block09280_09312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09280 screenA322300Boundary09312 screenA322300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9280 screenA322300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09312_09344 : List CellEndpoint := [
  ⟨3636238,3911312⟩,
  ⟨3636182,3911260⟩,
  ⟨3636126,3911208⟩,
  ⟨3636070,3911156⟩,
  ⟨3636014,3911105⟩,
  ⟨3635958,3911053⟩,
  ⟨3635902,3911001⟩,
  ⟨3635846,3910949⟩,
  ⟨3635790,3910897⟩,
  ⟨3635734,3910845⟩,
  ⟨3635678,3910794⟩,
  ⟨3635622,3910742⟩,
  ⟨3635566,3910690⟩,
  ⟨3635510,3910638⟩,
  ⟨3635454,3910586⟩,
  ⟨3635398,3910535⟩,
  ⟨3635342,3910483⟩,
  ⟨3635286,3910431⟩,
  ⟨3635231,3910379⟩,
  ⟨3635175,3910328⟩,
  ⟨3635119,3910276⟩,
  ⟨3635063,3910224⟩,
  ⟨3635007,3910172⟩,
  ⟨3634951,3910120⟩,
  ⟨3634895,3910069⟩,
  ⟨3634839,3910017⟩,
  ⟨3634783,3909965⟩,
  ⟨3634728,3909914⟩,
  ⟨3634672,3909862⟩,
  ⟨3634616,3909810⟩,
  ⟨3634560,3909758⟩,
  ⟨3634504,3909707⟩
]

theorem screenA322300Block09312_09344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09312 screenA322300Boundary09344 screenA322300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9312 screenA322300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09344_09376 : List CellEndpoint := [
  ⟨3634448,3909655⟩,
  ⟨3634393,3909603⟩,
  ⟨3634337,3909552⟩,
  ⟨3634281,3909500⟩,
  ⟨3634225,3909448⟩,
  ⟨3634169,3909396⟩,
  ⟨3634113,3909345⟩,
  ⟨3634058,3909293⟩,
  ⟨3634002,3909241⟩,
  ⟨3633946,3909190⟩,
  ⟨3633890,3909138⟩,
  ⟨3633834,3909086⟩,
  ⟨3633779,3909035⟩,
  ⟨3633723,3908983⟩,
  ⟨3633667,3908932⟩,
  ⟨3633611,3908880⟩,
  ⟨3633556,3908828⟩,
  ⟨3633500,3908777⟩,
  ⟨3633444,3908725⟩,
  ⟨3633388,3908673⟩,
  ⟨3633333,3908622⟩,
  ⟨3633277,3908570⟩,
  ⟨3633221,3908519⟩,
  ⟨3633165,3908467⟩,
  ⟨3633110,3908415⟩,
  ⟨3633054,3908364⟩,
  ⟨3632998,3908312⟩,
  ⟨3632943,3908261⟩,
  ⟨3632887,3908209⟩,
  ⟨3632831,3908158⟩,
  ⟨3632775,3908106⟩,
  ⟨3632720,3908054⟩
]

theorem screenA322300Block09344_09376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09344 screenA322300Boundary09376 screenA322300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9344 screenA322300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09376_09408 : List CellEndpoint := [
  ⟨3632664,3908003⟩,
  ⟨3632608,3907951⟩,
  ⟨3632553,3907900⟩,
  ⟨3632497,3907848⟩,
  ⟨3632441,3907797⟩,
  ⟨3632386,3907745⟩,
  ⟨3632330,3907694⟩,
  ⟨3632274,3907642⟩,
  ⟨3632219,3907591⟩,
  ⟨3632163,3907539⟩,
  ⟨3632107,3907488⟩,
  ⟨3632052,3907436⟩,
  ⟨3631996,3907385⟩,
  ⟨3631941,3907333⟩,
  ⟨3631885,3907282⟩,
  ⟨3631829,3907230⟩,
  ⟨3631774,3907179⟩,
  ⟨3631718,3907127⟩,
  ⟨3631663,3907076⟩,
  ⟨3631607,3907024⟩,
  ⟨3631551,3906973⟩,
  ⟨3631496,3906921⟩,
  ⟨3631440,3906870⟩,
  ⟨3631385,3906819⟩,
  ⟨3631329,3906767⟩,
  ⟨3631274,3906716⟩,
  ⟨3631218,3906664⟩,
  ⟨3631162,3906613⟩,
  ⟨3631107,3906561⟩,
  ⟨3631051,3906510⟩,
  ⟨3630996,3906459⟩,
  ⟨3630940,3906407⟩
]

theorem screenA322300Block09376_09408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09376 screenA322300Boundary09408 screenA322300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9376 screenA322300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09408_09440 : List CellEndpoint := [
  ⟨3630885,3906356⟩,
  ⟨3630829,3906304⟩,
  ⟨3630774,3906253⟩,
  ⟨3630718,3906202⟩,
  ⟨3630663,3906150⟩,
  ⟨3630607,3906099⟩,
  ⟨3630552,3906047⟩,
  ⟨3630496,3905996⟩,
  ⟨3630441,3905945⟩,
  ⟨3630385,3905893⟩,
  ⟨3630330,3905842⟩,
  ⟨3630274,3905791⟩,
  ⟨3630219,3905739⟩,
  ⟨3630163,3905688⟩,
  ⟨3630108,3905637⟩,
  ⟨3630052,3905585⟩,
  ⟨3629997,3905534⟩,
  ⟨3629941,3905483⟩,
  ⟨3629886,3905431⟩,
  ⟨3629831,3905380⟩,
  ⟨3629775,3905329⟩,
  ⟨3629720,3905278⟩,
  ⟨3629664,3905226⟩,
  ⟨3629609,3905175⟩,
  ⟨3629553,3905124⟩,
  ⟨3629498,3905072⟩,
  ⟨3629443,3905021⟩,
  ⟨3629387,3904970⟩,
  ⟨3629332,3904919⟩,
  ⟨3629276,3904867⟩,
  ⟨3629221,3904816⟩,
  ⟨3629166,3904765⟩
]

theorem screenA322300Block09408_09440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09408 screenA322300Boundary09440 screenA322300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9408 screenA322300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09440_09472 : List CellEndpoint := [
  ⟨3629110,3904714⟩,
  ⟨3629055,3904662⟩,
  ⟨3629000,3904611⟩,
  ⟨3628944,3904560⟩,
  ⟨3628889,3904509⟩,
  ⟨3628833,3904458⟩,
  ⟨3628778,3904406⟩,
  ⟨3628723,3904355⟩,
  ⟨3628667,3904304⟩,
  ⟨3628612,3904253⟩,
  ⟨3628557,3904202⟩,
  ⟨3628501,3904150⟩,
  ⟨3628446,3904099⟩,
  ⟨3628391,3904048⟩,
  ⟨3628336,3903997⟩,
  ⟨3628280,3903946⟩,
  ⟨3628225,3903894⟩,
  ⟨3628170,3903843⟩,
  ⟨3628114,3903792⟩,
  ⟨3628059,3903741⟩,
  ⟨3628004,3903690⟩,
  ⟨3627949,3903639⟩,
  ⟨3627893,3903588⟩,
  ⟨3627838,3903536⟩,
  ⟨3627783,3903485⟩,
  ⟨3627728,3903434⟩,
  ⟨3627672,3903383⟩,
  ⟨3627617,3903332⟩,
  ⟨3627562,3903281⟩,
  ⟨3627507,3903230⟩,
  ⟨3627451,3903179⟩,
  ⟨3627396,3903128⟩
]

theorem screenA322300Block09440_09472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09440 screenA322300Boundary09472 screenA322300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9440 screenA322300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09472_09504 : List CellEndpoint := [
  ⟨3627341,3903076⟩,
  ⟨3627286,3903025⟩,
  ⟨3627230,3902974⟩,
  ⟨3627175,3902923⟩,
  ⟨3627120,3902872⟩,
  ⟨3627065,3902821⟩,
  ⟨3627010,3902770⟩,
  ⟨3626954,3902719⟩,
  ⟨3626899,3902668⟩,
  ⟨3626844,3902617⟩,
  ⟨3626789,3902566⟩,
  ⟨3626734,3902515⟩,
  ⟨3626679,3902464⟩,
  ⟨3626623,3902413⟩,
  ⟨3626568,3902362⟩,
  ⟨3626513,3902311⟩,
  ⟨3626458,3902260⟩,
  ⟨3626403,3902209⟩,
  ⟨3626348,3902158⟩,
  ⟨3626293,3902107⟩,
  ⟨3626237,3902056⟩,
  ⟨3626182,3902005⟩,
  ⟨3626127,3901954⟩,
  ⟨3626072,3901903⟩,
  ⟨3626017,3901852⟩,
  ⟨3625962,3901801⟩,
  ⟨3625907,3901750⟩,
  ⟨3625852,3901699⟩,
  ⟨3625797,3901648⟩,
  ⟨3625742,3901597⟩,
  ⟨3625687,3901546⟩,
  ⟨3625631,3901495⟩
]

theorem screenA322300Block09472_09504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09472 screenA322300Boundary09504 screenA322300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9472 screenA322300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09504_09536 : List CellEndpoint := [
  ⟨3625576,3901444⟩,
  ⟨3625521,3901393⟩,
  ⟨3625466,3901342⟩,
  ⟨3625411,3901291⟩,
  ⟨3625356,3901241⟩,
  ⟨3625301,3901190⟩,
  ⟨3625246,3901139⟩,
  ⟨3625191,3901088⟩,
  ⟨3625136,3901037⟩,
  ⟨3625081,3900986⟩,
  ⟨3625026,3900935⟩,
  ⟨3624971,3900884⟩,
  ⟨3624916,3900833⟩,
  ⟨3624861,3900782⟩,
  ⟨3624806,3900732⟩,
  ⟨3624751,3900681⟩,
  ⟨3624696,3900630⟩,
  ⟨3624641,3900579⟩,
  ⟨3624586,3900528⟩,
  ⟨3624531,3900477⟩,
  ⟨3624476,3900427⟩,
  ⟨3624421,3900376⟩,
  ⟨3624366,3900325⟩,
  ⟨3624311,3900274⟩,
  ⟨3624256,3900223⟩,
  ⟨3624201,3900172⟩,
  ⟨3624146,3900122⟩,
  ⟨3624091,3900071⟩,
  ⟨3624036,3900020⟩,
  ⟨3623982,3899969⟩,
  ⟨3623927,3899918⟩,
  ⟨3623872,3899868⟩
]

theorem screenA322300Block09504_09536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09504 screenA322300Boundary09536 screenA322300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9504 screenA322300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09536_09568 : List CellEndpoint := [
  ⟨3623817,3899817⟩,
  ⟨3623762,3899766⟩,
  ⟨3623707,3899715⟩,
  ⟨3623652,3899664⟩,
  ⟨3623597,3899614⟩,
  ⟨3623542,3899563⟩,
  ⟨3623487,3899512⟩,
  ⟨3623432,3899461⟩,
  ⟨3623378,3899411⟩,
  ⟨3623323,3899360⟩,
  ⟨3623268,3899309⟩,
  ⟨3623213,3899259⟩,
  ⟨3623158,3899208⟩,
  ⟨3623103,3899157⟩,
  ⟨3623048,3899106⟩,
  ⟨3622994,3899056⟩,
  ⟨3622939,3899005⟩,
  ⟨3622884,3898954⟩,
  ⟨3622829,3898904⟩,
  ⟨3622774,3898853⟩,
  ⟨3622719,3898802⟩,
  ⟨3622665,3898751⟩,
  ⟨3622610,3898701⟩,
  ⟨3622555,3898650⟩,
  ⟨3622500,3898599⟩,
  ⟨3622445,3898549⟩,
  ⟨3622390,3898498⟩,
  ⟨3622336,3898447⟩,
  ⟨3622281,3898397⟩,
  ⟨3622226,3898346⟩,
  ⟨3622171,3898296⟩,
  ⟨3622117,3898245⟩
]

theorem screenA322300Block09536_09568 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09536 screenA322300Boundary09568 screenA322300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9536 screenA322300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09568_09600 : List CellEndpoint := [
  ⟨3622062,3898194⟩,
  ⟨3622007,3898144⟩,
  ⟨3621952,3898093⟩,
  ⟨3621898,3898042⟩,
  ⟨3621843,3897992⟩,
  ⟨3621788,3897941⟩,
  ⟨3621733,3897891⟩,
  ⟨3621679,3897840⟩,
  ⟨3621624,3897789⟩,
  ⟨3621569,3897739⟩,
  ⟨3621514,3897688⟩,
  ⟨3621460,3897638⟩,
  ⟨3621405,3897587⟩,
  ⟨3621350,3897536⟩,
  ⟨3621296,3897486⟩,
  ⟨3621241,3897435⟩,
  ⟨3621186,3897385⟩,
  ⟨3621131,3897334⟩,
  ⟨3621077,3897284⟩,
  ⟨3621022,3897233⟩,
  ⟨3620967,3897183⟩,
  ⟨3620913,3897132⟩,
  ⟨3620858,3897082⟩,
  ⟨3620803,3897031⟩,
  ⟨3620749,3896981⟩,
  ⟨3620694,3896930⟩,
  ⟨3620639,3896879⟩,
  ⟨3620585,3896829⟩,
  ⟨3620530,3896778⟩,
  ⟨3620476,3896728⟩,
  ⟨3620421,3896678⟩,
  ⟨3620366,3896627⟩
]

theorem screenA322300Block09568_09600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09568 screenA322300Boundary09600 screenA322300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9568 screenA322300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09600_09632 : List CellEndpoint := [
  ⟨3620312,3896577⟩,
  ⟨3620257,3896526⟩,
  ⟨3620202,3896476⟩,
  ⟨3620148,3896425⟩,
  ⟨3620093,3896375⟩,
  ⟨3620039,3896324⟩,
  ⟨3619984,3896274⟩,
  ⟨3619929,3896223⟩,
  ⟨3619875,3896173⟩,
  ⟨3619820,3896122⟩,
  ⟨3619766,3896072⟩,
  ⟨3619711,3896022⟩,
  ⟨3619657,3895971⟩,
  ⟨3619602,3895921⟩,
  ⟨3619548,3895870⟩,
  ⟨3619493,3895820⟩,
  ⟨3619438,3895769⟩,
  ⟨3619384,3895719⟩,
  ⟨3619329,3895669⟩,
  ⟨3619275,3895618⟩,
  ⟨3619220,3895568⟩,
  ⟨3619166,3895517⟩,
  ⟨3619111,3895467⟩,
  ⟨3619057,3895417⟩,
  ⟨3619002,3895366⟩,
  ⟨3618948,3895316⟩,
  ⟨3618893,3895266⟩,
  ⟨3618839,3895215⟩,
  ⟨3618784,3895165⟩,
  ⟨3618730,3895115⟩,
  ⟨3618675,3895064⟩,
  ⟨3618621,3895014⟩
]

theorem screenA322300Block09600_09632 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09600 screenA322300Boundary09632 screenA322300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9600 screenA322300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09632_09664 : List CellEndpoint := [
  ⟨3618567,3894964⟩,
  ⟨3618512,3894913⟩,
  ⟨3618458,3894863⟩,
  ⟨3618403,3894813⟩,
  ⟨3618349,3894762⟩,
  ⟨3618294,3894712⟩,
  ⟨3618240,3894662⟩,
  ⟨3618185,3894611⟩,
  ⟨3618131,3894561⟩,
  ⟨3618077,3894511⟩,
  ⟨3618022,3894461⟩,
  ⟨3617968,3894410⟩,
  ⟨3617913,3894360⟩,
  ⟨3617859,3894310⟩,
  ⟨3617805,3894259⟩,
  ⟨3617750,3894209⟩,
  ⟨3617696,3894159⟩,
  ⟨3617641,3894109⟩,
  ⟨3617587,3894058⟩,
  ⟨3617533,3894008⟩,
  ⟨3617478,3893958⟩,
  ⟨3617424,3893908⟩,
  ⟨3617369,3893857⟩,
  ⟨3617315,3893807⟩,
  ⟨3617261,3893757⟩,
  ⟨3617206,3893707⟩,
  ⟨3617152,3893657⟩,
  ⟨3617098,3893606⟩,
  ⟨3617043,3893556⟩,
  ⟨3616989,3893506⟩,
  ⟨3616935,3893456⟩,
  ⟨3616880,3893406⟩
]

theorem screenA322300Block09632_09664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09632 screenA322300Boundary09664 screenA322300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9632 screenA322300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09664_09696 : List CellEndpoint := [
  ⟨3616826,3893355⟩,
  ⟨3616772,3893305⟩,
  ⟨3616717,3893255⟩,
  ⟨3616663,3893205⟩,
  ⟨3616609,3893155⟩,
  ⟨3616554,3893105⟩,
  ⟨3616500,3893054⟩,
  ⟨3616446,3893004⟩,
  ⟨3616392,3892954⟩,
  ⟨3616337,3892904⟩,
  ⟨3616283,3892854⟩,
  ⟨3616229,3892804⟩,
  ⟨3616174,3892754⟩,
  ⟨3616120,3892703⟩,
  ⟨3616066,3892653⟩,
  ⟨3616012,3892603⟩,
  ⟨3615957,3892553⟩,
  ⟨3615903,3892503⟩,
  ⟨3615849,3892453⟩,
  ⟨3615795,3892403⟩,
  ⟨3615740,3892353⟩,
  ⟨3615686,3892303⟩,
  ⟨3615632,3892252⟩,
  ⟨3615578,3892202⟩,
  ⟨3615524,3892152⟩,
  ⟨3615469,3892102⟩,
  ⟨3615415,3892052⟩,
  ⟨3615361,3892002⟩,
  ⟨3615307,3891952⟩,
  ⟨3615253,3891902⟩,
  ⟨3615198,3891852⟩,
  ⟨3615144,3891802⟩
]

theorem screenA322300Block09664_09696 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09664 screenA322300Boundary09696 screenA322300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9664 screenA322300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09696_09728 : List CellEndpoint := [
  ⟨3615090,3891752⟩,
  ⟨3615036,3891702⟩,
  ⟨3614982,3891652⟩,
  ⟨3614927,3891602⟩,
  ⟨3614873,3891552⟩,
  ⟨3614819,3891502⟩,
  ⟨3614765,3891452⟩,
  ⟨3614711,3891402⟩,
  ⟨3614657,3891352⟩,
  ⟨3614603,3891302⟩,
  ⟨3614548,3891252⟩,
  ⟨3614494,3891202⟩,
  ⟨3614440,3891152⟩,
  ⟨3614386,3891102⟩,
  ⟨3614332,3891052⟩,
  ⟨3614278,3891002⟩,
  ⟨3614224,3890952⟩,
  ⟨3614170,3890902⟩,
  ⟨3614116,3890852⟩,
  ⟨3614061,3890802⟩,
  ⟨3614007,3890752⟩,
  ⟨3613953,3890702⟩,
  ⟨3613899,3890652⟩,
  ⟨3613845,3890602⟩,
  ⟨3613791,3890552⟩,
  ⟨3613737,3890502⟩,
  ⟨3613683,3890453⟩,
  ⟨3613629,3890403⟩,
  ⟨3613575,3890353⟩,
  ⟨3613521,3890303⟩,
  ⟨3613467,3890253⟩,
  ⟨3613413,3890203⟩
]

theorem screenA322300Block09696_09728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09696 screenA322300Boundary09728 screenA322300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 9696 screenA322300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows09216_09280 : List CellEndpoint := screenA322300Rows09216_09248++screenA322300Rows09248_09280
theorem screenA322300Block09216_09280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary09280 screenA322300Rows09216_09280 :=
  screenA322300Block09216_09248.append screenA322300Block09248_09280

def screenA322300Rows09280_09344 : List CellEndpoint := screenA322300Rows09280_09312++screenA322300Rows09312_09344
theorem screenA322300Block09280_09344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09280 screenA322300Boundary09344 screenA322300Rows09280_09344 :=
  screenA322300Block09280_09312.append screenA322300Block09312_09344

def screenA322300Rows09216_09344 : List CellEndpoint := screenA322300Rows09216_09280++screenA322300Rows09280_09344
theorem screenA322300Block09216_09344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary09344 screenA322300Rows09216_09344 :=
  screenA322300Block09216_09280.append screenA322300Block09280_09344

def screenA322300Rows09344_09408 : List CellEndpoint := screenA322300Rows09344_09376++screenA322300Rows09376_09408
theorem screenA322300Block09344_09408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09344 screenA322300Boundary09408 screenA322300Rows09344_09408 :=
  screenA322300Block09344_09376.append screenA322300Block09376_09408

def screenA322300Rows09408_09472 : List CellEndpoint := screenA322300Rows09408_09440++screenA322300Rows09440_09472
theorem screenA322300Block09408_09472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09408 screenA322300Boundary09472 screenA322300Rows09408_09472 :=
  screenA322300Block09408_09440.append screenA322300Block09440_09472

def screenA322300Rows09344_09472 : List CellEndpoint := screenA322300Rows09344_09408++screenA322300Rows09408_09472
theorem screenA322300Block09344_09472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09344 screenA322300Boundary09472 screenA322300Rows09344_09472 :=
  screenA322300Block09344_09408.append screenA322300Block09408_09472

def screenA322300Rows09216_09472 : List CellEndpoint := screenA322300Rows09216_09344++screenA322300Rows09344_09472
theorem screenA322300Block09216_09472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary09472 screenA322300Rows09216_09472 :=
  screenA322300Block09216_09344.append screenA322300Block09344_09472

def screenA322300Rows09472_09536 : List CellEndpoint := screenA322300Rows09472_09504++screenA322300Rows09504_09536
theorem screenA322300Block09472_09536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09472 screenA322300Boundary09536 screenA322300Rows09472_09536 :=
  screenA322300Block09472_09504.append screenA322300Block09504_09536

def screenA322300Rows09536_09600 : List CellEndpoint := screenA322300Rows09536_09568++screenA322300Rows09568_09600
theorem screenA322300Block09536_09600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09536 screenA322300Boundary09600 screenA322300Rows09536_09600 :=
  screenA322300Block09536_09568.append screenA322300Block09568_09600

def screenA322300Rows09472_09600 : List CellEndpoint := screenA322300Rows09472_09536++screenA322300Rows09536_09600
theorem screenA322300Block09472_09600 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09472 screenA322300Boundary09600 screenA322300Rows09472_09600 :=
  screenA322300Block09472_09536.append screenA322300Block09536_09600

def screenA322300Rows09600_09664 : List CellEndpoint := screenA322300Rows09600_09632++screenA322300Rows09632_09664
theorem screenA322300Block09600_09664 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09600 screenA322300Boundary09664 screenA322300Rows09600_09664 :=
  screenA322300Block09600_09632.append screenA322300Block09632_09664

def screenA322300Rows09664_09728 : List CellEndpoint := screenA322300Rows09664_09696++screenA322300Rows09696_09728
theorem screenA322300Block09664_09728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09664 screenA322300Boundary09728 screenA322300Rows09664_09728 :=
  screenA322300Block09664_09696.append screenA322300Block09696_09728

def screenA322300Rows09600_09728 : List CellEndpoint := screenA322300Rows09600_09664++screenA322300Rows09664_09728
theorem screenA322300Block09600_09728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09600 screenA322300Boundary09728 screenA322300Rows09600_09728 :=
  screenA322300Block09600_09664.append screenA322300Block09664_09728

def screenA322300Rows09472_09728 : List CellEndpoint := screenA322300Rows09472_09600++screenA322300Rows09600_09728
theorem screenA322300Block09472_09728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09472 screenA322300Boundary09728 screenA322300Rows09472_09728 :=
  screenA322300Block09472_09600.append screenA322300Block09600_09728

def screenA322300Rows09216_09728 : List CellEndpoint := screenA322300Rows09216_09472++screenA322300Rows09472_09728
theorem screenA322300Block09216_09728 : GridCertificateBlock screenA322300Parameters screenA322300Boundary09216 screenA322300Boundary09728 screenA322300Rows09216_09728 :=
  screenA322300Block09216_09472.append screenA322300Block09472_09728

end V8.RealModel.ScreenGrid
