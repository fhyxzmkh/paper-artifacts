import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows08448_08480 : List CellEndpoint := [
  ⟨3636868,3911455⟩,
  ⟨3636807,3911398⟩,
  ⟨3636745,3911341⟩,
  ⟨3636684,3911284⟩,
  ⟨3636622,3911226⟩,
  ⟨3636561,3911169⟩,
  ⟨3636499,3911112⟩,
  ⟨3636438,3911055⟩,
  ⟨3636377,3910998⟩,
  ⟨3636315,3910941⟩,
  ⟨3636254,3910884⟩,
  ⟨3636192,3910827⟩,
  ⟨3636131,3910770⟩,
  ⟨3636070,3910712⟩,
  ⟨3636008,3910655⟩,
  ⟨3635947,3910598⟩,
  ⟨3635886,3910541⟩,
  ⟨3635824,3910484⟩,
  ⟨3635763,3910427⟩,
  ⟨3635701,3910370⟩,
  ⟨3635640,3910313⟩,
  ⟨3635579,3910256⟩,
  ⟨3635517,3910199⟩,
  ⟨3635456,3910142⟩,
  ⟨3635395,3910085⟩,
  ⟨3635334,3910028⟩,
  ⟨3635272,3909971⟩,
  ⟨3635211,3909914⟩,
  ⟨3635150,3909857⟩,
  ⟨3635088,3909800⟩,
  ⟨3635027,3909743⟩,
  ⟨3634966,3909686⟩
]

theorem screenA268900Block08448_08480 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08448 screenA268900Boundary08480 screenA268900Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8448 screenA268900Rows08448_08480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08480_08512 : List CellEndpoint := [
  ⟨3634905,3909629⟩,
  ⟨3634843,3909572⟩,
  ⟨3634782,3909515⟩,
  ⟨3634721,3909458⟩,
  ⟨3634660,3909401⟩,
  ⟨3634598,3909344⟩,
  ⟨3634537,3909287⟩,
  ⟨3634476,3909230⟩,
  ⟨3634415,3909173⟩,
  ⟨3634353,3909116⟩,
  ⟨3634292,3909059⟩,
  ⟨3634231,3909002⟩,
  ⟨3634170,3908946⟩,
  ⟨3634109,3908889⟩,
  ⟨3634048,3908832⟩,
  ⟨3633986,3908775⟩,
  ⟨3633925,3908718⟩,
  ⟨3633864,3908661⟩,
  ⟨3633803,3908604⟩,
  ⟨3633742,3908547⟩,
  ⟨3633681,3908491⟩,
  ⟨3633619,3908434⟩,
  ⟨3633558,3908377⟩,
  ⟨3633497,3908320⟩,
  ⟨3633436,3908263⟩,
  ⟨3633375,3908206⟩,
  ⟨3633314,3908150⟩,
  ⟨3633253,3908093⟩,
  ⟨3633192,3908036⟩,
  ⟨3633131,3907979⟩,
  ⟨3633070,3907922⟩,
  ⟨3633008,3907865⟩
]

theorem screenA268900Block08480_08512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08480 screenA268900Boundary08512 screenA268900Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8480 screenA268900Rows08480_08512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08512_08544 : List CellEndpoint := [
  ⟨3632947,3907809⟩,
  ⟨3632886,3907752⟩,
  ⟨3632825,3907695⟩,
  ⟨3632764,3907638⟩,
  ⟨3632703,3907582⟩,
  ⟨3632642,3907525⟩,
  ⟨3632581,3907468⟩,
  ⟨3632520,3907411⟩,
  ⟨3632459,3907355⟩,
  ⟨3632398,3907298⟩,
  ⟨3632337,3907241⟩,
  ⟨3632276,3907184⟩,
  ⟨3632215,3907128⟩,
  ⟨3632154,3907071⟩,
  ⟨3632093,3907014⟩,
  ⟨3632032,3906958⟩,
  ⟨3631971,3906901⟩,
  ⟨3631910,3906844⟩,
  ⟨3631849,3906788⟩,
  ⟨3631788,3906731⟩,
  ⟨3631727,3906674⟩,
  ⟨3631666,3906618⟩,
  ⟨3631606,3906561⟩,
  ⟨3631545,3906504⟩,
  ⟨3631484,3906448⟩,
  ⟨3631423,3906391⟩,
  ⟨3631362,3906334⟩,
  ⟨3631301,3906278⟩,
  ⟨3631240,3906221⟩,
  ⟨3631179,3906164⟩,
  ⟨3631118,3906108⟩,
  ⟨3631057,3906051⟩
]

theorem screenA268900Block08512_08544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08512 screenA268900Boundary08544 screenA268900Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8512 screenA268900Rows08512_08544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08544_08576 : List CellEndpoint := [
  ⟨3630997,3905995⟩,
  ⟨3630936,3905938⟩,
  ⟨3630875,3905881⟩,
  ⟨3630814,3905825⟩,
  ⟨3630753,3905768⟩,
  ⟨3630692,3905712⟩,
  ⟨3630631,3905655⟩,
  ⟨3630571,3905599⟩,
  ⟨3630510,3905542⟩,
  ⟨3630449,3905485⟩,
  ⟨3630388,3905429⟩,
  ⟨3630327,3905372⟩,
  ⟨3630266,3905316⟩,
  ⟨3630206,3905259⟩,
  ⟨3630145,3905203⟩,
  ⟨3630084,3905146⟩,
  ⟨3630023,3905090⟩,
  ⟨3629962,3905033⟩,
  ⟨3629902,3904977⟩,
  ⟨3629841,3904920⟩,
  ⟨3629780,3904864⟩,
  ⟨3629719,3904807⟩,
  ⟨3629659,3904751⟩,
  ⟨3629598,3904694⟩,
  ⟨3629537,3904638⟩,
  ⟨3629476,3904582⟩,
  ⟨3629416,3904525⟩,
  ⟨3629355,3904469⟩,
  ⟨3629294,3904412⟩,
  ⟨3629233,3904356⟩,
  ⟨3629173,3904299⟩,
  ⟨3629112,3904243⟩
]

theorem screenA268900Block08544_08576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08544 screenA268900Boundary08576 screenA268900Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8544 screenA268900Rows08544_08576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08576_08608 : List CellEndpoint := [
  ⟨3629051,3904187⟩,
  ⟨3628991,3904130⟩,
  ⟨3628930,3904074⟩,
  ⟨3628869,3904017⟩,
  ⟨3628809,3903961⟩,
  ⟨3628748,3903905⟩,
  ⟨3628687,3903848⟩,
  ⟨3628627,3903792⟩,
  ⟨3628566,3903735⟩,
  ⟨3628505,3903679⟩,
  ⟨3628445,3903623⟩,
  ⟨3628384,3903566⟩,
  ⟨3628323,3903510⟩,
  ⟨3628263,3903454⟩,
  ⟨3628202,3903397⟩,
  ⟨3628142,3903341⟩,
  ⟨3628081,3903285⟩,
  ⟨3628020,3903228⟩,
  ⟨3627960,3903172⟩,
  ⟨3627899,3903116⟩,
  ⟨3627839,3903060⟩,
  ⟨3627778,3903003⟩,
  ⟨3627718,3902947⟩,
  ⟨3627657,3902891⟩,
  ⟨3627596,3902834⟩,
  ⟨3627536,3902778⟩,
  ⟨3627475,3902722⟩,
  ⟨3627415,3902666⟩,
  ⟨3627354,3902609⟩,
  ⟨3627294,3902553⟩,
  ⟨3627233,3902497⟩,
  ⟨3627173,3902441⟩
]

theorem screenA268900Block08576_08608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08576 screenA268900Boundary08608 screenA268900Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8576 screenA268900Rows08576_08608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08608_08640 : List CellEndpoint := [
  ⟨3627112,3902385⟩,
  ⟨3627052,3902328⟩,
  ⟨3626991,3902272⟩,
  ⟨3626931,3902216⟩,
  ⟨3626870,3902160⟩,
  ⟨3626810,3902103⟩,
  ⟨3626749,3902047⟩,
  ⟨3626689,3901991⟩,
  ⟨3626628,3901935⟩,
  ⟨3626568,3901879⟩,
  ⟨3626508,3901823⟩,
  ⟨3626447,3901766⟩,
  ⟨3626387,3901710⟩,
  ⟨3626326,3901654⟩,
  ⟨3626266,3901598⟩,
  ⟨3626205,3901542⟩,
  ⟨3626145,3901486⟩,
  ⟨3626085,3901430⟩,
  ⟨3626024,3901373⟩,
  ⟨3625964,3901317⟩,
  ⟨3625904,3901261⟩,
  ⟨3625843,3901205⟩,
  ⟨3625783,3901149⟩,
  ⟨3625722,3901093⟩,
  ⟨3625662,3901037⟩,
  ⟨3625602,3900981⟩,
  ⟨3625541,3900925⟩,
  ⟨3625481,3900869⟩,
  ⟨3625421,3900813⟩,
  ⟨3625360,3900757⟩,
  ⟨3625300,3900700⟩,
  ⟨3625240,3900644⟩
]

theorem screenA268900Block08608_08640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08608 screenA268900Boundary08640 screenA268900Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8608 screenA268900Rows08608_08640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08640_08672 : List CellEndpoint := [
  ⟨3625179,3900588⟩,
  ⟨3625119,3900532⟩,
  ⟨3625059,3900476⟩,
  ⟨3624998,3900420⟩,
  ⟨3624938,3900364⟩,
  ⟨3624878,3900308⟩,
  ⟨3624818,3900252⟩,
  ⟨3624757,3900196⟩,
  ⟨3624697,3900140⟩,
  ⟨3624637,3900084⟩,
  ⟨3624577,3900028⟩,
  ⟨3624516,3899972⟩,
  ⟨3624456,3899916⟩,
  ⟨3624396,3899860⟩,
  ⟨3624336,3899804⟩,
  ⟨3624275,3899748⟩,
  ⟨3624215,3899693⟩,
  ⟨3624155,3899637⟩,
  ⟨3624095,3899581⟩,
  ⟨3624035,3899525⟩,
  ⟨3623974,3899469⟩,
  ⟨3623914,3899413⟩,
  ⟨3623854,3899357⟩,
  ⟨3623794,3899301⟩,
  ⟨3623734,3899245⟩,
  ⟨3623673,3899189⟩,
  ⟨3623613,3899133⟩,
  ⟨3623553,3899078⟩,
  ⟨3623493,3899022⟩,
  ⟨3623433,3898966⟩,
  ⟨3623373,3898910⟩,
  ⟨3623313,3898854⟩
]

theorem screenA268900Block08640_08672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08640 screenA268900Boundary08672 screenA268900Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8640 screenA268900Rows08640_08672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08672_08704 : List CellEndpoint := [
  ⟨3623252,3898798⟩,
  ⟨3623192,3898742⟩,
  ⟨3623132,3898686⟩,
  ⟨3623072,3898631⟩,
  ⟨3623012,3898575⟩,
  ⟨3622952,3898519⟩,
  ⟨3622892,3898463⟩,
  ⟨3622832,3898407⟩,
  ⟨3622772,3898352⟩,
  ⟨3622711,3898296⟩,
  ⟨3622651,3898240⟩,
  ⟨3622591,3898184⟩,
  ⟨3622531,3898128⟩,
  ⟨3622471,3898073⟩,
  ⟨3622411,3898017⟩,
  ⟨3622351,3897961⟩,
  ⟨3622291,3897905⟩,
  ⟨3622231,3897850⟩,
  ⟨3622171,3897794⟩,
  ⟨3622111,3897738⟩,
  ⟨3622051,3897682⟩,
  ⟨3621991,3897627⟩,
  ⟨3621931,3897571⟩,
  ⟨3621871,3897515⟩,
  ⟨3621811,3897459⟩,
  ⟨3621751,3897404⟩,
  ⟨3621691,3897348⟩,
  ⟨3621631,3897292⟩,
  ⟨3621571,3897237⟩,
  ⟨3621511,3897181⟩,
  ⟨3621451,3897125⟩,
  ⟨3621391,3897069⟩
]

theorem screenA268900Block08672_08704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08672 screenA268900Boundary08704 screenA268900Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8672 screenA268900Rows08672_08704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08448_08512 : List CellEndpoint := screenA268900Rows08448_08480++screenA268900Rows08480_08512
theorem screenA268900Block08448_08512 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08448 screenA268900Boundary08512 screenA268900Rows08448_08512 :=
  screenA268900Block08448_08480.append screenA268900Block08480_08512

def screenA268900Rows08512_08576 : List CellEndpoint := screenA268900Rows08512_08544++screenA268900Rows08544_08576
theorem screenA268900Block08512_08576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08512 screenA268900Boundary08576 screenA268900Rows08512_08576 :=
  screenA268900Block08512_08544.append screenA268900Block08544_08576

def screenA268900Rows08448_08576 : List CellEndpoint := screenA268900Rows08448_08512++screenA268900Rows08512_08576
theorem screenA268900Block08448_08576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08448 screenA268900Boundary08576 screenA268900Rows08448_08576 :=
  screenA268900Block08448_08512.append screenA268900Block08512_08576

def screenA268900Rows08576_08640 : List CellEndpoint := screenA268900Rows08576_08608++screenA268900Rows08608_08640
theorem screenA268900Block08576_08640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08576 screenA268900Boundary08640 screenA268900Rows08576_08640 :=
  screenA268900Block08576_08608.append screenA268900Block08608_08640

def screenA268900Rows08640_08704 : List CellEndpoint := screenA268900Rows08640_08672++screenA268900Rows08672_08704
theorem screenA268900Block08640_08704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08640 screenA268900Boundary08704 screenA268900Rows08640_08704 :=
  screenA268900Block08640_08672.append screenA268900Block08672_08704

def screenA268900Rows08576_08704 : List CellEndpoint := screenA268900Rows08576_08640++screenA268900Rows08640_08704
theorem screenA268900Block08576_08704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08576 screenA268900Boundary08704 screenA268900Rows08576_08704 :=
  screenA268900Block08576_08640.append screenA268900Block08640_08704

def screenA268900Rows08448_08704 : List CellEndpoint := screenA268900Rows08448_08576++screenA268900Rows08576_08704
theorem screenA268900Block08448_08704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08448 screenA268900Boundary08704 screenA268900Rows08448_08704 :=
  screenA268900Block08448_08576.append screenA268900Block08576_08704

end V8.RealModel.ScreenGrid
