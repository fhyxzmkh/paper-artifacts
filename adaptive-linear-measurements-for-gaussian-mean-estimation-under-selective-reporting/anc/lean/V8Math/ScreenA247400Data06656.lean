import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows06656_06688 : List CellEndpoint := [
  ⟨3737204,4005199⟩,
  ⟨3737129,4005128⟩,
  ⟨3737053,4005057⟩,
  ⟨3736977,4004986⟩,
  ⟨3736901,4004915⟩,
  ⟨3736826,4004844⟩,
  ⟨3736750,4004774⟩,
  ⟨3736674,4004703⟩,
  ⟨3736599,4004632⟩,
  ⟨3736523,4004561⟩,
  ⟨3736447,4004490⟩,
  ⟨3736372,4004419⟩,
  ⟨3736296,4004348⟩,
  ⟨3736220,4004277⟩,
  ⟨3736145,4004206⟩,
  ⟨3736069,4004135⟩,
  ⟨3735994,4004064⟩,
  ⟨3735918,4003993⟩,
  ⟨3735842,4003923⟩,
  ⟨3735767,4003852⟩,
  ⟨3735691,4003781⟩,
  ⟨3735616,4003710⟩,
  ⟨3735540,4003639⟩,
  ⟨3735465,4003568⟩,
  ⟨3735389,4003498⟩,
  ⟨3735314,4003427⟩,
  ⟨3735238,4003356⟩,
  ⟨3735163,4003285⟩,
  ⟨3735087,4003214⟩,
  ⟨3735012,4003144⟩,
  ⟨3734936,4003073⟩,
  ⟨3734861,4003002⟩
]

theorem screenA247400Block06656_06688 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06656 screenA247400Boundary06688 screenA247400Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6656 screenA247400Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06688_06720 : List CellEndpoint := [
  ⟨3734785,4002932⟩,
  ⟨3734710,4002861⟩,
  ⟨3734635,4002790⟩,
  ⟨3734559,4002719⟩,
  ⟨3734484,4002649⟩,
  ⟨3734408,4002578⟩,
  ⟨3734333,4002507⟩,
  ⟨3734258,4002437⟩,
  ⟨3734182,4002366⟩,
  ⟨3734107,4002295⟩,
  ⟨3734031,4002225⟩,
  ⟨3733956,4002154⟩,
  ⟨3733881,4002084⟩,
  ⟨3733805,4002013⟩,
  ⟨3733730,4001942⟩,
  ⟨3733655,4001872⟩,
  ⟨3733580,4001801⟩,
  ⟨3733504,4001731⟩,
  ⟨3733429,4001660⟩,
  ⟨3733354,4001589⟩,
  ⟨3733279,4001519⟩,
  ⟨3733203,4001448⟩,
  ⟨3733128,4001378⟩,
  ⟨3733053,4001307⟩,
  ⟨3732978,4001237⟩,
  ⟨3732902,4001166⟩,
  ⟨3732827,4001096⟩,
  ⟨3732752,4001025⟩,
  ⟨3732677,4000955⟩,
  ⟨3732602,4000885⟩,
  ⟨3732527,4000814⟩,
  ⟨3732451,4000744⟩
]

theorem screenA247400Block06688_06720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06688 screenA247400Boundary06720 screenA247400Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6688 screenA247400Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06720_06752 : List CellEndpoint := [
  ⟨3732376,4000673⟩,
  ⟨3732301,4000603⟩,
  ⟨3732226,4000532⟩,
  ⟨3732151,4000462⟩,
  ⟨3732076,4000392⟩,
  ⟨3732001,4000321⟩,
  ⟨3731926,4000251⟩,
  ⟨3731851,4000181⟩,
  ⟨3731776,4000110⟩,
  ⟨3731700,4000040⟩,
  ⟨3731625,3999969⟩,
  ⟨3731550,3999899⟩,
  ⟨3731475,3999829⟩,
  ⟨3731400,3999759⟩,
  ⟨3731325,3999688⟩,
  ⟨3731250,3999618⟩,
  ⟨3731175,3999548⟩,
  ⟨3731100,3999477⟩,
  ⟨3731026,3999407⟩,
  ⟨3730951,3999337⟩,
  ⟨3730876,3999267⟩,
  ⟨3730801,3999196⟩,
  ⟨3730726,3999126⟩,
  ⟨3730651,3999056⟩,
  ⟨3730576,3998986⟩,
  ⟨3730501,3998916⟩,
  ⟨3730426,3998845⟩,
  ⟨3730351,3998775⟩,
  ⟨3730276,3998705⟩,
  ⟨3730202,3998635⟩,
  ⟨3730127,3998565⟩,
  ⟨3730052,3998495⟩
]

theorem screenA247400Block06720_06752 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06720 screenA247400Boundary06752 screenA247400Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6720 screenA247400Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06752_06784 : List CellEndpoint := [
  ⟨3729977,3998425⟩,
  ⟨3729902,3998354⟩,
  ⟨3729827,3998284⟩,
  ⟨3729753,3998214⟩,
  ⟨3729678,3998144⟩,
  ⟨3729603,3998074⟩,
  ⟨3729528,3998004⟩,
  ⟨3729454,3997934⟩,
  ⟨3729379,3997864⟩,
  ⟨3729304,3997794⟩,
  ⟨3729229,3997724⟩,
  ⟨3729155,3997654⟩,
  ⟨3729080,3997584⟩,
  ⟨3729005,3997514⟩,
  ⟨3728931,3997444⟩,
  ⟨3728856,3997374⟩,
  ⟨3728781,3997304⟩,
  ⟨3728707,3997234⟩,
  ⟨3728632,3997164⟩,
  ⟨3728557,3997094⟩,
  ⟨3728483,3997024⟩,
  ⟨3728408,3996954⟩,
  ⟨3728333,3996884⟩,
  ⟨3728259,3996814⟩,
  ⟨3728184,3996744⟩,
  ⟨3728110,3996674⟩,
  ⟨3728035,3996604⟩,
  ⟨3727961,3996535⟩,
  ⟨3727886,3996465⟩,
  ⟨3727811,3996395⟩,
  ⟨3727737,3996325⟩,
  ⟨3727662,3996255⟩
]

theorem screenA247400Block06752_06784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06752 screenA247400Boundary06784 screenA247400Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6752 screenA247400Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06784_06816 : List CellEndpoint := [
  ⟨3727588,3996185⟩,
  ⟨3727513,3996115⟩,
  ⟨3727439,3996046⟩,
  ⟨3727364,3995976⟩,
  ⟨3727290,3995906⟩,
  ⟨3727215,3995836⟩,
  ⟨3727141,3995766⟩,
  ⟨3727066,3995697⟩,
  ⟨3726992,3995627⟩,
  ⟨3726918,3995557⟩,
  ⟨3726843,3995487⟩,
  ⟨3726769,3995418⟩,
  ⟨3726694,3995348⟩,
  ⟨3726620,3995278⟩,
  ⟨3726546,3995209⟩,
  ⟨3726471,3995139⟩,
  ⟨3726397,3995069⟩,
  ⟨3726322,3995000⟩,
  ⟨3726248,3994930⟩,
  ⟨3726174,3994860⟩,
  ⟨3726099,3994791⟩,
  ⟨3726025,3994721⟩,
  ⟨3725951,3994651⟩,
  ⟨3725876,3994582⟩,
  ⟨3725802,3994512⟩,
  ⟨3725728,3994442⟩,
  ⟨3725654,3994373⟩,
  ⟨3725579,3994303⟩,
  ⟨3725505,3994234⟩,
  ⟨3725431,3994164⟩,
  ⟨3725357,3994095⟩,
  ⟨3725282,3994025⟩
]

theorem screenA247400Block06784_06816 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06784 screenA247400Boundary06816 screenA247400Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6784 screenA247400Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06816_06848 : List CellEndpoint := [
  ⟨3725208,3993955⟩,
  ⟨3725134,3993886⟩,
  ⟨3725060,3993816⟩,
  ⟨3724985,3993747⟩,
  ⟨3724911,3993677⟩,
  ⟨3724837,3993608⟩,
  ⟨3724763,3993538⟩,
  ⟨3724689,3993469⟩,
  ⟨3724615,3993400⟩,
  ⟨3724541,3993330⟩,
  ⟨3724466,3993261⟩,
  ⟨3724392,3993191⟩,
  ⟨3724318,3993122⟩,
  ⟨3724244,3993052⟩,
  ⟨3724170,3992983⟩,
  ⟨3724096,3992913⟩,
  ⟨3724022,3992844⟩,
  ⟨3723948,3992775⟩,
  ⟨3723874,3992705⟩,
  ⟨3723800,3992636⟩,
  ⟨3723726,3992567⟩,
  ⟨3723652,3992497⟩,
  ⟨3723578,3992428⟩,
  ⟨3723504,3992359⟩,
  ⟨3723430,3992289⟩,
  ⟨3723356,3992220⟩,
  ⟨3723282,3992151⟩,
  ⟨3723208,3992081⟩,
  ⟨3723134,3992012⟩,
  ⟨3723060,3991943⟩,
  ⟨3722986,3991874⟩,
  ⟨3722912,3991804⟩
]

theorem screenA247400Block06816_06848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06816 screenA247400Boundary06848 screenA247400Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6816 screenA247400Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06848_06880 : List CellEndpoint := [
  ⟨3722838,3991735⟩,
  ⟨3722764,3991666⟩,
  ⟨3722690,3991597⟩,
  ⟨3722616,3991527⟩,
  ⟨3722542,3991458⟩,
  ⟨3722469,3991389⟩,
  ⟨3722395,3991320⟩,
  ⟨3722321,3991251⟩,
  ⟨3722247,3991181⟩,
  ⟨3722173,3991112⟩,
  ⟨3722099,3991043⟩,
  ⟨3722025,3990974⟩,
  ⟨3721952,3990905⟩,
  ⟨3721878,3990836⟩,
  ⟨3721804,3990766⟩,
  ⟨3721730,3990697⟩,
  ⟨3721657,3990628⟩,
  ⟨3721583,3990559⟩,
  ⟨3721509,3990490⟩,
  ⟨3721435,3990421⟩,
  ⟨3721362,3990352⟩,
  ⟨3721288,3990283⟩,
  ⟨3721214,3990214⟩,
  ⟨3721140,3990145⟩,
  ⟨3721067,3990076⟩,
  ⟨3720993,3990007⟩,
  ⟨3720919,3989938⟩,
  ⟨3720846,3989869⟩,
  ⟨3720772,3989800⟩,
  ⟨3720698,3989731⟩,
  ⟨3720625,3989662⟩,
  ⟨3720551,3989593⟩
]

theorem screenA247400Block06848_06880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06848 screenA247400Boundary06880 screenA247400Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6848 screenA247400Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06880_06912 : List CellEndpoint := [
  ⟨3720478,3989524⟩,
  ⟨3720404,3989455⟩,
  ⟨3720330,3989386⟩,
  ⟨3720257,3989317⟩,
  ⟨3720183,3989248⟩,
  ⟨3720110,3989179⟩,
  ⟨3720036,3989110⟩,
  ⟨3719962,3989041⟩,
  ⟨3719889,3988972⟩,
  ⟨3719815,3988904⟩,
  ⟨3719742,3988835⟩,
  ⟨3719668,3988766⟩,
  ⟨3719595,3988697⟩,
  ⟨3719521,3988628⟩,
  ⟨3719448,3988559⟩,
  ⟨3719374,3988490⟩,
  ⟨3719301,3988422⟩,
  ⟨3719227,3988353⟩,
  ⟨3719154,3988284⟩,
  ⟨3719080,3988215⟩,
  ⟨3719007,3988146⟩,
  ⟨3718934,3988078⟩,
  ⟨3718860,3988009⟩,
  ⟨3718787,3987940⟩,
  ⟨3718713,3987871⟩,
  ⟨3718640,3987803⟩,
  ⟨3718567,3987734⟩,
  ⟨3718493,3987665⟩,
  ⟨3718420,3987596⟩,
  ⟨3718346,3987528⟩,
  ⟨3718273,3987459⟩,
  ⟨3718200,3987390⟩
]

theorem screenA247400Block06880_06912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06880 screenA247400Boundary06912 screenA247400Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6880 screenA247400Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06912_06944 : List CellEndpoint := [
  ⟨3718126,3987322⟩,
  ⟨3718053,3987253⟩,
  ⟨3717980,3987184⟩,
  ⟨3717906,3987116⟩,
  ⟨3717833,3987047⟩,
  ⟨3717760,3986978⟩,
  ⟨3717687,3986910⟩,
  ⟨3717613,3986841⟩,
  ⟨3717540,3986773⟩,
  ⟨3717467,3986704⟩,
  ⟨3717394,3986635⟩,
  ⟨3717320,3986567⟩,
  ⟨3717247,3986498⟩,
  ⟨3717174,3986430⟩,
  ⟨3717101,3986361⟩,
  ⟨3717027,3986293⟩,
  ⟨3716954,3986224⟩,
  ⟨3716881,3986156⟩,
  ⟨3716808,3986087⟩,
  ⟨3716735,3986019⟩,
  ⟨3716662,3985950⟩,
  ⟨3716588,3985882⟩,
  ⟨3716515,3985813⟩,
  ⟨3716442,3985745⟩,
  ⟨3716369,3985676⟩,
  ⟨3716296,3985608⟩,
  ⟨3716223,3985539⟩,
  ⟨3716150,3985471⟩,
  ⟨3716077,3985402⟩,
  ⟨3716004,3985334⟩,
  ⟨3715931,3985266⟩,
  ⟨3715858,3985197⟩
]

theorem screenA247400Block06912_06944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06912 screenA247400Boundary06944 screenA247400Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6912 screenA247400Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06944_06976 : List CellEndpoint := [
  ⟨3715785,3985129⟩,
  ⟨3715711,3985060⟩,
  ⟨3715638,3984992⟩,
  ⟨3715565,3984924⟩,
  ⟨3715492,3984855⟩,
  ⟨3715419,3984787⟩,
  ⟨3715346,3984719⟩,
  ⟨3715273,3984650⟩,
  ⟨3715201,3984582⟩,
  ⟨3715128,3984514⟩,
  ⟨3715055,3984445⟩,
  ⟨3714982,3984377⟩,
  ⟨3714909,3984309⟩,
  ⟨3714836,3984240⟩,
  ⟨3714763,3984172⟩,
  ⟨3714690,3984104⟩,
  ⟨3714617,3984036⟩,
  ⟨3714544,3983967⟩,
  ⟨3714471,3983899⟩,
  ⟨3714398,3983831⟩,
  ⟨3714326,3983763⟩,
  ⟨3714253,3983694⟩,
  ⟨3714180,3983626⟩,
  ⟨3714107,3983558⟩,
  ⟨3714034,3983490⟩,
  ⟨3713961,3983422⟩,
  ⟨3713889,3983354⟩,
  ⟨3713816,3983285⟩,
  ⟨3713743,3983217⟩,
  ⟨3713670,3983149⟩,
  ⟨3713598,3983081⟩,
  ⟨3713525,3983013⟩
]

theorem screenA247400Block06944_06976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06944 screenA247400Boundary06976 screenA247400Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6944 screenA247400Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06976_07008 : List CellEndpoint := [
  ⟨3713452,3982945⟩,
  ⟨3713379,3982877⟩,
  ⟨3713307,3982809⟩,
  ⟨3713234,3982740⟩,
  ⟨3713161,3982672⟩,
  ⟨3713088,3982604⟩,
  ⟨3713016,3982536⟩,
  ⟨3712943,3982468⟩,
  ⟨3712870,3982400⟩,
  ⟨3712798,3982332⟩,
  ⟨3712725,3982264⟩,
  ⟨3712652,3982196⟩,
  ⟨3712580,3982128⟩,
  ⟨3712507,3982060⟩,
  ⟨3712434,3981992⟩,
  ⟨3712362,3981924⟩,
  ⟨3712289,3981856⟩,
  ⟨3712217,3981788⟩,
  ⟨3712144,3981720⟩,
  ⟨3712071,3981652⟩,
  ⟨3711999,3981584⟩,
  ⟨3711926,3981516⟩,
  ⟨3711854,3981448⟩,
  ⟨3711781,3981381⟩,
  ⟨3711709,3981313⟩,
  ⟨3711636,3981245⟩,
  ⟨3711564,3981177⟩,
  ⟨3711491,3981109⟩,
  ⟨3711419,3981041⟩,
  ⟨3711346,3980973⟩,
  ⟨3711274,3980905⟩,
  ⟨3711201,3980838⟩
]

theorem screenA247400Block06976_07008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06976 screenA247400Boundary07008 screenA247400Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 6976 screenA247400Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07008_07040 : List CellEndpoint := [
  ⟨3711129,3980770⟩,
  ⟨3711056,3980702⟩,
  ⟨3710984,3980634⟩,
  ⟨3710911,3980566⟩,
  ⟨3710839,3980498⟩,
  ⟨3710767,3980431⟩,
  ⟨3710694,3980363⟩,
  ⟨3710622,3980295⟩,
  ⟨3710549,3980227⟩,
  ⟨3710477,3980160⟩,
  ⟨3710405,3980092⟩,
  ⟨3710332,3980024⟩,
  ⟨3710260,3979956⟩,
  ⟨3710187,3979889⟩,
  ⟨3710115,3979821⟩,
  ⟨3710043,3979753⟩,
  ⟨3709970,3979685⟩,
  ⟨3709898,3979618⟩,
  ⟨3709826,3979550⟩,
  ⟨3709753,3979482⟩,
  ⟨3709681,3979415⟩,
  ⟨3709609,3979347⟩,
  ⟨3709537,3979279⟩,
  ⟨3709464,3979212⟩,
  ⟨3709392,3979144⟩,
  ⟨3709320,3979077⟩,
  ⟨3709248,3979009⟩,
  ⟨3709175,3978941⟩,
  ⟨3709103,3978874⟩,
  ⟨3709031,3978806⟩,
  ⟨3708959,3978739⟩,
  ⟨3708887,3978671⟩
]

theorem screenA247400Block07008_07040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07008 screenA247400Boundary07040 screenA247400Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7008 screenA247400Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07040_07072 : List CellEndpoint := [
  ⟨3708814,3978603⟩,
  ⟨3708742,3978536⟩,
  ⟨3708670,3978468⟩,
  ⟨3708598,3978401⟩,
  ⟨3708526,3978333⟩,
  ⟨3708454,3978266⟩,
  ⟨3708381,3978198⟩,
  ⟨3708309,3978131⟩,
  ⟨3708237,3978063⟩,
  ⟨3708165,3977996⟩,
  ⟨3708093,3977928⟩,
  ⟨3708021,3977861⟩,
  ⟨3707949,3977793⟩,
  ⟨3707877,3977726⟩,
  ⟨3707805,3977659⟩,
  ⟨3707733,3977591⟩,
  ⟨3707661,3977524⟩,
  ⟨3707589,3977456⟩,
  ⟨3707517,3977389⟩,
  ⟨3707444,3977321⟩,
  ⟨3707372,3977254⟩,
  ⟨3707300,3977187⟩,
  ⟨3707228,3977119⟩,
  ⟨3707157,3977052⟩,
  ⟨3707085,3976985⟩,
  ⟨3707013,3976917⟩,
  ⟨3706941,3976850⟩,
  ⟨3706869,3976783⟩,
  ⟨3706797,3976715⟩,
  ⟨3706725,3976648⟩,
  ⟨3706653,3976581⟩,
  ⟨3706581,3976513⟩
]

theorem screenA247400Block07040_07072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07040 screenA247400Boundary07072 screenA247400Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7040 screenA247400Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07072_07104 : List CellEndpoint := [
  ⟨3706509,3976446⟩,
  ⟨3706437,3976379⟩,
  ⟨3706365,3976311⟩,
  ⟨3706293,3976244⟩,
  ⟨3706222,3976177⟩,
  ⟨3706150,3976110⟩,
  ⟨3706078,3976042⟩,
  ⟨3706006,3975975⟩,
  ⟨3705934,3975908⟩,
  ⟨3705862,3975841⟩,
  ⟨3705791,3975774⟩,
  ⟨3705719,3975706⟩,
  ⟨3705647,3975639⟩,
  ⟨3705575,3975572⟩,
  ⟨3705503,3975505⟩,
  ⟨3705432,3975438⟩,
  ⟨3705360,3975371⟩,
  ⟨3705288,3975303⟩,
  ⟨3705216,3975236⟩,
  ⟨3705145,3975169⟩,
  ⟨3705073,3975102⟩,
  ⟨3705001,3975035⟩,
  ⟨3704929,3974968⟩,
  ⟨3704858,3974901⟩,
  ⟨3704786,3974834⟩,
  ⟨3704714,3974767⟩,
  ⟨3704643,3974700⟩,
  ⟨3704571,3974632⟩,
  ⟨3704499,3974565⟩,
  ⟨3704428,3974498⟩,
  ⟨3704356,3974431⟩,
  ⟨3704284,3974364⟩
]

theorem screenA247400Block07072_07104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07072 screenA247400Boundary07104 screenA247400Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7072 screenA247400Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07104_07136 : List CellEndpoint := [
  ⟨3704213,3974297⟩,
  ⟨3704141,3974230⟩,
  ⟨3704069,3974163⟩,
  ⟨3703998,3974096⟩,
  ⟨3703926,3974029⟩,
  ⟨3703855,3973962⟩,
  ⟨3703783,3973895⟩,
  ⟨3703712,3973828⟩,
  ⟨3703640,3973761⟩,
  ⟨3703568,3973695⟩,
  ⟨3703497,3973628⟩,
  ⟨3703425,3973561⟩,
  ⟨3703354,3973494⟩,
  ⟨3703282,3973427⟩,
  ⟨3703211,3973360⟩,
  ⟨3703139,3973293⟩,
  ⟨3703068,3973226⟩,
  ⟨3702996,3973159⟩,
  ⟨3702925,3973092⟩,
  ⟨3702853,3973026⟩,
  ⟨3702782,3972959⟩,
  ⟨3702711,3972892⟩,
  ⟨3702639,3972825⟩,
  ⟨3702568,3972758⟩,
  ⟨3702496,3972691⟩,
  ⟨3702425,3972625⟩,
  ⟨3702353,3972558⟩,
  ⟨3702282,3972491⟩,
  ⟨3702211,3972424⟩,
  ⟨3702139,3972357⟩,
  ⟨3702068,3972291⟩,
  ⟨3701997,3972224⟩
]

theorem screenA247400Block07104_07136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07104 screenA247400Boundary07136 screenA247400Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7104 screenA247400Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows07136_07168 : List CellEndpoint := [
  ⟨3701925,3972157⟩,
  ⟨3701854,3972090⟩,
  ⟨3701783,3972024⟩,
  ⟨3701711,3971957⟩,
  ⟨3701640,3971890⟩,
  ⟨3701569,3971824⟩,
  ⟨3701497,3971757⟩,
  ⟨3701426,3971690⟩,
  ⟨3701355,3971623⟩,
  ⟨3701283,3971557⟩,
  ⟨3701212,3971490⟩,
  ⟨3701141,3971423⟩,
  ⟨3701070,3971357⟩,
  ⟨3700998,3971290⟩,
  ⟨3700927,3971224⟩,
  ⟨3700856,3971157⟩,
  ⟨3700785,3971090⟩,
  ⟨3700714,3971024⟩,
  ⟨3700642,3970957⟩,
  ⟨3700571,3970890⟩,
  ⟨3700500,3970824⟩,
  ⟨3700429,3970757⟩,
  ⟨3700358,3970691⟩,
  ⟨3700286,3970624⟩,
  ⟨3700215,3970558⟩,
  ⟨3700144,3970491⟩,
  ⟨3700073,3970425⟩,
  ⟨3700002,3970358⟩,
  ⟨3699931,3970292⟩,
  ⟨3699860,3970225⟩,
  ⟨3699789,3970159⟩,
  ⟨3699717,3970092⟩
]

theorem screenA247400Block07136_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07136 screenA247400Boundary07168 screenA247400Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 7136 screenA247400Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows06656_06720 : List CellEndpoint := screenA247400Rows06656_06688++screenA247400Rows06688_06720
theorem screenA247400Block06656_06720 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06656 screenA247400Boundary06720 screenA247400Rows06656_06720 :=
  screenA247400Block06656_06688.append screenA247400Block06688_06720

def screenA247400Rows06720_06784 : List CellEndpoint := screenA247400Rows06720_06752++screenA247400Rows06752_06784
theorem screenA247400Block06720_06784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06720 screenA247400Boundary06784 screenA247400Rows06720_06784 :=
  screenA247400Block06720_06752.append screenA247400Block06752_06784

def screenA247400Rows06656_06784 : List CellEndpoint := screenA247400Rows06656_06720++screenA247400Rows06720_06784
theorem screenA247400Block06656_06784 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06656 screenA247400Boundary06784 screenA247400Rows06656_06784 :=
  screenA247400Block06656_06720.append screenA247400Block06720_06784

def screenA247400Rows06784_06848 : List CellEndpoint := screenA247400Rows06784_06816++screenA247400Rows06816_06848
theorem screenA247400Block06784_06848 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06784 screenA247400Boundary06848 screenA247400Rows06784_06848 :=
  screenA247400Block06784_06816.append screenA247400Block06816_06848

def screenA247400Rows06848_06912 : List CellEndpoint := screenA247400Rows06848_06880++screenA247400Rows06880_06912
theorem screenA247400Block06848_06912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06848 screenA247400Boundary06912 screenA247400Rows06848_06912 :=
  screenA247400Block06848_06880.append screenA247400Block06880_06912

def screenA247400Rows06784_06912 : List CellEndpoint := screenA247400Rows06784_06848++screenA247400Rows06848_06912
theorem screenA247400Block06784_06912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06784 screenA247400Boundary06912 screenA247400Rows06784_06912 :=
  screenA247400Block06784_06848.append screenA247400Block06848_06912

def screenA247400Rows06656_06912 : List CellEndpoint := screenA247400Rows06656_06784++screenA247400Rows06784_06912
theorem screenA247400Block06656_06912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06656 screenA247400Boundary06912 screenA247400Rows06656_06912 :=
  screenA247400Block06656_06784.append screenA247400Block06784_06912

def screenA247400Rows06912_06976 : List CellEndpoint := screenA247400Rows06912_06944++screenA247400Rows06944_06976
theorem screenA247400Block06912_06976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06912 screenA247400Boundary06976 screenA247400Rows06912_06976 :=
  screenA247400Block06912_06944.append screenA247400Block06944_06976

def screenA247400Rows06976_07040 : List CellEndpoint := screenA247400Rows06976_07008++screenA247400Rows07008_07040
theorem screenA247400Block06976_07040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06976 screenA247400Boundary07040 screenA247400Rows06976_07040 :=
  screenA247400Block06976_07008.append screenA247400Block07008_07040

def screenA247400Rows06912_07040 : List CellEndpoint := screenA247400Rows06912_06976++screenA247400Rows06976_07040
theorem screenA247400Block06912_07040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06912 screenA247400Boundary07040 screenA247400Rows06912_07040 :=
  screenA247400Block06912_06976.append screenA247400Block06976_07040

def screenA247400Rows07040_07104 : List CellEndpoint := screenA247400Rows07040_07072++screenA247400Rows07072_07104
theorem screenA247400Block07040_07104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07040 screenA247400Boundary07104 screenA247400Rows07040_07104 :=
  screenA247400Block07040_07072.append screenA247400Block07072_07104

def screenA247400Rows07104_07168 : List CellEndpoint := screenA247400Rows07104_07136++screenA247400Rows07136_07168
theorem screenA247400Block07104_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07104 screenA247400Boundary07168 screenA247400Rows07104_07168 :=
  screenA247400Block07104_07136.append screenA247400Block07136_07168

def screenA247400Rows07040_07168 : List CellEndpoint := screenA247400Rows07040_07104++screenA247400Rows07104_07168
theorem screenA247400Block07040_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary07040 screenA247400Boundary07168 screenA247400Rows07040_07168 :=
  screenA247400Block07040_07104.append screenA247400Block07104_07168

def screenA247400Rows06912_07168 : List CellEndpoint := screenA247400Rows06912_07040++screenA247400Rows07040_07168
theorem screenA247400Block06912_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06912 screenA247400Boundary07168 screenA247400Rows06912_07168 :=
  screenA247400Block06912_07040.append screenA247400Block07040_07168

def screenA247400Rows06656_07168 : List CellEndpoint := screenA247400Rows06656_06912++screenA247400Rows06912_07168
theorem screenA247400Block06656_07168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary06656 screenA247400Boundary07168 screenA247400Rows06656_07168 :=
  screenA247400Block06656_06912.append screenA247400Block06912_07168

end V8.RealModel.ScreenGrid
