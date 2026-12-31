import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows02816_02848 : List CellEndpoint := [
  ⟨3924677,4181749⟩,
  ⟨3924506,4181587⟩,
  ⟨3924335,4181426⟩,
  ⟨3924165,4181265⟩,
  ⟨3923994,4181103⟩,
  ⟨3923823,4180942⟩,
  ⟨3923653,4180781⟩,
  ⟨3923482,4180620⟩,
  ⟨3923312,4180459⟩,
  ⟨3923141,4180298⟩,
  ⟨3922971,4180137⟩,
  ⟨3922800,4179976⟩,
  ⟨3922630,4179815⟩,
  ⟨3922460,4179654⟩,
  ⟨3922290,4179494⟩,
  ⟨3922119,4179333⟩,
  ⟨3921949,4179172⟩,
  ⟨3921779,4179012⟩,
  ⟨3921609,4178851⟩,
  ⟨3921439,4178691⟩,
  ⟨3921269,4178530⟩,
  ⟨3921100,4178370⟩,
  ⟨3920930,4178209⟩,
  ⟨3920760,4178049⟩,
  ⟨3920590,4177889⟩,
  ⟨3920421,4177729⟩,
  ⟨3920251,4177568⟩,
  ⟨3920082,4177408⟩,
  ⟨3919912,4177248⟩,
  ⟨3919743,4177088⟩,
  ⟨3919574,4176928⟩,
  ⟨3919404,4176769⟩
]

theorem screenExample100000Block02816_02848 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02816 screenExample100000Boundary02848 screenExample100000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2816 screenExample100000Rows02816_02848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02848_02880 : List CellEndpoint := [
  ⟨3919235,4176609⟩,
  ⟨3919066,4176449⟩,
  ⟨3918897,4176289⟩,
  ⟨3918728,4176130⟩,
  ⟨3918559,4175970⟩,
  ⟨3918390,4175810⟩,
  ⟨3918221,4175651⟩,
  ⟨3918052,4175491⟩,
  ⟨3917883,4175332⟩,
  ⟨3917714,4175172⟩,
  ⟨3917546,4175013⟩,
  ⟨3917377,4174854⟩,
  ⟨3917208,4174695⟩,
  ⟨3917040,4174535⟩,
  ⟨3916871,4174376⟩,
  ⟨3916703,4174217⟩,
  ⟨3916534,4174058⟩,
  ⟨3916366,4173899⟩,
  ⟨3916198,4173740⟩,
  ⟨3916030,4173581⟩,
  ⟨3915861,4173423⟩,
  ⟨3915693,4173264⟩,
  ⟨3915525,4173105⟩,
  ⟨3915357,4172946⟩,
  ⟨3915189,4172788⟩,
  ⟨3915021,4172629⟩,
  ⟨3914853,4172471⟩,
  ⟨3914685,4172312⟩,
  ⟨3914518,4172154⟩,
  ⟨3914350,4171995⟩,
  ⟨3914182,4171837⟩,
  ⟨3914015,4171679⟩
]

theorem screenExample100000Block02848_02880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02848 screenExample100000Boundary02880 screenExample100000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2848 screenExample100000Rows02848_02880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02880_02912 : List CellEndpoint := [
  ⟨3913847,4171520⟩,
  ⟨3913680,4171362⟩,
  ⟨3913512,4171204⟩,
  ⟨3913345,4171046⟩,
  ⟨3913177,4170888⟩,
  ⟨3913010,4170730⟩,
  ⟨3912843,4170572⟩,
  ⟨3912676,4170414⟩,
  ⟨3912508,4170256⟩,
  ⟨3912341,4170099⟩,
  ⟨3912174,4169941⟩,
  ⟨3912007,4169783⟩,
  ⟨3911840,4169625⟩,
  ⟨3911673,4169468⟩,
  ⟨3911507,4169310⟩,
  ⟨3911340,4169153⟩,
  ⟨3911173,4168995⟩,
  ⟨3911006,4168838⟩,
  ⟨3910840,4168681⟩,
  ⟨3910673,4168523⟩,
  ⟨3910507,4168366⟩,
  ⟨3910340,4168209⟩,
  ⟨3910174,4168052⟩,
  ⟨3910007,4167895⟩,
  ⟨3909841,4167738⟩,
  ⟨3909675,4167581⟩,
  ⟨3909508,4167424⟩,
  ⟨3909342,4167267⟩,
  ⟨3909176,4167110⟩,
  ⟨3909010,4166953⟩,
  ⟨3908844,4166796⟩,
  ⟨3908678,4166640⟩
]

theorem screenExample100000Block02880_02912 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02880 screenExample100000Boundary02912 screenExample100000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2880 screenExample100000Rows02880_02912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02912_02944 : List CellEndpoint := [
  ⟨3908512,4166483⟩,
  ⟨3908346,4166326⟩,
  ⟨3908180,4166170⟩,
  ⟨3908015,4166013⟩,
  ⟨3907849,4165857⟩,
  ⟨3907683,4165700⟩,
  ⟨3907518,4165544⟩,
  ⟨3907352,4165388⟩,
  ⟨3907186,4165231⟩,
  ⟨3907021,4165075⟩,
  ⟨3906856,4164919⟩,
  ⟨3906690,4164763⟩,
  ⟨3906525,4164607⟩,
  ⟨3906360,4164451⟩,
  ⟨3906194,4164295⟩,
  ⟨3906029,4164139⟩,
  ⟨3905864,4163983⟩,
  ⟨3905699,4163827⟩,
  ⟨3905534,4163671⟩,
  ⟨3905369,4163515⟩,
  ⟨3905204,4163360⟩,
  ⟨3905039,4163204⟩,
  ⟨3904874,4163048⟩,
  ⟨3904710,4162893⟩,
  ⟨3904545,4162737⟩,
  ⟨3904380,4162582⟩,
  ⟨3904216,4162426⟩,
  ⟨3904051,4162271⟩,
  ⟨3903886,4162116⟩,
  ⟨3903722,4161960⟩,
  ⟨3903558,4161805⟩,
  ⟨3903393,4161650⟩
]

theorem screenExample100000Block02912_02944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02912 screenExample100000Boundary02944 screenExample100000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2912 screenExample100000Rows02912_02944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02944_02976 : List CellEndpoint := [
  ⟨3903229,4161495⟩,
  ⟨3903065,4161340⟩,
  ⟨3902900,4161185⟩,
  ⟨3902736,4161030⟩,
  ⟨3902572,4160875⟩,
  ⟨3902408,4160720⟩,
  ⟨3902244,4160565⟩,
  ⟨3902080,4160410⟩,
  ⟨3901916,4160256⟩,
  ⟨3901752,4160101⟩,
  ⟨3901588,4159946⟩,
  ⟨3901424,4159792⟩,
  ⟨3901261,4159637⟩,
  ⟨3901097,4159482⟩,
  ⟨3900933,4159328⟩,
  ⟨3900770,4159174⟩,
  ⟨3900606,4159019⟩,
  ⟨3900443,4158865⟩,
  ⟨3900279,4158711⟩,
  ⟨3900116,4158556⟩,
  ⟨3899953,4158402⟩,
  ⟨3899789,4158248⟩,
  ⟨3899626,4158094⟩,
  ⟨3899463,4157940⟩,
  ⟨3899300,4157786⟩,
  ⟨3899137,4157632⟩,
  ⟨3898974,4157478⟩,
  ⟨3898811,4157324⟩,
  ⟨3898648,4157170⟩,
  ⟨3898485,4157017⟩,
  ⟨3898322,4156863⟩,
  ⟨3898159,4156709⟩
]

theorem screenExample100000Block02944_02976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02944 screenExample100000Boundary02976 screenExample100000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2944 screenExample100000Rows02944_02976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02976_03008 : List CellEndpoint := [
  ⟨3897996,4156556⟩,
  ⟨3897834,4156402⟩,
  ⟨3897671,4156248⟩,
  ⟨3897508,4156095⟩,
  ⟨3897346,4155941⟩,
  ⟨3897183,4155788⟩,
  ⟨3897021,4155635⟩,
  ⟨3896858,4155481⟩,
  ⟨3896696,4155328⟩,
  ⟨3896534,4155175⟩,
  ⟨3896371,4155022⟩,
  ⟨3896209,4154869⟩,
  ⟨3896047,4154716⟩,
  ⟨3895885,4154563⟩,
  ⟨3895723,4154410⟩,
  ⟨3895561,4154257⟩,
  ⟨3895399,4154104⟩,
  ⟨3895237,4153951⟩,
  ⟨3895075,4153798⟩,
  ⟨3894913,4153645⟩,
  ⟨3894751,4153493⟩,
  ⟨3894590,4153340⟩,
  ⟨3894428,4153187⟩,
  ⟨3894266,4153035⟩,
  ⟨3894105,4152882⟩,
  ⟨3893943,4152730⟩,
  ⟨3893782,4152577⟩,
  ⟨3893620,4152425⟩,
  ⟨3893459,4152273⟩,
  ⟨3893297,4152120⟩,
  ⟨3893136,4151968⟩,
  ⟨3892975,4151816⟩
]

theorem screenExample100000Block02976_03008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02976 screenExample100000Boundary03008 screenExample100000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 2976 screenExample100000Rows02976_03008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03008_03040 : List CellEndpoint := [
  ⟨3892814,4151664⟩,
  ⟨3892652,4151512⟩,
  ⟨3892491,4151360⟩,
  ⟨3892330,4151208⟩,
  ⟨3892169,4151056⟩,
  ⟨3892008,4150904⟩,
  ⟨3891847,4150752⟩,
  ⟨3891686,4150600⟩,
  ⟨3891526,4150448⟩,
  ⟨3891365,4150296⟩,
  ⟨3891204,4150145⟩,
  ⟨3891043,4149993⟩,
  ⟨3890883,4149841⟩,
  ⟨3890722,4149690⟩,
  ⟨3890561,4149538⟩,
  ⟨3890401,4149387⟩,
  ⟨3890241,4149235⟩,
  ⟨3890080,4149084⟩,
  ⟨3889920,4148933⟩,
  ⟨3889759,4148781⟩,
  ⟨3889599,4148630⟩,
  ⟨3889439,4148479⟩,
  ⟨3889279,4148328⟩,
  ⟨3889119,4148177⟩,
  ⟨3888959,4148025⟩,
  ⟨3888798,4147874⟩,
  ⟨3888638,4147723⟩,
  ⟨3888479,4147573⟩,
  ⟨3888319,4147422⟩,
  ⟨3888159,4147271⟩,
  ⟨3887999,4147120⟩,
  ⟨3887839,4146969⟩
]

theorem screenExample100000Block03008_03040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03008 screenExample100000Boundary03040 screenExample100000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3008 screenExample100000Rows03008_03040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03040_03072 : List CellEndpoint := [
  ⟨3887680,4146819⟩,
  ⟨3887520,4146668⟩,
  ⟨3887360,4146517⟩,
  ⟨3887201,4146367⟩,
  ⟨3887041,4146216⟩,
  ⟨3886882,4146066⟩,
  ⟨3886722,4145915⟩,
  ⟨3886563,4145765⟩,
  ⟨3886404,4145614⟩,
  ⟨3886244,4145464⟩,
  ⟨3886085,4145314⟩,
  ⟨3885926,4145164⟩,
  ⟨3885767,4145013⟩,
  ⟨3885608,4144863⟩,
  ⟨3885448,4144713⟩,
  ⟨3885289,4144563⟩,
  ⟨3885130,4144413⟩,
  ⟨3884972,4144263⟩,
  ⟨3884813,4144113⟩,
  ⟨3884654,4143963⟩,
  ⟨3884495,4143814⟩,
  ⟨3884336,4143664⟩,
  ⟨3884178,4143514⟩,
  ⟨3884019,4143364⟩,
  ⟨3883860,4143215⟩,
  ⟨3883702,4143065⟩,
  ⟨3883543,4142915⟩,
  ⟨3883385,4142766⟩,
  ⟨3883226,4142616⟩,
  ⟨3883068,4142467⟩,
  ⟨3882910,4142318⟩,
  ⟨3882751,4142168⟩
]

theorem screenExample100000Block03040_03072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03040 screenExample100000Boundary03072 screenExample100000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3040 screenExample100000Rows03040_03072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows02816_02880 : List CellEndpoint := screenExample100000Rows02816_02848++screenExample100000Rows02848_02880
theorem screenExample100000Block02816_02880 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02816 screenExample100000Boundary02880 screenExample100000Rows02816_02880 :=
  screenExample100000Block02816_02848.append screenExample100000Block02848_02880

def screenExample100000Rows02880_02944 : List CellEndpoint := screenExample100000Rows02880_02912++screenExample100000Rows02912_02944
theorem screenExample100000Block02880_02944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02880 screenExample100000Boundary02944 screenExample100000Rows02880_02944 :=
  screenExample100000Block02880_02912.append screenExample100000Block02912_02944

def screenExample100000Rows02816_02944 : List CellEndpoint := screenExample100000Rows02816_02880++screenExample100000Rows02880_02944
theorem screenExample100000Block02816_02944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02816 screenExample100000Boundary02944 screenExample100000Rows02816_02944 :=
  screenExample100000Block02816_02880.append screenExample100000Block02880_02944

def screenExample100000Rows02944_03008 : List CellEndpoint := screenExample100000Rows02944_02976++screenExample100000Rows02976_03008
theorem screenExample100000Block02944_03008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02944 screenExample100000Boundary03008 screenExample100000Rows02944_03008 :=
  screenExample100000Block02944_02976.append screenExample100000Block02976_03008

def screenExample100000Rows03008_03072 : List CellEndpoint := screenExample100000Rows03008_03040++screenExample100000Rows03040_03072
theorem screenExample100000Block03008_03072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03008 screenExample100000Boundary03072 screenExample100000Rows03008_03072 :=
  screenExample100000Block03008_03040.append screenExample100000Block03040_03072

def screenExample100000Rows02944_03072 : List CellEndpoint := screenExample100000Rows02944_03008++screenExample100000Rows03008_03072
theorem screenExample100000Block02944_03072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02944 screenExample100000Boundary03072 screenExample100000Rows02944_03072 :=
  screenExample100000Block02944_03008.append screenExample100000Block03008_03072

def screenExample100000Rows02816_03072 : List CellEndpoint := screenExample100000Rows02816_02944++screenExample100000Rows02944_03072
theorem screenExample100000Block02816_03072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary02816 screenExample100000Boundary03072 screenExample100000Rows02816_03072 :=
  screenExample100000Block02816_02944.append screenExample100000Block02944_03072

end V8.RealModel.ScreenGrid
