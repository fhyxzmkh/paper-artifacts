import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows10496_10528 : List CellEndpoint := [
  ⟨3232616,3538847⟩,
  ⟨3232560,3538797⟩,
  ⟨3232504,3538747⟩,
  ⟨3232447,3538696⟩,
  ⟨3232391,3538646⟩,
  ⟨3232335,3538596⟩,
  ⟨3232279,3538546⟩,
  ⟨3232223,3538495⟩,
  ⟨3232167,3538445⟩,
  ⟨3232111,3538395⟩,
  ⟨3232054,3538344⟩,
  ⟨3231998,3538294⟩,
  ⟨3231942,3538244⟩,
  ⟨3231886,3538194⟩,
  ⟨3231830,3538143⟩,
  ⟨3231774,3538093⟩,
  ⟨3231718,3538043⟩,
  ⟨3231662,3537993⟩,
  ⟨3231605,3537943⟩,
  ⟨3231549,3537892⟩,
  ⟨3231493,3537842⟩,
  ⟨3231437,3537792⟩,
  ⟨3231381,3537742⟩,
  ⟨3231325,3537691⟩,
  ⟨3231269,3537641⟩,
  ⟨3231213,3537591⟩,
  ⟨3231157,3537541⟩,
  ⟨3231101,3537491⟩,
  ⟨3231045,3537440⟩,
  ⟨3230988,3537390⟩,
  ⟨3230932,3537340⟩,
  ⟨3230876,3537290⟩
]

theorem screenExample100000Block10496_10528 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10496 screenExample100000Boundary10528 screenExample100000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10496 screenExample100000Rows10496_10528 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10528_10560 : List CellEndpoint := [
  ⟨3230820,3537240⟩,
  ⟨3230764,3537190⟩,
  ⟨3230708,3537139⟩,
  ⟨3230652,3537089⟩,
  ⟨3230596,3537039⟩,
  ⟨3230540,3536989⟩,
  ⟨3230484,3536939⟩,
  ⟨3230428,3536889⟩,
  ⟨3230372,3536839⟩,
  ⟨3230316,3536788⟩,
  ⟨3230260,3536738⟩,
  ⟨3230204,3536688⟩,
  ⟨3230148,3536638⟩,
  ⟨3230092,3536588⟩,
  ⟨3230036,3536538⟩,
  ⟨3229980,3536488⟩,
  ⟨3229924,3536438⟩,
  ⟨3229868,3536387⟩,
  ⟨3229812,3536337⟩,
  ⟨3229756,3536287⟩,
  ⟨3229700,3536237⟩,
  ⟨3229644,3536187⟩,
  ⟨3229588,3536137⟩,
  ⟨3229532,3536087⟩,
  ⟨3229476,3536037⟩,
  ⟨3229420,3535987⟩,
  ⟨3229364,3535937⟩,
  ⟨3229308,3535887⟩,
  ⟨3229252,3535837⟩,
  ⟨3229197,3535787⟩,
  ⟨3229141,3535737⟩,
  ⟨3229085,3535686⟩
]

theorem screenExample100000Block10528_10560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10528 screenExample100000Boundary10560 screenExample100000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10528 screenExample100000Rows10528_10560 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10560_10592 : List CellEndpoint := [
  ⟨3229029,3535636⟩,
  ⟨3228973,3535586⟩,
  ⟨3228917,3535536⟩,
  ⟨3228861,3535486⟩,
  ⟨3228805,3535436⟩,
  ⟨3228749,3535386⟩,
  ⟨3228693,3535336⟩,
  ⟨3228637,3535286⟩,
  ⟨3228582,3535236⟩,
  ⟨3228526,3535186⟩,
  ⟨3228470,3535136⟩,
  ⟨3228414,3535086⟩,
  ⟨3228358,3535036⟩,
  ⟨3228302,3534986⟩,
  ⟨3228246,3534936⟩,
  ⟨3228190,3534886⟩,
  ⟨3228135,3534836⟩,
  ⟨3228079,3534786⟩,
  ⟨3228023,3534736⟩,
  ⟨3227967,3534686⟩,
  ⟨3227911,3534636⟩,
  ⟨3227855,3534587⟩,
  ⟨3227799,3534537⟩,
  ⟨3227744,3534487⟩,
  ⟨3227688,3534437⟩,
  ⟨3227632,3534387⟩,
  ⟨3227576,3534337⟩,
  ⟨3227520,3534287⟩,
  ⟨3227465,3534237⟩,
  ⟨3227409,3534187⟩,
  ⟨3227353,3534137⟩,
  ⟨3227297,3534087⟩
]

theorem screenExample100000Block10560_10592 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10560 screenExample100000Boundary10592 screenExample100000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10560 screenExample100000Rows10560_10592 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10592_10624 : List CellEndpoint := [
  ⟨3227241,3534037⟩,
  ⟨3227186,3533987⟩,
  ⟨3227130,3533938⟩,
  ⟨3227074,3533888⟩,
  ⟨3227018,3533838⟩,
  ⟨3226962,3533788⟩,
  ⟨3226907,3533738⟩,
  ⟨3226851,3533688⟩,
  ⟨3226795,3533638⟩,
  ⟨3226739,3533588⟩,
  ⟨3226684,3533538⟩,
  ⟨3226628,3533489⟩,
  ⟨3226572,3533439⟩,
  ⟨3226516,3533389⟩,
  ⟨3226461,3533339⟩,
  ⟨3226405,3533289⟩,
  ⟨3226349,3533239⟩,
  ⟨3226294,3533189⟩,
  ⟨3226238,3533140⟩,
  ⟨3226182,3533090⟩,
  ⟨3226126,3533040⟩,
  ⟨3226071,3532990⟩,
  ⟨3226015,3532940⟩,
  ⟨3225959,3532891⟩,
  ⟨3225904,3532841⟩,
  ⟨3225848,3532791⟩,
  ⟨3225792,3532741⟩,
  ⟨3225736,3532691⟩,
  ⟨3225681,3532642⟩,
  ⟨3225625,3532592⟩,
  ⟨3225569,3532542⟩,
  ⟨3225514,3532492⟩
]

theorem screenExample100000Block10592_10624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10592 screenExample100000Boundary10624 screenExample100000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10592 screenExample100000Rows10592_10624 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10624_10656 : List CellEndpoint := [
  ⟨3225458,3532442⟩,
  ⟨3225402,3532393⟩,
  ⟨3225347,3532343⟩,
  ⟨3225291,3532293⟩,
  ⟨3225235,3532243⟩,
  ⟨3225180,3532194⟩,
  ⟨3225124,3532144⟩,
  ⟨3225069,3532094⟩,
  ⟨3225013,3532044⟩,
  ⟨3224957,3531995⟩,
  ⟨3224902,3531945⟩,
  ⟨3224846,3531895⟩,
  ⟨3224790,3531845⟩,
  ⟨3224735,3531796⟩,
  ⟨3224679,3531746⟩,
  ⟨3224624,3531696⟩,
  ⟨3224568,3531646⟩,
  ⟨3224512,3531597⟩,
  ⟨3224457,3531547⟩,
  ⟨3224401,3531497⟩,
  ⟨3224346,3531448⟩,
  ⟨3224290,3531398⟩,
  ⟨3224234,3531348⟩,
  ⟨3224179,3531299⟩,
  ⟨3224123,3531249⟩,
  ⟨3224068,3531199⟩,
  ⟨3224012,3531150⟩,
  ⟨3223957,3531100⟩,
  ⟨3223901,3531050⟩,
  ⟨3223845,3531001⟩,
  ⟨3223790,3530951⟩,
  ⟨3223734,3530901⟩
]

theorem screenExample100000Block10624_10656 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10624 screenExample100000Boundary10656 screenExample100000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10624 screenExample100000Rows10624_10656 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10656_10688 : List CellEndpoint := [
  ⟨3223679,3530852⟩,
  ⟨3223623,3530802⟩,
  ⟨3223568,3530752⟩,
  ⟨3223512,3530703⟩,
  ⟨3223457,3530653⟩,
  ⟨3223401,3530603⟩,
  ⟨3223346,3530554⟩,
  ⟨3223290,3530504⟩,
  ⟨3223235,3530455⟩,
  ⟨3223179,3530405⟩,
  ⟨3223124,3530355⟩,
  ⟨3223068,3530306⟩,
  ⟨3223013,3530256⟩,
  ⟨3222957,3530207⟩,
  ⟨3222902,3530157⟩,
  ⟨3222846,3530107⟩,
  ⟨3222791,3530058⟩,
  ⟨3222735,3530008⟩,
  ⟨3222680,3529959⟩,
  ⟨3222624,3529909⟩,
  ⟨3222569,3529860⟩,
  ⟨3222513,3529810⟩,
  ⟨3222458,3529760⟩,
  ⟨3222402,3529711⟩,
  ⟨3222347,3529661⟩,
  ⟨3222292,3529612⟩,
  ⟨3222236,3529562⟩,
  ⟨3222181,3529513⟩,
  ⟨3222125,3529463⟩,
  ⟨3222070,3529414⟩,
  ⟨3222014,3529364⟩,
  ⟨3221959,3529315⟩
]

theorem screenExample100000Block10656_10688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10656 screenExample100000Boundary10688 screenExample100000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10656 screenExample100000Rows10656_10688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10688_10720 : List CellEndpoint := [
  ⟨3221904,3529265⟩,
  ⟨3221848,3529216⟩,
  ⟨3221793,3529166⟩,
  ⟨3221737,3529116⟩,
  ⟨3221682,3529067⟩,
  ⟨3221627,3529017⟩,
  ⟨3221571,3528968⟩,
  ⟨3221516,3528919⟩,
  ⟨3221460,3528869⟩,
  ⟨3221405,3528820⟩,
  ⟨3221350,3528770⟩,
  ⟨3221294,3528721⟩,
  ⟨3221239,3528671⟩,
  ⟨3221184,3528622⟩,
  ⟨3221128,3528572⟩,
  ⟨3221073,3528523⟩,
  ⟨3221017,3528473⟩,
  ⟨3220962,3528424⟩,
  ⟨3220907,3528374⟩,
  ⟨3220851,3528325⟩,
  ⟨3220796,3528275⟩,
  ⟨3220741,3528226⟩,
  ⟨3220685,3528177⟩,
  ⟨3220630,3528127⟩,
  ⟨3220575,3528078⟩,
  ⟨3220519,3528028⟩,
  ⟨3220464,3527979⟩,
  ⟨3220409,3527930⟩,
  ⟨3220353,3527880⟩,
  ⟨3220298,3527831⟩,
  ⟨3220243,3527781⟩,
  ⟨3220188,3527732⟩
]

theorem screenExample100000Block10688_10720 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10688 screenExample100000Boundary10720 screenExample100000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10688 screenExample100000Rows10688_10720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10720_10752 : List CellEndpoint := [
  ⟨3220132,3527683⟩,
  ⟨3220077,3527633⟩,
  ⟨3220022,3527584⟩,
  ⟨3219966,3527534⟩,
  ⟨3219911,3527485⟩,
  ⟨3219856,3527436⟩,
  ⟨3219801,3527386⟩,
  ⟨3219745,3527337⟩,
  ⟨3219690,3527288⟩,
  ⟨3219635,3527238⟩,
  ⟨3219580,3527189⟩,
  ⟨3219524,3527139⟩,
  ⟨3219469,3527090⟩,
  ⟨3219414,3527041⟩,
  ⟨3219359,3526991⟩,
  ⟨3219303,3526942⟩,
  ⟨3219248,3526893⟩,
  ⟨3219193,3526843⟩,
  ⟨3219138,3526794⟩,
  ⟨3219083,3526745⟩,
  ⟨3219027,3526696⟩,
  ⟨3218972,3526646⟩,
  ⟨3218917,3526597⟩,
  ⟨3218862,3526548⟩,
  ⟨3218807,3526498⟩,
  ⟨3218751,3526449⟩,
  ⟨3218696,3526400⟩,
  ⟨3218641,3526350⟩,
  ⟨3218586,3526301⟩,
  ⟨3218531,3526252⟩,
  ⟨3218475,3526203⟩,
  ⟨3218420,3526153⟩
]

theorem screenExample100000Block10720_10752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10720 screenExample100000Boundary10752 screenExample100000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 10720 screenExample100000Rows10720_10752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows10496_10560 : List CellEndpoint := screenExample100000Rows10496_10528++screenExample100000Rows10528_10560
theorem screenExample100000Block10496_10560 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10496 screenExample100000Boundary10560 screenExample100000Rows10496_10560 :=
  screenExample100000Block10496_10528.append screenExample100000Block10528_10560

def screenExample100000Rows10560_10624 : List CellEndpoint := screenExample100000Rows10560_10592++screenExample100000Rows10592_10624
theorem screenExample100000Block10560_10624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10560 screenExample100000Boundary10624 screenExample100000Rows10560_10624 :=
  screenExample100000Block10560_10592.append screenExample100000Block10592_10624

def screenExample100000Rows10496_10624 : List CellEndpoint := screenExample100000Rows10496_10560++screenExample100000Rows10560_10624
theorem screenExample100000Block10496_10624 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10496 screenExample100000Boundary10624 screenExample100000Rows10496_10624 :=
  screenExample100000Block10496_10560.append screenExample100000Block10560_10624

def screenExample100000Rows10624_10688 : List CellEndpoint := screenExample100000Rows10624_10656++screenExample100000Rows10656_10688
theorem screenExample100000Block10624_10688 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10624 screenExample100000Boundary10688 screenExample100000Rows10624_10688 :=
  screenExample100000Block10624_10656.append screenExample100000Block10656_10688

def screenExample100000Rows10688_10752 : List CellEndpoint := screenExample100000Rows10688_10720++screenExample100000Rows10720_10752
theorem screenExample100000Block10688_10752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10688 screenExample100000Boundary10752 screenExample100000Rows10688_10752 :=
  screenExample100000Block10688_10720.append screenExample100000Block10720_10752

def screenExample100000Rows10624_10752 : List CellEndpoint := screenExample100000Rows10624_10688++screenExample100000Rows10688_10752
theorem screenExample100000Block10624_10752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10624 screenExample100000Boundary10752 screenExample100000Rows10624_10752 :=
  screenExample100000Block10624_10688.append screenExample100000Block10688_10752

def screenExample100000Rows10496_10752 : List CellEndpoint := screenExample100000Rows10496_10624++screenExample100000Rows10624_10752
theorem screenExample100000Block10496_10752 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary10496 screenExample100000Boundary10752 screenExample100000Rows10496_10752 :=
  screenExample100000Block10496_10624.append screenExample100000Block10624_10752

end V8.RealModel.ScreenGrid
