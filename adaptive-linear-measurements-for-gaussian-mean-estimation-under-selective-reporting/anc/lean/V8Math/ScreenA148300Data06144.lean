import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows06144_06176 : List CellEndpoint := [
  ⟨3641607,3915603⟩,
  ⟨3641523,3915525⟩,
  ⟨3641439,3915446⟩,
  ⟨3641355,3915368⟩,
  ⟨3641271,3915289⟩,
  ⟨3641187,3915211⟩,
  ⟨3641103,3915133⟩,
  ⟨3641019,3915054⟩,
  ⟨3640935,3914976⟩,
  ⟨3640851,3914897⟩,
  ⟨3640767,3914819⟩,
  ⟨3640683,3914740⟩,
  ⟨3640599,3914662⟩,
  ⟨3640515,3914584⟩,
  ⟨3640431,3914505⟩,
  ⟨3640347,3914427⟩,
  ⟨3640263,3914348⟩,
  ⟨3640179,3914270⟩,
  ⟨3640096,3914192⟩,
  ⟨3640012,3914113⟩,
  ⟨3639928,3914035⟩,
  ⟨3639844,3913957⟩,
  ⟨3639760,3913879⟩,
  ⟨3639677,3913800⟩,
  ⟨3639593,3913722⟩,
  ⟨3639509,3913644⟩,
  ⟨3639425,3913566⟩,
  ⟨3639341,3913487⟩,
  ⟨3639258,3913409⟩,
  ⟨3639174,3913331⟩,
  ⟨3639090,3913253⟩,
  ⟨3639007,3913175⟩
]

theorem screenA148300Block06144_06176 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary06176 screenA148300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6144 screenA148300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06176_06208 : List CellEndpoint := [
  ⟨3638923,3913096⟩,
  ⟨3638839,3913018⟩,
  ⟨3638756,3912940⟩,
  ⟨3638672,3912862⟩,
  ⟨3638588,3912784⟩,
  ⟨3638505,3912706⟩,
  ⟨3638421,3912628⟩,
  ⟨3638337,3912549⟩,
  ⟨3638254,3912471⟩,
  ⟨3638170,3912393⟩,
  ⟨3638087,3912315⟩,
  ⟨3638003,3912237⟩,
  ⟨3637919,3912159⟩,
  ⟨3637836,3912081⟩,
  ⟨3637752,3912003⟩,
  ⟨3637669,3911925⟩,
  ⟨3637585,3911847⟩,
  ⟨3637502,3911769⟩,
  ⟨3637418,3911691⟩,
  ⟨3637335,3911613⟩,
  ⟨3637251,3911535⟩,
  ⟨3637168,3911457⟩,
  ⟨3637085,3911379⟩,
  ⟨3637001,3911301⟩,
  ⟨3636918,3911224⟩,
  ⟨3636834,3911146⟩,
  ⟨3636751,3911068⟩,
  ⟨3636668,3910990⟩,
  ⟨3636584,3910912⟩,
  ⟨3636501,3910834⟩,
  ⟨3636418,3910756⟩,
  ⟨3636334,3910679⟩
]

theorem screenA148300Block06176_06208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06176 screenA148300Boundary06208 screenA148300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6176 screenA148300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06208_06240 : List CellEndpoint := [
  ⟨3636251,3910601⟩,
  ⟨3636168,3910523⟩,
  ⟨3636084,3910445⟩,
  ⟨3636001,3910367⟩,
  ⟨3635918,3910290⟩,
  ⟨3635835,3910212⟩,
  ⟨3635751,3910134⟩,
  ⟨3635668,3910056⟩,
  ⟨3635585,3909979⟩,
  ⟨3635502,3909901⟩,
  ⟨3635418,3909823⟩,
  ⟨3635335,3909746⟩,
  ⟨3635252,3909668⟩,
  ⟨3635169,3909590⟩,
  ⟨3635086,3909512⟩,
  ⟨3635003,3909435⟩,
  ⟨3634919,3909357⟩,
  ⟨3634836,3909280⟩,
  ⟨3634753,3909202⟩,
  ⟨3634670,3909124⟩,
  ⟨3634587,3909047⟩,
  ⟨3634504,3908969⟩,
  ⟨3634421,3908892⟩,
  ⟨3634338,3908814⟩,
  ⟨3634255,3908737⟩,
  ⟨3634172,3908659⟩,
  ⟨3634089,3908581⟩,
  ⟨3634006,3908504⟩,
  ⟨3633923,3908426⟩,
  ⟨3633840,3908349⟩,
  ⟨3633757,3908271⟩,
  ⟨3633674,3908194⟩
]

theorem screenA148300Block06208_06240 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06208 screenA148300Boundary06240 screenA148300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6208 screenA148300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06240_06272 : List CellEndpoint := [
  ⟨3633591,3908117⟩,
  ⟨3633508,3908039⟩,
  ⟨3633425,3907962⟩,
  ⟨3633342,3907884⟩,
  ⟨3633259,3907807⟩,
  ⟨3633176,3907729⟩,
  ⟨3633093,3907652⟩,
  ⟨3633010,3907575⟩,
  ⟨3632927,3907497⟩,
  ⟨3632845,3907420⟩,
  ⟨3632762,3907343⟩,
  ⟨3632679,3907265⟩,
  ⟨3632596,3907188⟩,
  ⟨3632513,3907111⟩,
  ⟨3632430,3907033⟩,
  ⟨3632348,3906956⟩,
  ⟨3632265,3906879⟩,
  ⟨3632182,3906801⟩,
  ⟨3632099,3906724⟩,
  ⟨3632017,3906647⟩,
  ⟨3631934,3906570⟩,
  ⟨3631851,3906492⟩,
  ⟨3631768,3906415⟩,
  ⟨3631686,3906338⟩,
  ⟨3631603,3906261⟩,
  ⟨3631520,3906184⟩,
  ⟨3631438,3906106⟩,
  ⟨3631355,3906029⟩,
  ⟨3631272,3905952⟩,
  ⟨3631190,3905875⟩,
  ⟨3631107,3905798⟩,
  ⟨3631025,3905721⟩
]

theorem screenA148300Block06240_06272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06240 screenA148300Boundary06272 screenA148300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6240 screenA148300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06272_06304 : List CellEndpoint := [
  ⟨3630942,3905644⟩,
  ⟨3630859,3905567⟩,
  ⟨3630777,3905489⟩,
  ⟨3630694,3905412⟩,
  ⟨3630612,3905335⟩,
  ⟨3630529,3905258⟩,
  ⟨3630447,3905181⟩,
  ⟨3630364,3905104⟩,
  ⟨3630282,3905027⟩,
  ⟨3630199,3904950⟩,
  ⟨3630117,3904873⟩,
  ⟨3630034,3904796⟩,
  ⟨3629952,3904719⟩,
  ⟨3629869,3904642⟩,
  ⟨3629787,3904565⟩,
  ⟨3629704,3904488⟩,
  ⟨3629622,3904411⟩,
  ⟨3629540,3904334⟩,
  ⟨3629457,3904258⟩,
  ⟨3629375,3904181⟩,
  ⟨3629292,3904104⟩,
  ⟨3629210,3904027⟩,
  ⟨3629128,3903950⟩,
  ⟨3629045,3903873⟩,
  ⟨3628963,3903796⟩,
  ⟨3628881,3903719⟩,
  ⟨3628798,3903643⟩,
  ⟨3628716,3903566⟩,
  ⟨3628634,3903489⟩,
  ⟨3628552,3903412⟩,
  ⟨3628469,3903335⟩,
  ⟨3628387,3903259⟩
]

theorem screenA148300Block06272_06304 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06272 screenA148300Boundary06304 screenA148300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6272 screenA148300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06304_06336 : List CellEndpoint := [
  ⟨3628305,3903182⟩,
  ⟨3628223,3903105⟩,
  ⟨3628140,3903028⟩,
  ⟨3628058,3902952⟩,
  ⟨3627976,3902875⟩,
  ⟨3627894,3902798⟩,
  ⟨3627812,3902722⟩,
  ⟨3627730,3902645⟩,
  ⟨3627647,3902568⟩,
  ⟨3627565,3902492⟩,
  ⟨3627483,3902415⟩,
  ⟨3627401,3902338⟩,
  ⟨3627319,3902262⟩,
  ⟨3627237,3902185⟩,
  ⟨3627155,3902108⟩,
  ⟨3627073,3902032⟩,
  ⟨3626991,3901955⟩,
  ⟨3626909,3901879⟩,
  ⟨3626827,3901802⟩,
  ⟨3626745,3901725⟩,
  ⟨3626663,3901649⟩,
  ⟨3626581,3901572⟩,
  ⟨3626499,3901496⟩,
  ⟨3626417,3901419⟩,
  ⟨3626335,3901343⟩,
  ⟨3626253,3901266⟩,
  ⟨3626171,3901190⟩,
  ⟨3626089,3901113⟩,
  ⟨3626007,3901037⟩,
  ⟨3625925,3900961⟩,
  ⟨3625843,3900884⟩,
  ⟨3625761,3900808⟩
]

theorem screenA148300Block06304_06336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06304 screenA148300Boundary06336 screenA148300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6304 screenA148300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06336_06368 : List CellEndpoint := [
  ⟨3625679,3900731⟩,
  ⟨3625597,3900655⟩,
  ⟨3625515,3900578⟩,
  ⟨3625434,3900502⟩,
  ⟨3625352,3900426⟩,
  ⟨3625270,3900349⟩,
  ⟨3625188,3900273⟩,
  ⟨3625106,3900197⟩,
  ⟨3625024,3900120⟩,
  ⟨3624943,3900044⟩,
  ⟨3624861,3899968⟩,
  ⟨3624779,3899891⟩,
  ⟨3624697,3899815⟩,
  ⟨3624616,3899739⟩,
  ⟨3624534,3899663⟩,
  ⟨3624452,3899586⟩,
  ⟨3624370,3899510⟩,
  ⟨3624289,3899434⟩,
  ⟨3624207,3899358⟩,
  ⟨3624125,3899281⟩,
  ⟨3624044,3899205⟩,
  ⟨3623962,3899129⟩,
  ⟨3623880,3899053⟩,
  ⟨3623799,3898977⟩,
  ⟨3623717,3898900⟩,
  ⟨3623636,3898824⟩,
  ⟨3623554,3898748⟩,
  ⟨3623472,3898672⟩,
  ⟨3623391,3898596⟩,
  ⟨3623309,3898520⟩,
  ⟨3623228,3898444⟩,
  ⟨3623146,3898368⟩
]

theorem screenA148300Block06336_06368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06336 screenA148300Boundary06368 screenA148300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6336 screenA148300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06368_06400 : List CellEndpoint := [
  ⟨3623065,3898292⟩,
  ⟨3622983,3898216⟩,
  ⟨3622902,3898139⟩,
  ⟨3622820,3898063⟩,
  ⟨3622739,3897987⟩,
  ⟨3622657,3897911⟩,
  ⟨3622576,3897835⟩,
  ⟨3622494,3897759⟩,
  ⟨3622413,3897683⟩,
  ⟨3622331,3897607⟩,
  ⟨3622250,3897531⟩,
  ⟨3622169,3897455⟩,
  ⟨3622087,3897380⟩,
  ⟨3622006,3897304⟩,
  ⟨3621924,3897228⟩,
  ⟨3621843,3897152⟩,
  ⟨3621762,3897076⟩,
  ⟨3621680,3897000⟩,
  ⟨3621599,3896924⟩,
  ⟨3621518,3896848⟩,
  ⟨3621436,3896772⟩,
  ⟨3621355,3896696⟩,
  ⟨3621274,3896621⟩,
  ⟨3621193,3896545⟩,
  ⟨3621111,3896469⟩,
  ⟨3621030,3896393⟩,
  ⟨3620949,3896317⟩,
  ⟨3620868,3896242⟩,
  ⟨3620786,3896166⟩,
  ⟨3620705,3896090⟩,
  ⟨3620624,3896014⟩,
  ⟨3620543,3895939⟩
]

theorem screenA148300Block06368_06400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06368 screenA148300Boundary06400 screenA148300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6368 screenA148300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06400_06432 : List CellEndpoint := [
  ⟨3620462,3895863⟩,
  ⟨3620380,3895787⟩,
  ⟨3620299,3895711⟩,
  ⟨3620218,3895636⟩,
  ⟨3620137,3895560⟩,
  ⟨3620056,3895484⟩,
  ⟨3619975,3895409⟩,
  ⟨3619894,3895333⟩,
  ⟨3619812,3895257⟩,
  ⟨3619731,3895182⟩,
  ⟨3619650,3895106⟩,
  ⟨3619569,3895030⟩,
  ⟨3619488,3894955⟩,
  ⟨3619407,3894879⟩,
  ⟨3619326,3894804⟩,
  ⟨3619245,3894728⟩,
  ⟨3619164,3894652⟩,
  ⟨3619083,3894577⟩,
  ⟨3619002,3894501⟩,
  ⟨3618921,3894426⟩,
  ⟨3618840,3894350⟩,
  ⟨3618759,3894275⟩,
  ⟨3618678,3894199⟩,
  ⟨3618597,3894124⟩,
  ⟨3618516,3894048⟩,
  ⟨3618435,3893973⟩,
  ⟨3618355,3893897⟩,
  ⟨3618274,3893822⟩,
  ⟨3618193,3893746⟩,
  ⟨3618112,3893671⟩,
  ⟨3618031,3893596⟩,
  ⟨3617950,3893520⟩
]

theorem screenA148300Block06400_06432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06400 screenA148300Boundary06432 screenA148300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6400 screenA148300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06432_06464 : List CellEndpoint := [
  ⟨3617869,3893445⟩,
  ⟨3617788,3893369⟩,
  ⟨3617708,3893294⟩,
  ⟨3617627,3893219⟩,
  ⟨3617546,3893143⟩,
  ⟨3617465,3893068⟩,
  ⟨3617384,3892993⟩,
  ⟨3617304,3892917⟩,
  ⟨3617223,3892842⟩,
  ⟨3617142,3892767⟩,
  ⟨3617061,3892691⟩,
  ⟨3616981,3892616⟩,
  ⟨3616900,3892541⟩,
  ⟨3616819,3892465⟩,
  ⟨3616739,3892390⟩,
  ⟨3616658,3892315⟩,
  ⟨3616577,3892240⟩,
  ⟨3616497,3892164⟩,
  ⟨3616416,3892089⟩,
  ⟨3616335,3892014⟩,
  ⟨3616255,3891939⟩,
  ⟨3616174,3891864⟩,
  ⟨3616093,3891789⟩,
  ⟨3616013,3891713⟩,
  ⟨3615932,3891638⟩,
  ⟨3615852,3891563⟩,
  ⟨3615771,3891488⟩,
  ⟨3615691,3891413⟩,
  ⟨3615610,3891338⟩,
  ⟨3615529,3891263⟩,
  ⟨3615449,3891188⟩,
  ⟨3615368,3891112⟩
]

theorem screenA148300Block06432_06464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06432 screenA148300Boundary06464 screenA148300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6432 screenA148300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06464_06496 : List CellEndpoint := [
  ⟨3615288,3891037⟩,
  ⟨3615207,3890962⟩,
  ⟨3615127,3890887⟩,
  ⟨3615047,3890812⟩,
  ⟨3614966,3890737⟩,
  ⟨3614886,3890662⟩,
  ⟨3614805,3890587⟩,
  ⟨3614725,3890512⟩,
  ⟨3614644,3890437⟩,
  ⟨3614564,3890362⟩,
  ⟨3614484,3890287⟩,
  ⟨3614403,3890212⟩,
  ⟨3614323,3890137⟩,
  ⟨3614242,3890062⟩,
  ⟨3614162,3889987⟩,
  ⟨3614082,3889913⟩,
  ⟨3614001,3889838⟩,
  ⟨3613921,3889763⟩,
  ⟨3613841,3889688⟩,
  ⟨3613761,3889613⟩,
  ⟨3613680,3889538⟩,
  ⟨3613600,3889463⟩,
  ⟨3613520,3889388⟩,
  ⟨3613439,3889314⟩,
  ⟨3613359,3889239⟩,
  ⟨3613279,3889164⟩,
  ⟨3613199,3889089⟩,
  ⟨3613119,3889014⟩,
  ⟨3613038,3888940⟩,
  ⟨3612958,3888865⟩,
  ⟨3612878,3888790⟩,
  ⟨3612798,3888715⟩
]

theorem screenA148300Block06464_06496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06464 screenA148300Boundary06496 screenA148300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6464 screenA148300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06496_06528 : List CellEndpoint := [
  ⟨3612718,3888641⟩,
  ⟨3612637,3888566⟩,
  ⟨3612557,3888491⟩,
  ⟨3612477,3888416⟩,
  ⟨3612397,3888342⟩,
  ⟨3612317,3888267⟩,
  ⟨3612237,3888192⟩,
  ⟨3612157,3888118⟩,
  ⟨3612077,3888043⟩,
  ⟨3611997,3887968⟩,
  ⟨3611917,3887894⟩,
  ⟨3611837,3887819⟩,
  ⟨3611757,3887744⟩,
  ⟨3611676,3887670⟩,
  ⟨3611596,3887595⟩,
  ⟨3611516,3887521⟩,
  ⟨3611436,3887446⟩,
  ⟨3611356,3887371⟩,
  ⟨3611277,3887297⟩,
  ⟨3611197,3887222⟩,
  ⟨3611117,3887148⟩,
  ⟨3611037,3887073⟩,
  ⟨3610957,3886999⟩,
  ⟨3610877,3886924⟩,
  ⟨3610797,3886850⟩,
  ⟨3610717,3886775⟩,
  ⟨3610637,3886701⟩,
  ⟨3610557,3886626⟩,
  ⟨3610477,3886552⟩,
  ⟨3610398,3886477⟩,
  ⟨3610318,3886403⟩,
  ⟨3610238,3886329⟩
]

theorem screenA148300Block06496_06528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06496 screenA148300Boundary06528 screenA148300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6496 screenA148300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06528_06560 : List CellEndpoint := [
  ⟨3610158,3886254⟩,
  ⟨3610078,3886180⟩,
  ⟨3609998,3886105⟩,
  ⟨3609919,3886031⟩,
  ⟨3609839,3885957⟩,
  ⟨3609759,3885882⟩,
  ⟨3609679,3885808⟩,
  ⟨3609599,3885734⟩,
  ⟨3609520,3885659⟩,
  ⟨3609440,3885585⟩,
  ⟨3609360,3885511⟩,
  ⟨3609281,3885436⟩,
  ⟨3609201,3885362⟩,
  ⟨3609121,3885288⟩,
  ⟨3609041,3885213⟩,
  ⟨3608962,3885139⟩,
  ⟨3608882,3885065⟩,
  ⟨3608802,3884991⟩,
  ⟨3608723,3884916⟩,
  ⟨3608643,3884842⟩,
  ⟨3608564,3884768⟩,
  ⟨3608484,3884694⟩,
  ⟨3608404,3884620⟩,
  ⟨3608325,3884545⟩,
  ⟨3608245,3884471⟩,
  ⟨3608166,3884397⟩,
  ⟨3608086,3884323⟩,
  ⟨3608006,3884249⟩,
  ⟨3607927,3884175⟩,
  ⟨3607847,3884100⟩,
  ⟨3607768,3884026⟩,
  ⟨3607688,3883952⟩
]

theorem screenA148300Block06528_06560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06528 screenA148300Boundary06560 screenA148300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6528 screenA148300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06560_06592 : List CellEndpoint := [
  ⟨3607609,3883878⟩,
  ⟨3607529,3883804⟩,
  ⟨3607450,3883730⟩,
  ⟨3607370,3883656⟩,
  ⟨3607291,3883582⟩,
  ⟨3607212,3883508⟩,
  ⟨3607132,3883434⟩,
  ⟨3607053,3883360⟩,
  ⟨3606973,3883286⟩,
  ⟨3606894,3883212⟩,
  ⟨3606814,3883138⟩,
  ⟨3606735,3883064⟩,
  ⟨3606656,3882990⟩,
  ⟨3606576,3882916⟩,
  ⟨3606497,3882842⟩,
  ⟨3606418,3882768⟩,
  ⟨3606338,3882694⟩,
  ⟨3606259,3882620⟩,
  ⟨3606180,3882546⟩,
  ⟨3606100,3882472⟩,
  ⟨3606021,3882398⟩,
  ⟨3605942,3882325⟩,
  ⟨3605863,3882251⟩,
  ⟨3605783,3882177⟩,
  ⟨3605704,3882103⟩,
  ⟨3605625,3882029⟩,
  ⟨3605546,3881955⟩,
  ⟨3605466,3881881⟩,
  ⟨3605387,3881808⟩,
  ⟨3605308,3881734⟩,
  ⟨3605229,3881660⟩,
  ⟨3605150,3881586⟩
]

theorem screenA148300Block06560_06592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06560 screenA148300Boundary06592 screenA148300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6560 screenA148300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06592_06624 : List CellEndpoint := [
  ⟨3605070,3881512⟩,
  ⟨3604991,3881439⟩,
  ⟨3604912,3881365⟩,
  ⟨3604833,3881291⟩,
  ⟨3604754,3881217⟩,
  ⟨3604675,3881144⟩,
  ⟨3604596,3881070⟩,
  ⟨3604517,3880996⟩,
  ⟨3604437,3880923⟩,
  ⟨3604358,3880849⟩,
  ⟨3604279,3880775⟩,
  ⟨3604200,3880702⟩,
  ⟨3604121,3880628⟩,
  ⟨3604042,3880554⟩,
  ⟨3603963,3880481⟩,
  ⟨3603884,3880407⟩,
  ⟨3603805,3880333⟩,
  ⟨3603726,3880260⟩,
  ⟨3603647,3880186⟩,
  ⟨3603568,3880113⟩,
  ⟨3603489,3880039⟩,
  ⟨3603410,3879965⟩,
  ⟨3603331,3879892⟩,
  ⟨3603252,3879818⟩,
  ⟨3603173,3879745⟩,
  ⟨3603095,3879671⟩,
  ⟨3603016,3879598⟩,
  ⟨3602937,3879524⟩,
  ⟨3602858,3879451⟩,
  ⟨3602779,3879377⟩,
  ⟨3602700,3879304⟩,
  ⟨3602621,3879230⟩
]

theorem screenA148300Block06592_06624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06592 screenA148300Boundary06624 screenA148300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6592 screenA148300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06624_06656 : List CellEndpoint := [
  ⟨3602542,3879157⟩,
  ⟨3602464,3879083⟩,
  ⟨3602385,3879010⟩,
  ⟨3602306,3878937⟩,
  ⟨3602227,3878863⟩,
  ⟨3602148,3878790⟩,
  ⟨3602070,3878716⟩,
  ⟨3601991,3878643⟩,
  ⟨3601912,3878570⟩,
  ⟨3601833,3878496⟩,
  ⟨3601754,3878423⟩,
  ⟨3601676,3878350⟩,
  ⟨3601597,3878276⟩,
  ⟨3601518,3878203⟩,
  ⟨3601440,3878130⟩,
  ⟨3601361,3878056⟩,
  ⟨3601282,3877983⟩,
  ⟨3601204,3877910⟩,
  ⟨3601125,3877836⟩,
  ⟨3601046,3877763⟩,
  ⟨3600968,3877690⟩,
  ⟨3600889,3877617⟩,
  ⟨3600810,3877543⟩,
  ⟨3600732,3877470⟩,
  ⟨3600653,3877397⟩,
  ⟨3600575,3877324⟩,
  ⟨3600496,3877250⟩,
  ⟨3600417,3877177⟩,
  ⟨3600339,3877104⟩,
  ⟨3600260,3877031⟩,
  ⟨3600182,3876958⟩,
  ⟨3600103,3876885⟩
]

theorem screenA148300Block06624_06656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06624 screenA148300Boundary06656 screenA148300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 6624 screenA148300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows06144_06208 : List CellEndpoint := screenA148300Rows06144_06176++screenA148300Rows06176_06208
theorem screenA148300Block06144_06208 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary06208 screenA148300Rows06144_06208 :=
  screenA148300Block06144_06176.append screenA148300Block06176_06208

def screenA148300Rows06208_06272 : List CellEndpoint := screenA148300Rows06208_06240++screenA148300Rows06240_06272
theorem screenA148300Block06208_06272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06208 screenA148300Boundary06272 screenA148300Rows06208_06272 :=
  screenA148300Block06208_06240.append screenA148300Block06240_06272

def screenA148300Rows06144_06272 : List CellEndpoint := screenA148300Rows06144_06208++screenA148300Rows06208_06272
theorem screenA148300Block06144_06272 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary06272 screenA148300Rows06144_06272 :=
  screenA148300Block06144_06208.append screenA148300Block06208_06272

def screenA148300Rows06272_06336 : List CellEndpoint := screenA148300Rows06272_06304++screenA148300Rows06304_06336
theorem screenA148300Block06272_06336 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06272 screenA148300Boundary06336 screenA148300Rows06272_06336 :=
  screenA148300Block06272_06304.append screenA148300Block06304_06336

def screenA148300Rows06336_06400 : List CellEndpoint := screenA148300Rows06336_06368++screenA148300Rows06368_06400
theorem screenA148300Block06336_06400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06336 screenA148300Boundary06400 screenA148300Rows06336_06400 :=
  screenA148300Block06336_06368.append screenA148300Block06368_06400

def screenA148300Rows06272_06400 : List CellEndpoint := screenA148300Rows06272_06336++screenA148300Rows06336_06400
theorem screenA148300Block06272_06400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06272 screenA148300Boundary06400 screenA148300Rows06272_06400 :=
  screenA148300Block06272_06336.append screenA148300Block06336_06400

def screenA148300Rows06144_06400 : List CellEndpoint := screenA148300Rows06144_06272++screenA148300Rows06272_06400
theorem screenA148300Block06144_06400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary06400 screenA148300Rows06144_06400 :=
  screenA148300Block06144_06272.append screenA148300Block06272_06400

def screenA148300Rows06400_06464 : List CellEndpoint := screenA148300Rows06400_06432++screenA148300Rows06432_06464
theorem screenA148300Block06400_06464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06400 screenA148300Boundary06464 screenA148300Rows06400_06464 :=
  screenA148300Block06400_06432.append screenA148300Block06432_06464

def screenA148300Rows06464_06528 : List CellEndpoint := screenA148300Rows06464_06496++screenA148300Rows06496_06528
theorem screenA148300Block06464_06528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06464 screenA148300Boundary06528 screenA148300Rows06464_06528 :=
  screenA148300Block06464_06496.append screenA148300Block06496_06528

def screenA148300Rows06400_06528 : List CellEndpoint := screenA148300Rows06400_06464++screenA148300Rows06464_06528
theorem screenA148300Block06400_06528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06400 screenA148300Boundary06528 screenA148300Rows06400_06528 :=
  screenA148300Block06400_06464.append screenA148300Block06464_06528

def screenA148300Rows06528_06592 : List CellEndpoint := screenA148300Rows06528_06560++screenA148300Rows06560_06592
theorem screenA148300Block06528_06592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06528 screenA148300Boundary06592 screenA148300Rows06528_06592 :=
  screenA148300Block06528_06560.append screenA148300Block06560_06592

def screenA148300Rows06592_06656 : List CellEndpoint := screenA148300Rows06592_06624++screenA148300Rows06624_06656
theorem screenA148300Block06592_06656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06592 screenA148300Boundary06656 screenA148300Rows06592_06656 :=
  screenA148300Block06592_06624.append screenA148300Block06624_06656

def screenA148300Rows06528_06656 : List CellEndpoint := screenA148300Rows06528_06592++screenA148300Rows06592_06656
theorem screenA148300Block06528_06656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06528 screenA148300Boundary06656 screenA148300Rows06528_06656 :=
  screenA148300Block06528_06592.append screenA148300Block06592_06656

def screenA148300Rows06400_06656 : List CellEndpoint := screenA148300Rows06400_06528++screenA148300Rows06528_06656
theorem screenA148300Block06400_06656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06400 screenA148300Boundary06656 screenA148300Rows06400_06656 :=
  screenA148300Block06400_06528.append screenA148300Block06528_06656

def screenA148300Rows06144_06656 : List CellEndpoint := screenA148300Rows06144_06400++screenA148300Rows06400_06656
theorem screenA148300Block06144_06656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary06144 screenA148300Boundary06656 screenA148300Rows06144_06656 :=
  screenA148300Block06144_06400.append screenA148300Block06400_06656

end V8.RealModel.ScreenGrid
