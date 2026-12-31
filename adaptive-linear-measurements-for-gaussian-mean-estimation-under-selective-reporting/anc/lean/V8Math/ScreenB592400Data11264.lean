import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows11264_11296 : List CellEndpoint := [
  ⟨3702135,3974190⟩,
  ⟨3702089,3974148⟩,
  ⟨3702043,3974106⟩,
  ⟨3701997,3974064⟩,
  ⟨3701951,3974021⟩,
  ⟨3701905,3973979⟩,
  ⟨3701859,3973937⟩,
  ⟨3701813,3973895⟩,
  ⟨3701767,3973852⟩,
  ⟨3701721,3973810⟩,
  ⟨3701675,3973768⟩,
  ⟨3701629,3973726⟩,
  ⟨3701583,3973683⟩,
  ⟨3701537,3973641⟩,
  ⟨3701491,3973599⟩,
  ⟨3701445,3973557⟩,
  ⟨3701399,3973515⟩,
  ⟨3701354,3973472⟩,
  ⟨3701308,3973430⟩,
  ⟨3701262,3973388⟩,
  ⟨3701216,3973346⟩,
  ⟨3701170,3973304⟩,
  ⟨3701124,3973261⟩,
  ⟨3701078,3973219⟩,
  ⟨3701032,3973177⟩,
  ⟨3700986,3973135⟩,
  ⟨3700940,3973093⟩,
  ⟨3700894,3973050⟩,
  ⟨3700849,3973008⟩,
  ⟨3700803,3972966⟩,
  ⟨3700757,3972924⟩,
  ⟨3700711,3972882⟩
]

theorem screenB592400Block11264_11296 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary11296 screenB592400Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11264 screenB592400Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11296_11328 : List CellEndpoint := [
  ⟨3700665,3972840⟩,
  ⟨3700619,3972797⟩,
  ⟨3700573,3972755⟩,
  ⟨3700527,3972713⟩,
  ⟨3700482,3972671⟩,
  ⟨3700436,3972629⟩,
  ⟨3700390,3972587⟩,
  ⟨3700344,3972545⟩,
  ⟨3700298,3972502⟩,
  ⟨3700252,3972460⟩,
  ⟨3700206,3972418⟩,
  ⟨3700161,3972376⟩,
  ⟨3700115,3972334⟩,
  ⟨3700069,3972292⟩,
  ⟨3700023,3972250⟩,
  ⟨3699977,3972208⟩,
  ⟨3699931,3972166⟩,
  ⟨3699886,3972123⟩,
  ⟨3699840,3972081⟩,
  ⟨3699794,3972039⟩,
  ⟨3699748,3971997⟩,
  ⟨3699702,3971955⟩,
  ⟨3699657,3971913⟩,
  ⟨3699611,3971871⟩,
  ⟨3699565,3971829⟩,
  ⟨3699519,3971787⟩,
  ⟨3699473,3971745⟩,
  ⟨3699428,3971703⟩,
  ⟨3699382,3971661⟩,
  ⟨3699336,3971618⟩,
  ⟨3699290,3971576⟩,
  ⟨3699244,3971534⟩
]

theorem screenB592400Block11296_11328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11296 screenB592400Boundary11328 screenB592400Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11296 screenB592400Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11328_11360 : List CellEndpoint := [
  ⟨3699199,3971492⟩,
  ⟨3699153,3971450⟩,
  ⟨3699107,3971408⟩,
  ⟨3699061,3971366⟩,
  ⟨3699016,3971324⟩,
  ⟨3698970,3971282⟩,
  ⟨3698924,3971240⟩,
  ⟨3698878,3971198⟩,
  ⟨3698833,3971156⟩,
  ⟨3698787,3971114⟩,
  ⟨3698741,3971072⟩,
  ⟨3698695,3971030⟩,
  ⟨3698650,3970988⟩,
  ⟨3698604,3970946⟩,
  ⟨3698558,3970904⟩,
  ⟨3698512,3970862⟩,
  ⟨3698467,3970820⟩,
  ⟨3698421,3970778⟩,
  ⟨3698375,3970736⟩,
  ⟨3698330,3970694⟩,
  ⟨3698284,3970652⟩,
  ⟨3698238,3970610⟩,
  ⟨3698192,3970568⟩,
  ⟨3698147,3970526⟩,
  ⟨3698101,3970484⟩,
  ⟨3698055,3970442⟩,
  ⟨3698010,3970400⟩,
  ⟨3697964,3970358⟩,
  ⟨3697918,3970316⟩,
  ⟨3697873,3970274⟩,
  ⟨3697827,3970232⟩,
  ⟨3697781,3970190⟩
]

theorem screenB592400Block11328_11360 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11328 screenB592400Boundary11360 screenB592400Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11328 screenB592400Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11360_11392 : List CellEndpoint := [
  ⟨3697736,3970148⟩,
  ⟨3697690,3970106⟩,
  ⟨3697644,3970064⟩,
  ⟨3697599,3970022⟩,
  ⟨3697553,3969981⟩,
  ⟨3697507,3969939⟩,
  ⟨3697462,3969897⟩,
  ⟨3697416,3969855⟩,
  ⟨3697370,3969813⟩,
  ⟨3697325,3969771⟩,
  ⟨3697279,3969729⟩,
  ⟨3697233,3969687⟩,
  ⟨3697188,3969645⟩,
  ⟨3697142,3969603⟩,
  ⟨3697096,3969561⟩,
  ⟨3697051,3969519⟩,
  ⟨3697005,3969478⟩,
  ⟨3696959,3969436⟩,
  ⟨3696914,3969394⟩,
  ⟨3696868,3969352⟩,
  ⟨3696823,3969310⟩,
  ⟨3696777,3969268⟩,
  ⟨3696731,3969226⟩,
  ⟨3696686,3969184⟩,
  ⟨3696640,3969143⟩,
  ⟨3696595,3969101⟩,
  ⟨3696549,3969059⟩,
  ⟨3696503,3969017⟩,
  ⟨3696458,3968975⟩,
  ⟨3696412,3968933⟩,
  ⟨3696367,3968891⟩,
  ⟨3696321,3968850⟩
]

theorem screenB592400Block11360_11392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11360 screenB592400Boundary11392 screenB592400Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11360 screenB592400Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11392_11424 : List CellEndpoint := [
  ⟨3696276,3968808⟩,
  ⟨3696230,3968766⟩,
  ⟨3696184,3968724⟩,
  ⟨3696139,3968682⟩,
  ⟨3696093,3968640⟩,
  ⟨3696048,3968599⟩,
  ⟨3696002,3968557⟩,
  ⟨3695957,3968515⟩,
  ⟨3695911,3968473⟩,
  ⟨3695866,3968431⟩,
  ⟨3695820,3968389⟩,
  ⟨3695774,3968348⟩,
  ⟨3695729,3968306⟩,
  ⟨3695683,3968264⟩,
  ⟨3695638,3968222⟩,
  ⟨3695592,3968180⟩,
  ⟨3695547,3968139⟩,
  ⟨3695501,3968097⟩,
  ⟨3695456,3968055⟩,
  ⟨3695410,3968013⟩,
  ⟨3695365,3967972⟩,
  ⟨3695319,3967930⟩,
  ⟨3695274,3967888⟩,
  ⟨3695228,3967846⟩,
  ⟨3695183,3967804⟩,
  ⟨3695137,3967763⟩,
  ⟨3695092,3967721⟩,
  ⟨3695046,3967679⟩,
  ⟨3695001,3967637⟩,
  ⟨3694955,3967596⟩,
  ⟨3694910,3967554⟩,
  ⟨3694864,3967512⟩
]

theorem screenB592400Block11392_11424 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11392 screenB592400Boundary11424 screenB592400Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11392 screenB592400Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11424_11456 : List CellEndpoint := [
  ⟨3694819,3967470⟩,
  ⟨3694773,3967429⟩,
  ⟨3694728,3967387⟩,
  ⟨3694683,3967345⟩,
  ⟨3694637,3967304⟩,
  ⟨3694592,3967262⟩,
  ⟨3694546,3967220⟩,
  ⟨3694501,3967178⟩,
  ⟨3694455,3967137⟩,
  ⟨3694410,3967095⟩,
  ⟨3694364,3967053⟩,
  ⟨3694319,3967012⟩,
  ⟨3694274,3966970⟩,
  ⟨3694228,3966928⟩,
  ⟨3694183,3966886⟩,
  ⟨3694137,3966845⟩,
  ⟨3694092,3966803⟩,
  ⟨3694047,3966761⟩,
  ⟨3694001,3966720⟩,
  ⟨3693956,3966678⟩,
  ⟨3693910,3966636⟩,
  ⟨3693865,3966595⟩,
  ⟨3693820,3966553⟩,
  ⟨3693774,3966511⟩,
  ⟨3693729,3966470⟩,
  ⟨3693683,3966428⟩,
  ⟨3693638,3966386⟩,
  ⟨3693593,3966345⟩,
  ⟨3693547,3966303⟩,
  ⟨3693502,3966261⟩,
  ⟨3693457,3966220⟩,
  ⟨3693411,3966178⟩
]

theorem screenB592400Block11424_11456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11424 screenB592400Boundary11456 screenB592400Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11424 screenB592400Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11456_11488 : List CellEndpoint := [
  ⟨3693366,3966137⟩,
  ⟨3693320,3966095⟩,
  ⟨3693275,3966053⟩,
  ⟨3693230,3966012⟩,
  ⟨3693184,3965970⟩,
  ⟨3693139,3965928⟩,
  ⟨3693094,3965887⟩,
  ⟨3693048,3965845⟩,
  ⟨3693003,3965804⟩,
  ⟨3692958,3965762⟩,
  ⟨3692912,3965720⟩,
  ⟨3692867,3965679⟩,
  ⟨3692822,3965637⟩,
  ⟨3692776,3965596⟩,
  ⟨3692731,3965554⟩,
  ⟨3692686,3965512⟩,
  ⟨3692640,3965471⟩,
  ⟨3692595,3965429⟩,
  ⟨3692550,3965388⟩,
  ⟨3692504,3965346⟩,
  ⟨3692459,3965305⟩,
  ⟨3692414,3965263⟩,
  ⟨3692369,3965221⟩,
  ⟨3692323,3965180⟩,
  ⟨3692278,3965138⟩,
  ⟨3692233,3965097⟩,
  ⟨3692187,3965055⟩,
  ⟨3692142,3965014⟩,
  ⟨3692097,3964972⟩,
  ⟨3692052,3964931⟩,
  ⟨3692006,3964889⟩,
  ⟨3691961,3964847⟩
]

theorem screenB592400Block11456_11488 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11456 screenB592400Boundary11488 screenB592400Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11456 screenB592400Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11488_11520 : List CellEndpoint := [
  ⟨3691916,3964806⟩,
  ⟨3691871,3964764⟩,
  ⟨3691825,3964723⟩,
  ⟨3691780,3964681⟩,
  ⟨3691735,3964640⟩,
  ⟨3691690,3964598⟩,
  ⟨3691644,3964557⟩,
  ⟨3691599,3964515⟩,
  ⟨3691554,3964474⟩,
  ⟨3691509,3964432⟩,
  ⟨3691463,3964391⟩,
  ⟨3691418,3964349⟩,
  ⟨3691373,3964308⟩,
  ⟨3691328,3964266⟩,
  ⟨3691283,3964225⟩,
  ⟨3691237,3964183⟩,
  ⟨3691192,3964142⟩,
  ⟨3691147,3964100⟩,
  ⟨3691102,3964059⟩,
  ⟨3691056,3964017⟩,
  ⟨3691011,3963976⟩,
  ⟨3690966,3963935⟩,
  ⟨3690921,3963893⟩,
  ⟨3690876,3963852⟩,
  ⟨3690830,3963810⟩,
  ⟨3690785,3963769⟩,
  ⟨3690740,3963727⟩,
  ⟨3690695,3963686⟩,
  ⟨3690650,3963644⟩,
  ⟨3690605,3963603⟩,
  ⟨3690559,3963561⟩,
  ⟨3690514,3963520⟩
]

theorem screenB592400Block11488_11520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11488 screenB592400Boundary11520 screenB592400Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11488 screenB592400Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11520_11552 : List CellEndpoint := [
  ⟨3690469,3963479⟩,
  ⟨3690424,3963437⟩,
  ⟨3690379,3963396⟩,
  ⟨3690334,3963354⟩,
  ⟨3690288,3963313⟩,
  ⟨3690243,3963272⟩,
  ⟨3690198,3963230⟩,
  ⟨3690153,3963189⟩,
  ⟨3690108,3963147⟩,
  ⟨3690063,3963106⟩,
  ⟨3690018,3963065⟩,
  ⟨3689972,3963023⟩,
  ⟨3689927,3962982⟩,
  ⟨3689882,3962940⟩,
  ⟨3689837,3962899⟩,
  ⟨3689792,3962858⟩,
  ⟨3689747,3962816⟩,
  ⟨3689702,3962775⟩,
  ⟨3689657,3962733⟩,
  ⟨3689611,3962692⟩,
  ⟨3689566,3962651⟩,
  ⟨3689521,3962609⟩,
  ⟨3689476,3962568⟩,
  ⟨3689431,3962527⟩,
  ⟨3689386,3962485⟩,
  ⟨3689341,3962444⟩,
  ⟨3689296,3962403⟩,
  ⟨3689251,3962361⟩,
  ⟨3689206,3962320⟩,
  ⟨3689161,3962279⟩,
  ⟨3689115,3962237⟩,
  ⟨3689070,3962196⟩
]

theorem screenB592400Block11520_11552 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11520 screenB592400Boundary11552 screenB592400Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11520 screenB592400Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11552_11584 : List CellEndpoint := [
  ⟨3689025,3962155⟩,
  ⟨3688980,3962113⟩,
  ⟨3688935,3962072⟩,
  ⟨3688890,3962031⟩,
  ⟨3688845,3961989⟩,
  ⟨3688800,3961948⟩,
  ⟨3688755,3961907⟩,
  ⟨3688710,3961865⟩,
  ⟨3688665,3961824⟩,
  ⟨3688620,3961783⟩,
  ⟨3688575,3961742⟩,
  ⟨3688530,3961700⟩,
  ⟨3688485,3961659⟩,
  ⟨3688440,3961618⟩,
  ⟨3688395,3961576⟩,
  ⟨3688350,3961535⟩,
  ⟨3688305,3961494⟩,
  ⟨3688260,3961453⟩,
  ⟨3688215,3961411⟩,
  ⟨3688170,3961370⟩,
  ⟨3688125,3961329⟩,
  ⟨3688080,3961287⟩,
  ⟨3688035,3961246⟩,
  ⟨3687990,3961205⟩,
  ⟨3687945,3961164⟩,
  ⟨3687900,3961122⟩,
  ⟨3687855,3961081⟩,
  ⟨3687810,3961040⟩,
  ⟨3687765,3960999⟩,
  ⟨3687720,3960958⟩,
  ⟨3687675,3960916⟩,
  ⟨3687630,3960875⟩
]

theorem screenB592400Block11552_11584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11552 screenB592400Boundary11584 screenB592400Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11552 screenB592400Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11584_11616 : List CellEndpoint := [
  ⟨3687585,3960834⟩,
  ⟨3687540,3960793⟩,
  ⟨3687495,3960751⟩,
  ⟨3687450,3960710⟩,
  ⟨3687405,3960669⟩,
  ⟨3687360,3960628⟩,
  ⟨3687315,3960587⟩,
  ⟨3687270,3960545⟩,
  ⟨3687226,3960504⟩,
  ⟨3687181,3960463⟩,
  ⟨3687136,3960422⟩,
  ⟨3687091,3960381⟩,
  ⟨3687046,3960339⟩,
  ⟨3687001,3960298⟩,
  ⟨3686956,3960257⟩,
  ⟨3686911,3960216⟩,
  ⟨3686866,3960175⟩,
  ⟨3686821,3960134⟩,
  ⟨3686776,3960092⟩,
  ⟨3686731,3960051⟩,
  ⟨3686686,3960010⟩,
  ⟨3686642,3959969⟩,
  ⟨3686597,3959928⟩,
  ⟨3686552,3959887⟩,
  ⟨3686507,3959845⟩,
  ⟨3686462,3959804⟩,
  ⟨3686417,3959763⟩,
  ⟨3686372,3959722⟩,
  ⟨3686327,3959681⟩,
  ⟨3686282,3959640⟩,
  ⟨3686238,3959599⟩,
  ⟨3686193,3959557⟩
]

theorem screenB592400Block11584_11616 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11584 screenB592400Boundary11616 screenB592400Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11584 screenB592400Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11616_11648 : List CellEndpoint := [
  ⟨3686148,3959516⟩,
  ⟨3686103,3959475⟩,
  ⟨3686058,3959434⟩,
  ⟨3686013,3959393⟩,
  ⟨3685968,3959352⟩,
  ⟨3685924,3959311⟩,
  ⟨3685879,3959270⟩,
  ⟨3685834,3959229⟩,
  ⟨3685789,3959187⟩,
  ⟨3685744,3959146⟩,
  ⟨3685699,3959105⟩,
  ⟨3685655,3959064⟩,
  ⟨3685610,3959023⟩,
  ⟨3685565,3958982⟩,
  ⟨3685520,3958941⟩,
  ⟨3685475,3958900⟩,
  ⟨3685431,3958859⟩,
  ⟨3685386,3958818⟩,
  ⟨3685341,3958777⟩,
  ⟨3685296,3958736⟩,
  ⟨3685251,3958695⟩,
  ⟨3685206,3958654⟩,
  ⟨3685162,3958612⟩,
  ⟨3685117,3958571⟩,
  ⟨3685072,3958530⟩,
  ⟨3685027,3958489⟩,
  ⟨3684983,3958448⟩,
  ⟨3684938,3958407⟩,
  ⟨3684893,3958366⟩,
  ⟨3684848,3958325⟩,
  ⟨3684803,3958284⟩,
  ⟨3684759,3958243⟩
]

theorem screenB592400Block11616_11648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11616 screenB592400Boundary11648 screenB592400Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11616 screenB592400Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11648_11680 : List CellEndpoint := [
  ⟨3684714,3958202⟩,
  ⟨3684669,3958161⟩,
  ⟨3684624,3958120⟩,
  ⟨3684580,3958079⟩,
  ⟨3684535,3958038⟩,
  ⟨3684490,3957997⟩,
  ⟨3684445,3957956⟩,
  ⟨3684401,3957915⟩,
  ⟨3684356,3957874⟩,
  ⟨3684311,3957833⟩,
  ⟨3684266,3957792⟩,
  ⟨3684222,3957751⟩,
  ⟨3684177,3957710⟩,
  ⟨3684132,3957669⟩,
  ⟨3684088,3957628⟩,
  ⟨3684043,3957587⟩,
  ⟨3683998,3957546⟩,
  ⟨3683953,3957505⟩,
  ⟨3683909,3957464⟩,
  ⟨3683864,3957423⟩,
  ⟨3683819,3957382⟩,
  ⟨3683775,3957341⟩,
  ⟨3683730,3957300⟩,
  ⟨3683685,3957259⟩,
  ⟨3683640,3957218⟩,
  ⟨3683596,3957178⟩,
  ⟨3683551,3957137⟩,
  ⟨3683506,3957096⟩,
  ⟨3683462,3957055⟩,
  ⟨3683417,3957014⟩,
  ⟨3683372,3956973⟩,
  ⟨3683328,3956932⟩
]

theorem screenB592400Block11648_11680 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11648 screenB592400Boundary11680 screenB592400Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11648 screenB592400Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11680_11712 : List CellEndpoint := [
  ⟨3683283,3956891⟩,
  ⟨3683238,3956850⟩,
  ⟨3683194,3956809⟩,
  ⟨3683149,3956768⟩,
  ⟨3683104,3956727⟩,
  ⟨3683060,3956686⟩,
  ⟨3683015,3956646⟩,
  ⟨3682971,3956605⟩,
  ⟨3682926,3956564⟩,
  ⟨3682881,3956523⟩,
  ⟨3682837,3956482⟩,
  ⟨3682792,3956441⟩,
  ⟨3682747,3956400⟩,
  ⟨3682703,3956359⟩,
  ⟨3682658,3956318⟩,
  ⟨3682613,3956278⟩,
  ⟨3682569,3956237⟩,
  ⟨3682524,3956196⟩,
  ⟨3682480,3956155⟩,
  ⟨3682435,3956114⟩,
  ⟨3682390,3956073⟩,
  ⟨3682346,3956032⟩,
  ⟨3682301,3955992⟩,
  ⟨3682257,3955951⟩,
  ⟨3682212,3955910⟩,
  ⟨3682167,3955869⟩,
  ⟨3682123,3955828⟩,
  ⟨3682078,3955787⟩,
  ⟨3682034,3955746⟩,
  ⟨3681989,3955706⟩,
  ⟨3681945,3955665⟩,
  ⟨3681900,3955624⟩
]

theorem screenB592400Block11680_11712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11680 screenB592400Boundary11712 screenB592400Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11680 screenB592400Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11712_11744 : List CellEndpoint := [
  ⟨3681855,3955583⟩,
  ⟨3681811,3955542⟩,
  ⟨3681766,3955502⟩,
  ⟨3681722,3955461⟩,
  ⟨3681677,3955420⟩,
  ⟨3681633,3955379⟩,
  ⟨3681588,3955338⟩,
  ⟨3681544,3955297⟩,
  ⟨3681499,3955257⟩,
  ⟨3681454,3955216⟩,
  ⟨3681410,3955175⟩,
  ⟨3681365,3955134⟩,
  ⟨3681321,3955094⟩,
  ⟨3681276,3955053⟩,
  ⟨3681232,3955012⟩,
  ⟨3681187,3954971⟩,
  ⟨3681143,3954930⟩,
  ⟨3681098,3954890⟩,
  ⟨3681054,3954849⟩,
  ⟨3681009,3954808⟩,
  ⟨3680965,3954767⟩,
  ⟨3680920,3954727⟩,
  ⟨3680876,3954686⟩,
  ⟨3680831,3954645⟩,
  ⟨3680787,3954604⟩,
  ⟨3680742,3954564⟩,
  ⟨3680698,3954523⟩,
  ⟨3680653,3954482⟩,
  ⟨3680609,3954441⟩,
  ⟨3680564,3954401⟩,
  ⟨3680520,3954360⟩,
  ⟨3680475,3954319⟩
]

theorem screenB592400Block11712_11744 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11712 screenB592400Boundary11744 screenB592400Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11712 screenB592400Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11744_11776 : List CellEndpoint := [
  ⟨3680431,3954278⟩,
  ⟨3680386,3954238⟩,
  ⟨3680342,3954197⟩,
  ⟨3680297,3954156⟩,
  ⟨3680253,3954116⟩,
  ⟨3680208,3954075⟩,
  ⟨3680164,3954034⟩,
  ⟨3680119,3953994⟩,
  ⟨3680075,3953953⟩,
  ⟨3680031,3953912⟩,
  ⟨3679986,3953871⟩,
  ⟨3679942,3953831⟩,
  ⟨3679897,3953790⟩,
  ⟨3679853,3953749⟩,
  ⟨3679808,3953709⟩,
  ⟨3679764,3953668⟩,
  ⟨3679720,3953627⟩,
  ⟨3679675,3953587⟩,
  ⟨3679631,3953546⟩,
  ⟨3679586,3953505⟩,
  ⟨3679542,3953465⟩,
  ⟨3679497,3953424⟩,
  ⟨3679453,3953383⟩,
  ⟨3679409,3953343⟩,
  ⟨3679364,3953302⟩,
  ⟨3679320,3953261⟩,
  ⟨3679276,3953221⟩,
  ⟨3679231,3953180⟩,
  ⟨3679187,3953139⟩,
  ⟨3679142,3953099⟩,
  ⟨3679098,3953058⟩,
  ⟨3679054,3953018⟩
]

theorem screenB592400Block11744_11776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11744 screenB592400Boundary11776 screenB592400Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11744 screenB592400Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11776_11808 : List CellEndpoint := [
  ⟨3679009,3952977⟩,
  ⟨3678965,3952936⟩,
  ⟨3678920,3952896⟩,
  ⟨3678876,3952855⟩,
  ⟨3678832,3952815⟩,
  ⟨3678787,3952774⟩,
  ⟨3678743,3952733⟩,
  ⟨3678699,3952693⟩,
  ⟨3678654,3952652⟩,
  ⟨3678610,3952611⟩,
  ⟨3678566,3952571⟩,
  ⟨3678521,3952530⟩,
  ⟨3678477,3952490⟩,
  ⟨3678433,3952449⟩,
  ⟨3678388,3952409⟩,
  ⟨3678344,3952368⟩,
  ⟨3678300,3952327⟩,
  ⟨3678255,3952287⟩,
  ⟨3678211,3952246⟩,
  ⟨3678167,3952206⟩,
  ⟨3678122,3952165⟩,
  ⟨3678078,3952125⟩,
  ⟨3678034,3952084⟩,
  ⟨3677989,3952043⟩,
  ⟨3677945,3952003⟩,
  ⟨3677901,3951962⟩,
  ⟨3677857,3951922⟩,
  ⟨3677812,3951881⟩,
  ⟨3677768,3951841⟩,
  ⟨3677724,3951800⟩,
  ⟨3677679,3951760⟩,
  ⟨3677635,3951719⟩
]

theorem screenB592400Block11776_11808 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11776 screenB592400Boundary11808 screenB592400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11776 screenB592400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11808_11840 : List CellEndpoint := [
  ⟨3677591,3951679⟩,
  ⟨3677547,3951638⟩,
  ⟨3677502,3951598⟩,
  ⟨3677458,3951557⟩,
  ⟨3677414,3951517⟩,
  ⟨3677370,3951476⟩,
  ⟨3677325,3951436⟩,
  ⟨3677281,3951395⟩,
  ⟨3677237,3951355⟩,
  ⟨3677193,3951314⟩,
  ⟨3677148,3951274⟩,
  ⟨3677104,3951233⟩,
  ⟨3677060,3951193⟩,
  ⟨3677016,3951152⟩,
  ⟨3676971,3951112⟩,
  ⟨3676927,3951071⟩,
  ⟨3676883,3951031⟩,
  ⟨3676839,3950990⟩,
  ⟨3676794,3950950⟩,
  ⟨3676750,3950909⟩,
  ⟨3676706,3950869⟩,
  ⟨3676662,3950828⟩,
  ⟨3676618,3950788⟩,
  ⟨3676573,3950747⟩,
  ⟨3676529,3950707⟩,
  ⟨3676485,3950666⟩,
  ⟨3676441,3950626⟩,
  ⟨3676397,3950586⟩,
  ⟨3676352,3950545⟩,
  ⟨3676308,3950505⟩,
  ⟨3676264,3950464⟩,
  ⟨3676220,3950424⟩
]

theorem screenB592400Block11808_11840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11808 screenB592400Boundary11840 screenB592400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11808 screenB592400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11840_11872 : List CellEndpoint := [
  ⟨3676176,3950383⟩,
  ⟨3676131,3950343⟩,
  ⟨3676087,3950303⟩,
  ⟨3676043,3950262⟩,
  ⟨3675999,3950222⟩,
  ⟨3675955,3950181⟩,
  ⟨3675911,3950141⟩,
  ⟨3675866,3950100⟩,
  ⟨3675822,3950060⟩,
  ⟨3675778,3950020⟩,
  ⟨3675734,3949979⟩,
  ⟨3675690,3949939⟩,
  ⟨3675646,3949898⟩,
  ⟨3675602,3949858⟩,
  ⟨3675557,3949818⟩,
  ⟨3675513,3949777⟩,
  ⟨3675469,3949737⟩,
  ⟨3675425,3949697⟩,
  ⟨3675381,3949656⟩,
  ⟨3675337,3949616⟩,
  ⟨3675293,3949575⟩,
  ⟨3675248,3949535⟩,
  ⟨3675204,3949495⟩,
  ⟨3675160,3949454⟩,
  ⟨3675116,3949414⟩,
  ⟨3675072,3949374⟩,
  ⟨3675028,3949333⟩,
  ⟨3674984,3949293⟩,
  ⟨3674940,3949253⟩,
  ⟨3674896,3949212⟩,
  ⟨3674851,3949172⟩,
  ⟨3674807,3949132⟩
]

theorem screenB592400Block11840_11872 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11840 screenB592400Boundary11872 screenB592400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11840 screenB592400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11872_11904 : List CellEndpoint := [
  ⟨3674763,3949091⟩,
  ⟨3674719,3949051⟩,
  ⟨3674675,3949011⟩,
  ⟨3674631,3948970⟩,
  ⟨3674587,3948930⟩,
  ⟨3674543,3948890⟩,
  ⟨3674499,3948849⟩,
  ⟨3674455,3948809⟩,
  ⟨3674411,3948769⟩,
  ⟨3674367,3948728⟩,
  ⟨3674322,3948688⟩,
  ⟨3674278,3948648⟩,
  ⟨3674234,3948607⟩,
  ⟨3674190,3948567⟩,
  ⟨3674146,3948527⟩,
  ⟨3674102,3948487⟩,
  ⟨3674058,3948446⟩,
  ⟨3674014,3948406⟩,
  ⟨3673970,3948366⟩,
  ⟨3673926,3948326⟩,
  ⟨3673882,3948285⟩,
  ⟨3673838,3948245⟩,
  ⟨3673794,3948205⟩,
  ⟨3673750,3948164⟩,
  ⟨3673706,3948124⟩,
  ⟨3673662,3948084⟩,
  ⟨3673618,3948044⟩,
  ⟨3673574,3948003⟩,
  ⟨3673530,3947963⟩,
  ⟨3673486,3947923⟩,
  ⟨3673442,3947883⟩,
  ⟨3673398,3947842⟩
]

theorem screenB592400Block11872_11904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11872 screenB592400Boundary11904 screenB592400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11872 screenB592400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11904_11936 : List CellEndpoint := [
  ⟨3673354,3947802⟩,
  ⟨3673310,3947762⟩,
  ⟨3673266,3947722⟩,
  ⟨3673222,3947682⟩,
  ⟨3673178,3947641⟩,
  ⟨3673134,3947601⟩,
  ⟨3673090,3947561⟩,
  ⟨3673046,3947521⟩,
  ⟨3673002,3947480⟩,
  ⟨3672958,3947440⟩,
  ⟨3672914,3947400⟩,
  ⟨3672870,3947360⟩,
  ⟨3672826,3947320⟩,
  ⟨3672782,3947279⟩,
  ⟨3672738,3947239⟩,
  ⟨3672694,3947199⟩,
  ⟨3672651,3947159⟩,
  ⟨3672607,3947119⟩,
  ⟨3672563,3947079⟩,
  ⟨3672519,3947038⟩,
  ⟨3672475,3946998⟩,
  ⟨3672431,3946958⟩,
  ⟨3672387,3946918⟩,
  ⟨3672343,3946878⟩,
  ⟨3672299,3946837⟩,
  ⟨3672255,3946797⟩,
  ⟨3672211,3946757⟩,
  ⟨3672167,3946717⟩,
  ⟨3672123,3946677⟩,
  ⟨3672080,3946637⟩,
  ⟨3672036,3946597⟩,
  ⟨3671992,3946556⟩
]

theorem screenB592400Block11904_11936 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11904 screenB592400Boundary11936 screenB592400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11904 screenB592400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11936_11968 : List CellEndpoint := [
  ⟨3671948,3946516⟩,
  ⟨3671904,3946476⟩,
  ⟨3671860,3946436⟩,
  ⟨3671816,3946396⟩,
  ⟨3671772,3946356⟩,
  ⟨3671728,3946316⟩,
  ⟨3671685,3946276⟩,
  ⟨3671641,3946235⟩,
  ⟨3671597,3946195⟩,
  ⟨3671553,3946155⟩,
  ⟨3671509,3946115⟩,
  ⟨3671465,3946075⟩,
  ⟨3671421,3946035⟩,
  ⟨3671377,3945995⟩,
  ⟨3671334,3945955⟩,
  ⟨3671290,3945915⟩,
  ⟨3671246,3945874⟩,
  ⟨3671202,3945834⟩,
  ⟨3671158,3945794⟩,
  ⟨3671114,3945754⟩,
  ⟨3671071,3945714⟩,
  ⟨3671027,3945674⟩,
  ⟨3670983,3945634⟩,
  ⟨3670939,3945594⟩,
  ⟨3670895,3945554⟩,
  ⟨3670851,3945514⟩,
  ⟨3670808,3945474⟩,
  ⟨3670764,3945434⟩,
  ⟨3670720,3945394⟩,
  ⟨3670676,3945354⟩,
  ⟨3670632,3945313⟩,
  ⟨3670588,3945273⟩
]

theorem screenB592400Block11936_11968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11936 screenB592400Boundary11968 screenB592400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11936 screenB592400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11968_12000 : List CellEndpoint := [
  ⟨3670545,3945233⟩,
  ⟨3670501,3945193⟩,
  ⟨3670457,3945153⟩,
  ⟨3670413,3945113⟩,
  ⟨3670369,3945073⟩,
  ⟨3670326,3945033⟩,
  ⟨3670282,3944993⟩,
  ⟨3670238,3944953⟩,
  ⟨3670194,3944913⟩,
  ⟨3670151,3944873⟩,
  ⟨3670107,3944833⟩,
  ⟨3670063,3944793⟩,
  ⟨3670019,3944753⟩,
  ⟨3669975,3944713⟩,
  ⟨3669932,3944673⟩,
  ⟨3669888,3944633⟩,
  ⟨3669844,3944593⟩,
  ⟨3669800,3944553⟩,
  ⟨3669757,3944513⟩,
  ⟨3669713,3944473⟩,
  ⟨3669669,3944433⟩,
  ⟨3669625,3944393⟩,
  ⟨3669582,3944353⟩,
  ⟨3669538,3944313⟩,
  ⟨3669494,3944273⟩,
  ⟨3669450,3944233⟩,
  ⟨3669407,3944193⟩,
  ⟨3669363,3944153⟩,
  ⟨3669319,3944113⟩,
  ⟨3669275,3944073⟩,
  ⟨3669232,3944033⟩,
  ⟨3669188,3943994⟩
]

theorem screenB592400Block11968_12000 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11968 screenB592400Boundary12000 screenB592400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 11968 screenB592400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12000_12032 : List CellEndpoint := [
  ⟨3669144,3943954⟩,
  ⟨3669101,3943914⟩,
  ⟨3669057,3943874⟩,
  ⟨3669013,3943834⟩,
  ⟨3668969,3943794⟩,
  ⟨3668926,3943754⟩,
  ⟨3668882,3943714⟩,
  ⟨3668838,3943674⟩,
  ⟨3668795,3943634⟩,
  ⟨3668751,3943594⟩,
  ⟨3668707,3943554⟩,
  ⟨3668664,3943514⟩,
  ⟨3668620,3943474⟩,
  ⟨3668576,3943435⟩,
  ⟨3668533,3943395⟩,
  ⟨3668489,3943355⟩,
  ⟨3668445,3943315⟩,
  ⟨3668402,3943275⟩,
  ⟨3668358,3943235⟩,
  ⟨3668314,3943195⟩,
  ⟨3668271,3943155⟩,
  ⟨3668227,3943115⟩,
  ⟨3668183,3943075⟩,
  ⟨3668140,3943036⟩,
  ⟨3668096,3942996⟩,
  ⟨3668052,3942956⟩,
  ⟨3668009,3942916⟩,
  ⟨3667965,3942876⟩,
  ⟨3667922,3942836⟩,
  ⟨3667878,3942796⟩,
  ⟨3667834,3942757⟩,
  ⟨3667791,3942717⟩
]

theorem screenB592400Block12000_12032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12000 screenB592400Boundary12032 screenB592400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12000 screenB592400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12032_12064 : List CellEndpoint := [
  ⟨3667747,3942677⟩,
  ⟨3667703,3942637⟩,
  ⟨3667660,3942597⟩,
  ⟨3667616,3942557⟩,
  ⟨3667573,3942517⟩,
  ⟨3667529,3942478⟩,
  ⟨3667485,3942438⟩,
  ⟨3667442,3942398⟩,
  ⟨3667398,3942358⟩,
  ⟨3667355,3942318⟩,
  ⟨3667311,3942278⟩,
  ⟨3667268,3942239⟩,
  ⟨3667224,3942199⟩,
  ⟨3667180,3942159⟩,
  ⟨3667137,3942119⟩,
  ⟨3667093,3942079⟩,
  ⟨3667050,3942040⟩,
  ⟨3667006,3942000⟩,
  ⟨3666962,3941960⟩,
  ⟨3666919,3941920⟩,
  ⟨3666875,3941880⟩,
  ⟨3666832,3941841⟩,
  ⟨3666788,3941801⟩,
  ⟨3666745,3941761⟩,
  ⟨3666701,3941721⟩,
  ⟨3666658,3941681⟩,
  ⟨3666614,3941642⟩,
  ⟨3666571,3941602⟩,
  ⟨3666527,3941562⟩,
  ⟨3666483,3941522⟩,
  ⟨3666440,3941483⟩,
  ⟨3666396,3941443⟩
]

theorem screenB592400Block12032_12064 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12032 screenB592400Boundary12064 screenB592400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12032 screenB592400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12064_12096 : List CellEndpoint := [
  ⟨3666353,3941403⟩,
  ⟨3666309,3941363⟩,
  ⟨3666266,3941324⟩,
  ⟨3666222,3941284⟩,
  ⟨3666179,3941244⟩,
  ⟨3666135,3941204⟩,
  ⟨3666092,3941165⟩,
  ⟨3666048,3941125⟩,
  ⟨3666005,3941085⟩,
  ⟨3665961,3941045⟩,
  ⟨3665918,3941006⟩,
  ⟨3665874,3940966⟩,
  ⟨3665831,3940926⟩,
  ⟨3665787,3940886⟩,
  ⟨3665744,3940847⟩,
  ⟨3665700,3940807⟩,
  ⟨3665657,3940767⟩,
  ⟨3665613,3940728⟩,
  ⟨3665570,3940688⟩,
  ⟨3665526,3940648⟩,
  ⟨3665483,3940608⟩,
  ⟨3665440,3940569⟩,
  ⟨3665396,3940529⟩,
  ⟨3665353,3940489⟩,
  ⟨3665309,3940450⟩,
  ⟨3665266,3940410⟩,
  ⟨3665222,3940370⟩,
  ⟨3665179,3940331⟩,
  ⟨3665135,3940291⟩,
  ⟨3665092,3940251⟩,
  ⟨3665048,3940212⟩,
  ⟨3665005,3940172⟩
]

theorem screenB592400Block12064_12096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12064 screenB592400Boundary12096 screenB592400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12064 screenB592400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12096_12128 : List CellEndpoint := [
  ⟨3664962,3940132⟩,
  ⟨3664918,3940093⟩,
  ⟨3664875,3940053⟩,
  ⟨3664831,3940013⟩,
  ⟨3664788,3939974⟩,
  ⟨3664744,3939934⟩,
  ⟨3664701,3939894⟩,
  ⟨3664658,3939855⟩,
  ⟨3664614,3939815⟩,
  ⟨3664571,3939775⟩,
  ⟨3664527,3939736⟩,
  ⟨3664484,3939696⟩,
  ⟨3664440,3939657⟩,
  ⟨3664397,3939617⟩,
  ⟨3664354,3939577⟩,
  ⟨3664310,3939538⟩,
  ⟨3664267,3939498⟩,
  ⟨3664224,3939458⟩,
  ⟨3664180,3939419⟩,
  ⟨3664137,3939379⟩,
  ⟨3664093,3939340⟩,
  ⟨3664050,3939300⟩,
  ⟨3664007,3939260⟩,
  ⟨3663963,3939221⟩,
  ⟨3663920,3939181⟩,
  ⟨3663876,3939142⟩,
  ⟨3663833,3939102⟩,
  ⟨3663790,3939062⟩,
  ⟨3663746,3939023⟩,
  ⟨3663703,3938983⟩,
  ⟨3663660,3938944⟩,
  ⟨3663616,3938904⟩
]

theorem screenB592400Block12096_12128 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12096 screenB592400Boundary12128 screenB592400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12096 screenB592400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12128_12160 : List CellEndpoint := [
  ⟨3663573,3938865⟩,
  ⟨3663530,3938825⟩,
  ⟨3663486,3938785⟩,
  ⟨3663443,3938746⟩,
  ⟨3663400,3938706⟩,
  ⟨3663356,3938667⟩,
  ⟨3663313,3938627⟩,
  ⟨3663270,3938588⟩,
  ⟨3663226,3938548⟩,
  ⟨3663183,3938508⟩,
  ⟨3663140,3938469⟩,
  ⟨3663096,3938429⟩,
  ⟨3663053,3938390⟩,
  ⟨3663010,3938350⟩,
  ⟨3662966,3938311⟩,
  ⟨3662923,3938271⟩,
  ⟨3662880,3938232⟩,
  ⟨3662837,3938192⟩,
  ⟨3662793,3938153⟩,
  ⟨3662750,3938113⟩,
  ⟨3662707,3938074⟩,
  ⟨3662663,3938034⟩,
  ⟨3662620,3937995⟩,
  ⟨3662577,3937955⟩,
  ⟨3662534,3937916⟩,
  ⟨3662490,3937876⟩,
  ⟨3662447,3937837⟩,
  ⟨3662404,3937797⟩,
  ⟨3662361,3937758⟩,
  ⟨3662317,3937718⟩,
  ⟨3662274,3937679⟩,
  ⟨3662231,3937639⟩
]

theorem screenB592400Block12128_12160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12128 screenB592400Boundary12160 screenB592400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12128 screenB592400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12160_12192 : List CellEndpoint := [
  ⟨3662188,3937600⟩,
  ⟨3662144,3937560⟩,
  ⟨3662101,3937521⟩,
  ⟨3662058,3937481⟩,
  ⟨3662015,3937442⟩,
  ⟨3661971,3937402⟩,
  ⟨3661928,3937363⟩,
  ⟨3661885,3937323⟩,
  ⟨3661842,3937284⟩,
  ⟨3661798,3937245⟩,
  ⟨3661755,3937205⟩,
  ⟨3661712,3937166⟩,
  ⟨3661669,3937126⟩,
  ⟨3661626,3937087⟩,
  ⟨3661582,3937047⟩,
  ⟨3661539,3937008⟩,
  ⟨3661496,3936968⟩,
  ⟨3661453,3936929⟩,
  ⟨3661410,3936890⟩,
  ⟨3661366,3936850⟩,
  ⟨3661323,3936811⟩,
  ⟨3661280,3936771⟩,
  ⟨3661237,3936732⟩,
  ⟨3661194,3936692⟩,
  ⟨3661150,3936653⟩,
  ⟨3661107,3936614⟩,
  ⟨3661064,3936574⟩,
  ⟨3661021,3936535⟩,
  ⟨3660978,3936495⟩,
  ⟨3660935,3936456⟩,
  ⟨3660891,3936417⟩,
  ⟨3660848,3936377⟩
]

theorem screenB592400Block12160_12192 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12160 screenB592400Boundary12192 screenB592400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12160 screenB592400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12192_12224 : List CellEndpoint := [
  ⟨3660805,3936338⟩,
  ⟨3660762,3936298⟩,
  ⟨3660719,3936259⟩,
  ⟨3660676,3936220⟩,
  ⟨3660632,3936180⟩,
  ⟨3660589,3936141⟩,
  ⟨3660546,3936102⟩,
  ⟨3660503,3936062⟩,
  ⟨3660460,3936023⟩,
  ⟨3660417,3935984⟩,
  ⟨3660374,3935944⟩,
  ⟨3660331,3935905⟩,
  ⟨3660287,3935865⟩,
  ⟨3660244,3935826⟩,
  ⟨3660201,3935787⟩,
  ⟨3660158,3935747⟩,
  ⟨3660115,3935708⟩,
  ⟨3660072,3935669⟩,
  ⟨3660029,3935629⟩,
  ⟨3659986,3935590⟩,
  ⟨3659942,3935551⟩,
  ⟨3659899,3935511⟩,
  ⟨3659856,3935472⟩,
  ⟨3659813,3935433⟩,
  ⟨3659770,3935393⟩,
  ⟨3659727,3935354⟩,
  ⟨3659684,3935315⟩,
  ⟨3659641,3935275⟩,
  ⟨3659598,3935236⟩,
  ⟨3659555,3935197⟩,
  ⟨3659512,3935158⟩,
  ⟨3659468,3935118⟩
]

theorem screenB592400Block12192_12224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12192 screenB592400Boundary12224 screenB592400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12192 screenB592400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12224_12256 : List CellEndpoint := [
  ⟨3659425,3935079⟩,
  ⟨3659382,3935040⟩,
  ⟨3659339,3935000⟩,
  ⟨3659296,3934961⟩,
  ⟨3659253,3934922⟩,
  ⟨3659210,3934883⟩,
  ⟨3659167,3934843⟩,
  ⟨3659124,3934804⟩,
  ⟨3659081,3934765⟩,
  ⟨3659038,3934725⟩,
  ⟨3658995,3934686⟩,
  ⟨3658952,3934647⟩,
  ⟨3658909,3934608⟩,
  ⟨3658866,3934568⟩,
  ⟨3658823,3934529⟩,
  ⟨3658780,3934490⟩,
  ⟨3658737,3934451⟩,
  ⟨3658693,3934411⟩,
  ⟨3658650,3934372⟩,
  ⟨3658607,3934333⟩,
  ⟨3658564,3934294⟩,
  ⟨3658521,3934254⟩,
  ⟨3658478,3934215⟩,
  ⟨3658435,3934176⟩,
  ⟨3658392,3934137⟩,
  ⟨3658349,3934098⟩,
  ⟨3658306,3934058⟩,
  ⟨3658263,3934019⟩,
  ⟨3658220,3933980⟩,
  ⟨3658177,3933941⟩,
  ⟨3658134,3933901⟩,
  ⟨3658091,3933862⟩
]

theorem screenB592400Block12224_12256 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12224 screenB592400Boundary12256 screenB592400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12224 screenB592400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows12256_12288 : List CellEndpoint := [
  ⟨3658048,3933823⟩,
  ⟨3658005,3933784⟩,
  ⟨3657962,3933745⟩,
  ⟨3657919,3933705⟩,
  ⟨3657876,3933666⟩,
  ⟨3657833,3933627⟩,
  ⟨3657791,3933588⟩,
  ⟨3657748,3933549⟩,
  ⟨3657705,3933509⟩,
  ⟨3657662,3933470⟩,
  ⟨3657619,3933431⟩,
  ⟨3657576,3933392⟩,
  ⟨3657533,3933353⟩,
  ⟨3657490,3933314⟩,
  ⟨3657447,3933274⟩,
  ⟨3657404,3933235⟩,
  ⟨3657361,3933196⟩,
  ⟨3657318,3933157⟩,
  ⟨3657275,3933118⟩,
  ⟨3657232,3933079⟩,
  ⟨3657189,3933040⟩,
  ⟨3657146,3933000⟩,
  ⟨3657103,3932961⟩,
  ⟨3657060,3932922⟩,
  ⟨3657018,3932883⟩,
  ⟨3656975,3932844⟩,
  ⟨3656932,3932805⟩,
  ⟨3656889,3932766⟩,
  ⟨3656846,3932726⟩,
  ⟨3656803,3932687⟩,
  ⟨3656760,3932648⟩,
  ⟨3656717,3932609⟩
]

theorem screenB592400Block12256_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12256 screenB592400Boundary12288 screenB592400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 12256 screenB592400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows11264_11328 : List CellEndpoint := screenB592400Rows11264_11296++screenB592400Rows11296_11328
theorem screenB592400Block11264_11328 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary11328 screenB592400Rows11264_11328 :=
  screenB592400Block11264_11296.append screenB592400Block11296_11328

def screenB592400Rows11328_11392 : List CellEndpoint := screenB592400Rows11328_11360++screenB592400Rows11360_11392
theorem screenB592400Block11328_11392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11328 screenB592400Boundary11392 screenB592400Rows11328_11392 :=
  screenB592400Block11328_11360.append screenB592400Block11360_11392

def screenB592400Rows11264_11392 : List CellEndpoint := screenB592400Rows11264_11328++screenB592400Rows11328_11392
theorem screenB592400Block11264_11392 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary11392 screenB592400Rows11264_11392 :=
  screenB592400Block11264_11328.append screenB592400Block11328_11392

def screenB592400Rows11392_11456 : List CellEndpoint := screenB592400Rows11392_11424++screenB592400Rows11424_11456
theorem screenB592400Block11392_11456 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11392 screenB592400Boundary11456 screenB592400Rows11392_11456 :=
  screenB592400Block11392_11424.append screenB592400Block11424_11456

def screenB592400Rows11456_11520 : List CellEndpoint := screenB592400Rows11456_11488++screenB592400Rows11488_11520
theorem screenB592400Block11456_11520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11456 screenB592400Boundary11520 screenB592400Rows11456_11520 :=
  screenB592400Block11456_11488.append screenB592400Block11488_11520

def screenB592400Rows11392_11520 : List CellEndpoint := screenB592400Rows11392_11456++screenB592400Rows11456_11520
theorem screenB592400Block11392_11520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11392 screenB592400Boundary11520 screenB592400Rows11392_11520 :=
  screenB592400Block11392_11456.append screenB592400Block11456_11520

def screenB592400Rows11264_11520 : List CellEndpoint := screenB592400Rows11264_11392++screenB592400Rows11392_11520
theorem screenB592400Block11264_11520 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary11520 screenB592400Rows11264_11520 :=
  screenB592400Block11264_11392.append screenB592400Block11392_11520

def screenB592400Rows11520_11584 : List CellEndpoint := screenB592400Rows11520_11552++screenB592400Rows11552_11584
theorem screenB592400Block11520_11584 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11520 screenB592400Boundary11584 screenB592400Rows11520_11584 :=
  screenB592400Block11520_11552.append screenB592400Block11552_11584

def screenB592400Rows11584_11648 : List CellEndpoint := screenB592400Rows11584_11616++screenB592400Rows11616_11648
theorem screenB592400Block11584_11648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11584 screenB592400Boundary11648 screenB592400Rows11584_11648 :=
  screenB592400Block11584_11616.append screenB592400Block11616_11648

def screenB592400Rows11520_11648 : List CellEndpoint := screenB592400Rows11520_11584++screenB592400Rows11584_11648
theorem screenB592400Block11520_11648 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11520 screenB592400Boundary11648 screenB592400Rows11520_11648 :=
  screenB592400Block11520_11584.append screenB592400Block11584_11648

def screenB592400Rows11648_11712 : List CellEndpoint := screenB592400Rows11648_11680++screenB592400Rows11680_11712
theorem screenB592400Block11648_11712 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11648 screenB592400Boundary11712 screenB592400Rows11648_11712 :=
  screenB592400Block11648_11680.append screenB592400Block11680_11712

def screenB592400Rows11712_11776 : List CellEndpoint := screenB592400Rows11712_11744++screenB592400Rows11744_11776
theorem screenB592400Block11712_11776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11712 screenB592400Boundary11776 screenB592400Rows11712_11776 :=
  screenB592400Block11712_11744.append screenB592400Block11744_11776

def screenB592400Rows11648_11776 : List CellEndpoint := screenB592400Rows11648_11712++screenB592400Rows11712_11776
theorem screenB592400Block11648_11776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11648 screenB592400Boundary11776 screenB592400Rows11648_11776 :=
  screenB592400Block11648_11712.append screenB592400Block11712_11776

def screenB592400Rows11520_11776 : List CellEndpoint := screenB592400Rows11520_11648++screenB592400Rows11648_11776
theorem screenB592400Block11520_11776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11520 screenB592400Boundary11776 screenB592400Rows11520_11776 :=
  screenB592400Block11520_11648.append screenB592400Block11648_11776

def screenB592400Rows11264_11776 : List CellEndpoint := screenB592400Rows11264_11520++screenB592400Rows11520_11776
theorem screenB592400Block11264_11776 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary11776 screenB592400Rows11264_11776 :=
  screenB592400Block11264_11520.append screenB592400Block11520_11776

def screenB592400Rows11776_11840 : List CellEndpoint := screenB592400Rows11776_11808++screenB592400Rows11808_11840
theorem screenB592400Block11776_11840 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11776 screenB592400Boundary11840 screenB592400Rows11776_11840 :=
  screenB592400Block11776_11808.append screenB592400Block11808_11840

def screenB592400Rows11840_11904 : List CellEndpoint := screenB592400Rows11840_11872++screenB592400Rows11872_11904
theorem screenB592400Block11840_11904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11840 screenB592400Boundary11904 screenB592400Rows11840_11904 :=
  screenB592400Block11840_11872.append screenB592400Block11872_11904

def screenB592400Rows11776_11904 : List CellEndpoint := screenB592400Rows11776_11840++screenB592400Rows11840_11904
theorem screenB592400Block11776_11904 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11776 screenB592400Boundary11904 screenB592400Rows11776_11904 :=
  screenB592400Block11776_11840.append screenB592400Block11840_11904

def screenB592400Rows11904_11968 : List CellEndpoint := screenB592400Rows11904_11936++screenB592400Rows11936_11968
theorem screenB592400Block11904_11968 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11904 screenB592400Boundary11968 screenB592400Rows11904_11968 :=
  screenB592400Block11904_11936.append screenB592400Block11936_11968

def screenB592400Rows11968_12032 : List CellEndpoint := screenB592400Rows11968_12000++screenB592400Rows12000_12032
theorem screenB592400Block11968_12032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11968 screenB592400Boundary12032 screenB592400Rows11968_12032 :=
  screenB592400Block11968_12000.append screenB592400Block12000_12032

def screenB592400Rows11904_12032 : List CellEndpoint := screenB592400Rows11904_11968++screenB592400Rows11968_12032
theorem screenB592400Block11904_12032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11904 screenB592400Boundary12032 screenB592400Rows11904_12032 :=
  screenB592400Block11904_11968.append screenB592400Block11968_12032

def screenB592400Rows11776_12032 : List CellEndpoint := screenB592400Rows11776_11904++screenB592400Rows11904_12032
theorem screenB592400Block11776_12032 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11776 screenB592400Boundary12032 screenB592400Rows11776_12032 :=
  screenB592400Block11776_11904.append screenB592400Block11904_12032

def screenB592400Rows12032_12096 : List CellEndpoint := screenB592400Rows12032_12064++screenB592400Rows12064_12096
theorem screenB592400Block12032_12096 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12032 screenB592400Boundary12096 screenB592400Rows12032_12096 :=
  screenB592400Block12032_12064.append screenB592400Block12064_12096

def screenB592400Rows12096_12160 : List CellEndpoint := screenB592400Rows12096_12128++screenB592400Rows12128_12160
theorem screenB592400Block12096_12160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12096 screenB592400Boundary12160 screenB592400Rows12096_12160 :=
  screenB592400Block12096_12128.append screenB592400Block12128_12160

def screenB592400Rows12032_12160 : List CellEndpoint := screenB592400Rows12032_12096++screenB592400Rows12096_12160
theorem screenB592400Block12032_12160 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12032 screenB592400Boundary12160 screenB592400Rows12032_12160 :=
  screenB592400Block12032_12096.append screenB592400Block12096_12160

def screenB592400Rows12160_12224 : List CellEndpoint := screenB592400Rows12160_12192++screenB592400Rows12192_12224
theorem screenB592400Block12160_12224 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12160 screenB592400Boundary12224 screenB592400Rows12160_12224 :=
  screenB592400Block12160_12192.append screenB592400Block12192_12224

def screenB592400Rows12224_12288 : List CellEndpoint := screenB592400Rows12224_12256++screenB592400Rows12256_12288
theorem screenB592400Block12224_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12224 screenB592400Boundary12288 screenB592400Rows12224_12288 :=
  screenB592400Block12224_12256.append screenB592400Block12256_12288

def screenB592400Rows12160_12288 : List CellEndpoint := screenB592400Rows12160_12224++screenB592400Rows12224_12288
theorem screenB592400Block12160_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12160 screenB592400Boundary12288 screenB592400Rows12160_12288 :=
  screenB592400Block12160_12224.append screenB592400Block12224_12288

def screenB592400Rows12032_12288 : List CellEndpoint := screenB592400Rows12032_12160++screenB592400Rows12160_12288
theorem screenB592400Block12032_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary12032 screenB592400Boundary12288 screenB592400Rows12032_12288 :=
  screenB592400Block12032_12160.append screenB592400Block12160_12288

def screenB592400Rows11776_12288 : List CellEndpoint := screenB592400Rows11776_12032++screenB592400Rows12032_12288
theorem screenB592400Block11776_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11776 screenB592400Boundary12288 screenB592400Rows11776_12288 :=
  screenB592400Block11776_12032.append screenB592400Block12032_12288

def screenB592400Rows11264_12288 : List CellEndpoint := screenB592400Rows11264_11776++screenB592400Rows11776_12288
theorem screenB592400Block11264_12288 : GridCertificateBlock screenB592400Parameters screenB592400Boundary11264 screenB592400Boundary12288 screenB592400Rows11264_12288 :=
  screenB592400Block11264_11776.append screenB592400Block11776_12288

end V8.RealModel.ScreenGrid
