import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows12288_12320 : List CellEndpoint := [
  ⟨3646688,3923472⟩,
  ⟨3646645,3923433⟩,
  ⟨3646602,3923394⟩,
  ⟨3646558,3923355⟩,
  ⟨3646515,3923315⟩,
  ⟨3646472,3923276⟩,
  ⟨3646429,3923237⟩,
  ⟨3646386,3923198⟩,
  ⟨3646343,3923159⟩,
  ⟨3646300,3923120⟩,
  ⟨3646257,3923080⟩,
  ⟨3646214,3923041⟩,
  ⟨3646171,3923002⟩,
  ⟨3646128,3922963⟩,
  ⟨3646085,3922924⟩,
  ⟨3646042,3922885⟩,
  ⟨3645999,3922845⟩,
  ⟨3645956,3922806⟩,
  ⟨3645913,3922767⟩,
  ⟨3645870,3922728⟩,
  ⟨3645827,3922689⟩,
  ⟨3645784,3922650⟩,
  ⟨3645741,3922611⟩,
  ⟨3645698,3922572⟩,
  ⟨3645655,3922532⟩,
  ⟨3645612,3922493⟩,
  ⟨3645569,3922454⟩,
  ⟨3645526,3922415⟩,
  ⟨3645483,3922376⟩,
  ⟨3645440,3922337⟩,
  ⟨3645397,3922298⟩,
  ⟨3645354,3922259⟩
]

theorem screenB570600Block12288_12320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary12320 screenB570600Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12288 screenB570600Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12320_12352 : List CellEndpoint := [
  ⟨3645311,3922219⟩,
  ⟨3645268,3922180⟩,
  ⟨3645225,3922141⟩,
  ⟨3645182,3922102⟩,
  ⟨3645139,3922063⟩,
  ⟨3645096,3922024⟩,
  ⟨3645053,3921985⟩,
  ⟨3645010,3921946⟩,
  ⟨3644967,3921907⟩,
  ⟨3644924,3921868⟩,
  ⟨3644881,3921829⟩,
  ⟨3644839,3921790⟩,
  ⟨3644796,3921750⟩,
  ⟨3644753,3921711⟩,
  ⟨3644710,3921672⟩,
  ⟨3644667,3921633⟩,
  ⟨3644624,3921594⟩,
  ⟨3644581,3921555⟩,
  ⟨3644538,3921516⟩,
  ⟨3644495,3921477⟩,
  ⟨3644452,3921438⟩,
  ⟨3644409,3921399⟩,
  ⟨3644366,3921360⟩,
  ⟨3644323,3921321⟩,
  ⟨3644280,3921282⟩,
  ⟨3644238,3921243⟩,
  ⟨3644195,3921204⟩,
  ⟨3644152,3921165⟩,
  ⟨3644109,3921126⟩,
  ⟨3644066,3921087⟩,
  ⟨3644023,3921048⟩,
  ⟨3643980,3921009⟩
]

theorem screenB570600Block12320_12352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12320 screenB570600Boundary12352 screenB570600Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12320 screenB570600Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12352_12384 : List CellEndpoint := [
  ⟨3643937,3920970⟩,
  ⟨3643894,3920931⟩,
  ⟨3643852,3920892⟩,
  ⟨3643809,3920853⟩,
  ⟨3643766,3920814⟩,
  ⟨3643723,3920775⟩,
  ⟨3643680,3920736⟩,
  ⟨3643637,3920697⟩,
  ⟨3643594,3920658⟩,
  ⟨3643552,3920619⟩,
  ⟨3643509,3920580⟩,
  ⟨3643466,3920541⟩,
  ⟨3643423,3920502⟩,
  ⟨3643380,3920463⟩,
  ⟨3643337,3920424⟩,
  ⟨3643294,3920385⟩,
  ⟨3643252,3920346⟩,
  ⟨3643209,3920307⟩,
  ⟨3643166,3920268⟩,
  ⟨3643123,3920229⟩,
  ⟨3643080,3920190⟩,
  ⟨3643037,3920151⟩,
  ⟨3642995,3920112⟩,
  ⟨3642952,3920073⟩,
  ⟨3642909,3920034⟩,
  ⟨3642866,3919995⟩,
  ⟨3642823,3919956⟩,
  ⟨3642781,3919917⟩,
  ⟨3642738,3919878⟩,
  ⟨3642695,3919839⟩,
  ⟨3642652,3919800⟩,
  ⟨3642609,3919762⟩
]

theorem screenB570600Block12352_12384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12352 screenB570600Boundary12384 screenB570600Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12352 screenB570600Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12384_12416 : List CellEndpoint := [
  ⟨3642567,3919723⟩,
  ⟨3642524,3919684⟩,
  ⟨3642481,3919645⟩,
  ⟨3642438,3919606⟩,
  ⟨3642395,3919567⟩,
  ⟨3642353,3919528⟩,
  ⟨3642310,3919489⟩,
  ⟨3642267,3919450⟩,
  ⟨3642224,3919411⟩,
  ⟨3642182,3919372⟩,
  ⟨3642139,3919334⟩,
  ⟨3642096,3919295⟩,
  ⟨3642053,3919256⟩,
  ⟨3642011,3919217⟩,
  ⟨3641968,3919178⟩,
  ⟨3641925,3919139⟩,
  ⟨3641882,3919100⟩,
  ⟨3641839,3919061⟩,
  ⟨3641797,3919022⟩,
  ⟨3641754,3918984⟩,
  ⟨3641711,3918945⟩,
  ⟨3641669,3918906⟩,
  ⟨3641626,3918867⟩,
  ⟨3641583,3918828⟩,
  ⟨3641540,3918789⟩,
  ⟨3641498,3918750⟩,
  ⟨3641455,3918712⟩,
  ⟨3641412,3918673⟩,
  ⟨3641369,3918634⟩,
  ⟨3641327,3918595⟩,
  ⟨3641284,3918556⟩,
  ⟨3641241,3918517⟩
]

theorem screenB570600Block12384_12416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12384 screenB570600Boundary12416 screenB570600Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12384 screenB570600Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12416_12448 : List CellEndpoint := [
  ⟨3641199,3918479⟩,
  ⟨3641156,3918440⟩,
  ⟨3641113,3918401⟩,
  ⟨3641071,3918362⟩,
  ⟨3641028,3918323⟩,
  ⟨3640985,3918284⟩,
  ⟨3640942,3918246⟩,
  ⟨3640900,3918207⟩,
  ⟨3640857,3918168⟩,
  ⟨3640814,3918129⟩,
  ⟨3640772,3918090⟩,
  ⟨3640729,3918051⟩,
  ⟨3640686,3918013⟩,
  ⟨3640644,3917974⟩,
  ⟨3640601,3917935⟩,
  ⟨3640558,3917896⟩,
  ⟨3640516,3917858⟩,
  ⟨3640473,3917819⟩,
  ⟨3640430,3917780⟩,
  ⟨3640388,3917741⟩,
  ⟨3640345,3917702⟩,
  ⟨3640302,3917664⟩,
  ⟨3640260,3917625⟩,
  ⟨3640217,3917586⟩,
  ⟨3640174,3917547⟩,
  ⟨3640132,3917509⟩,
  ⟨3640089,3917470⟩,
  ⟨3640046,3917431⟩,
  ⟨3640004,3917392⟩,
  ⟨3639961,3917353⟩,
  ⟨3639919,3917315⟩,
  ⟨3639876,3917276⟩
]

theorem screenB570600Block12416_12448 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12416 screenB570600Boundary12448 screenB570600Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12416 screenB570600Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12448_12480 : List CellEndpoint := [
  ⟨3639833,3917237⟩,
  ⟨3639791,3917198⟩,
  ⟨3639748,3917160⟩,
  ⟨3639705,3917121⟩,
  ⟨3639663,3917082⟩,
  ⟨3639620,3917044⟩,
  ⟨3639578,3917005⟩,
  ⟨3639535,3916966⟩,
  ⟨3639492,3916927⟩,
  ⟨3639450,3916889⟩,
  ⟨3639407,3916850⟩,
  ⟨3639365,3916811⟩,
  ⟨3639322,3916772⟩,
  ⟨3639279,3916734⟩,
  ⟨3639237,3916695⟩,
  ⟨3639194,3916656⟩,
  ⟨3639152,3916618⟩,
  ⟨3639109,3916579⟩,
  ⟨3639067,3916540⟩,
  ⟨3639024,3916502⟩,
  ⟨3638981,3916463⟩,
  ⟨3638939,3916424⟩,
  ⟨3638896,3916385⟩,
  ⟨3638854,3916347⟩,
  ⟨3638811,3916308⟩,
  ⟨3638769,3916269⟩,
  ⟨3638726,3916231⟩,
  ⟨3638684,3916192⟩,
  ⟨3638641,3916153⟩,
  ⟨3638598,3916115⟩,
  ⟨3638556,3916076⟩,
  ⟨3638513,3916037⟩
]

theorem screenB570600Block12448_12480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12448 screenB570600Boundary12480 screenB570600Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12448 screenB570600Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12480_12512 : List CellEndpoint := [
  ⟨3638471,3915999⟩,
  ⟨3638428,3915960⟩,
  ⟨3638386,3915921⟩,
  ⟨3638343,3915883⟩,
  ⟨3638301,3915844⟩,
  ⟨3638258,3915806⟩,
  ⟨3638216,3915767⟩,
  ⟨3638173,3915728⟩,
  ⟨3638131,3915690⟩,
  ⟨3638088,3915651⟩,
  ⟨3638046,3915612⟩,
  ⟨3638003,3915574⟩,
  ⟨3637961,3915535⟩,
  ⟨3637918,3915496⟩,
  ⟨3637876,3915458⟩,
  ⟨3637833,3915419⟩,
  ⟨3637791,3915381⟩,
  ⟨3637748,3915342⟩,
  ⟨3637706,3915303⟩,
  ⟨3637663,3915265⟩,
  ⟨3637621,3915226⟩,
  ⟨3637578,3915188⟩,
  ⟨3637536,3915149⟩,
  ⟨3637493,3915110⟩,
  ⟨3637451,3915072⟩,
  ⟨3637408,3915033⟩,
  ⟨3637366,3914995⟩,
  ⟨3637323,3914956⟩,
  ⟨3637281,3914917⟩,
  ⟨3637238,3914879⟩,
  ⟨3637196,3914840⟩,
  ⟨3637154,3914802⟩
]

theorem screenB570600Block12480_12512 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12480 screenB570600Boundary12512 screenB570600Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12480 screenB570600Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12512_12544 : List CellEndpoint := [
  ⟨3637111,3914763⟩,
  ⟨3637069,3914725⟩,
  ⟨3637026,3914686⟩,
  ⟨3636984,3914647⟩,
  ⟨3636941,3914609⟩,
  ⟨3636899,3914570⟩,
  ⟨3636856,3914532⟩,
  ⟨3636814,3914493⟩,
  ⟨3636772,3914455⟩,
  ⟨3636729,3914416⟩,
  ⟨3636687,3914378⟩,
  ⟨3636644,3914339⟩,
  ⟨3636602,3914301⟩,
  ⟨3636560,3914262⟩,
  ⟨3636517,3914223⟩,
  ⟨3636475,3914185⟩,
  ⟨3636432,3914146⟩,
  ⟨3636390,3914108⟩,
  ⟨3636347,3914069⟩,
  ⟨3636305,3914031⟩,
  ⟨3636263,3913992⟩,
  ⟨3636220,3913954⟩,
  ⟨3636178,3913915⟩,
  ⟨3636136,3913877⟩,
  ⟨3636093,3913838⟩,
  ⟨3636051,3913800⟩,
  ⟨3636008,3913761⟩,
  ⟨3635966,3913723⟩,
  ⟨3635924,3913684⟩,
  ⟨3635881,3913646⟩,
  ⟨3635839,3913607⟩,
  ⟨3635797,3913569⟩
]

theorem screenB570600Block12512_12544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12512 screenB570600Boundary12544 screenB570600Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12512 screenB570600Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12544_12576 : List CellEndpoint := [
  ⟨3635754,3913530⟩,
  ⟨3635712,3913492⟩,
  ⟨3635669,3913453⟩,
  ⟨3635627,3913415⟩,
  ⟨3635585,3913376⟩,
  ⟨3635542,3913338⟩,
  ⟨3635500,3913300⟩,
  ⟨3635458,3913261⟩,
  ⟨3635415,3913223⟩,
  ⟨3635373,3913184⟩,
  ⟨3635331,3913146⟩,
  ⟨3635288,3913107⟩,
  ⟨3635246,3913069⟩,
  ⟨3635204,3913030⟩,
  ⟨3635161,3912992⟩,
  ⟨3635119,3912953⟩,
  ⟨3635077,3912915⟩,
  ⟨3635034,3912877⟩,
  ⟨3634992,3912838⟩,
  ⟨3634950,3912800⟩,
  ⟨3634907,3912761⟩,
  ⟨3634865,3912723⟩,
  ⟨3634823,3912684⟩,
  ⟨3634781,3912646⟩,
  ⟨3634738,3912608⟩,
  ⟨3634696,3912569⟩,
  ⟨3634654,3912531⟩,
  ⟨3634611,3912492⟩,
  ⟨3634569,3912454⟩,
  ⟨3634527,3912416⟩,
  ⟨3634484,3912377⟩,
  ⟨3634442,3912339⟩
]

theorem screenB570600Block12544_12576 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12544 screenB570600Boundary12576 screenB570600Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12544 screenB570600Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12576_12608 : List CellEndpoint := [
  ⟨3634400,3912300⟩,
  ⟨3634358,3912262⟩,
  ⟨3634315,3912224⟩,
  ⟨3634273,3912185⟩,
  ⟨3634231,3912147⟩,
  ⟨3634189,3912108⟩,
  ⟨3634146,3912070⟩,
  ⟨3634104,3912032⟩,
  ⟨3634062,3911993⟩,
  ⟨3634020,3911955⟩,
  ⟨3633977,3911917⟩,
  ⟨3633935,3911878⟩,
  ⟨3633893,3911840⟩,
  ⟨3633851,3911801⟩,
  ⟨3633808,3911763⟩,
  ⟨3633766,3911725⟩,
  ⟨3633724,3911686⟩,
  ⟨3633682,3911648⟩,
  ⟨3633639,3911610⟩,
  ⟨3633597,3911571⟩,
  ⟨3633555,3911533⟩,
  ⟨3633513,3911495⟩,
  ⟨3633470,3911456⟩,
  ⟨3633428,3911418⟩,
  ⟨3633386,3911380⟩,
  ⟨3633344,3911341⟩,
  ⟨3633302,3911303⟩,
  ⟨3633259,3911265⟩,
  ⟨3633217,3911226⟩,
  ⟨3633175,3911188⟩,
  ⟨3633133,3911150⟩,
  ⟨3633091,3911111⟩
]

theorem screenB570600Block12576_12608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12576 screenB570600Boundary12608 screenB570600Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12576 screenB570600Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12608_12640 : List CellEndpoint := [
  ⟨3633048,3911073⟩,
  ⟨3633006,3911035⟩,
  ⟨3632964,3910996⟩,
  ⟨3632922,3910958⟩,
  ⟨3632880,3910920⟩,
  ⟨3632838,3910882⟩,
  ⟨3632795,3910843⟩,
  ⟨3632753,3910805⟩,
  ⟨3632711,3910767⟩,
  ⟨3632669,3910728⟩,
  ⟨3632627,3910690⟩,
  ⟨3632585,3910652⟩,
  ⟨3632542,3910614⟩,
  ⟨3632500,3910575⟩,
  ⟨3632458,3910537⟩,
  ⟨3632416,3910499⟩,
  ⟨3632374,3910461⟩,
  ⟨3632332,3910422⟩,
  ⟨3632289,3910384⟩,
  ⟨3632247,3910346⟩,
  ⟨3632205,3910307⟩,
  ⟨3632163,3910269⟩,
  ⟨3632121,3910231⟩,
  ⟨3632079,3910193⟩,
  ⟨3632037,3910154⟩,
  ⟨3631995,3910116⟩,
  ⟨3631952,3910078⟩,
  ⟨3631910,3910040⟩,
  ⟨3631868,3910002⟩,
  ⟨3631826,3909963⟩,
  ⟨3631784,3909925⟩,
  ⟨3631742,3909887⟩
]

theorem screenB570600Block12608_12640 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12608 screenB570600Boundary12640 screenB570600Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12608 screenB570600Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12640_12672 : List CellEndpoint := [
  ⟨3631700,3909849⟩,
  ⟨3631658,3909810⟩,
  ⟨3631616,3909772⟩,
  ⟨3631573,3909734⟩,
  ⟨3631531,3909696⟩,
  ⟨3631489,3909658⟩,
  ⟨3631447,3909619⟩,
  ⟨3631405,3909581⟩,
  ⟨3631363,3909543⟩,
  ⟨3631321,3909505⟩,
  ⟨3631279,3909467⟩,
  ⟨3631237,3909428⟩,
  ⟨3631195,3909390⟩,
  ⟨3631153,3909352⟩,
  ⟨3631110,3909314⟩,
  ⟨3631068,3909276⟩,
  ⟨3631026,3909237⟩,
  ⟨3630984,3909199⟩,
  ⟨3630942,3909161⟩,
  ⟨3630900,3909123⟩,
  ⟨3630858,3909085⟩,
  ⟨3630816,3909047⟩,
  ⟨3630774,3909008⟩,
  ⟨3630732,3908970⟩,
  ⟨3630690,3908932⟩,
  ⟨3630648,3908894⟩,
  ⟨3630606,3908856⟩,
  ⟨3630564,3908818⟩,
  ⟨3630522,3908779⟩,
  ⟨3630480,3908741⟩,
  ⟨3630438,3908703⟩,
  ⟨3630396,3908665⟩
]

theorem screenB570600Block12640_12672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12640 screenB570600Boundary12672 screenB570600Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12640 screenB570600Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12672_12704 : List CellEndpoint := [
  ⟨3630354,3908627⟩,
  ⟨3630312,3908589⟩,
  ⟨3630270,3908551⟩,
  ⟨3630228,3908513⟩,
  ⟨3630185,3908474⟩,
  ⟨3630143,3908436⟩,
  ⟨3630101,3908398⟩,
  ⟨3630059,3908360⟩,
  ⟨3630017,3908322⟩,
  ⟨3629975,3908284⟩,
  ⟨3629933,3908246⟩,
  ⟨3629891,3908208⟩,
  ⟨3629849,3908169⟩,
  ⟨3629807,3908131⟩,
  ⟨3629765,3908093⟩,
  ⟨3629724,3908055⟩,
  ⟨3629682,3908017⟩,
  ⟨3629640,3907979⟩,
  ⟨3629598,3907941⟩,
  ⟨3629556,3907903⟩,
  ⟨3629514,3907865⟩,
  ⟨3629472,3907827⟩,
  ⟨3629430,3907789⟩,
  ⟨3629388,3907750⟩,
  ⟨3629346,3907712⟩,
  ⟨3629304,3907674⟩,
  ⟨3629262,3907636⟩,
  ⟨3629220,3907598⟩,
  ⟨3629178,3907560⟩,
  ⟨3629136,3907522⟩,
  ⟨3629094,3907484⟩,
  ⟨3629052,3907446⟩
]

theorem screenB570600Block12672_12704 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12672 screenB570600Boundary12704 screenB570600Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12672 screenB570600Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12704_12736 : List CellEndpoint := [
  ⟨3629010,3907408⟩,
  ⟨3628968,3907370⟩,
  ⟨3628926,3907332⟩,
  ⟨3628884,3907294⟩,
  ⟨3628842,3907256⟩,
  ⟨3628800,3907218⟩,
  ⟨3628759,3907180⟩,
  ⟨3628717,3907142⟩,
  ⟨3628675,3907104⟩,
  ⟨3628633,3907066⟩,
  ⟨3628591,3907028⟩,
  ⟨3628549,3906990⟩,
  ⟨3628507,3906952⟩,
  ⟨3628465,3906913⟩,
  ⟨3628423,3906875⟩,
  ⟨3628381,3906837⟩,
  ⟨3628339,3906799⟩,
  ⟨3628298,3906761⟩,
  ⟨3628256,3906723⟩,
  ⟨3628214,3906685⟩,
  ⟨3628172,3906647⟩,
  ⟨3628130,3906609⟩,
  ⟨3628088,3906571⟩,
  ⟨3628046,3906533⟩,
  ⟨3628004,3906495⟩,
  ⟨3627962,3906457⟩,
  ⟨3627921,3906420⟩,
  ⟨3627879,3906382⟩,
  ⟨3627837,3906344⟩,
  ⟨3627795,3906306⟩,
  ⟨3627753,3906268⟩,
  ⟨3627711,3906230⟩
]

theorem screenB570600Block12704_12736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12704 screenB570600Boundary12736 screenB570600Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12704 screenB570600Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12736_12768 : List CellEndpoint := [
  ⟨3627669,3906192⟩,
  ⟨3627628,3906154⟩,
  ⟨3627586,3906116⟩,
  ⟨3627544,3906078⟩,
  ⟨3627502,3906040⟩,
  ⟨3627460,3906002⟩,
  ⟨3627418,3905964⟩,
  ⟨3627376,3905926⟩,
  ⟨3627335,3905888⟩,
  ⟨3627293,3905850⟩,
  ⟨3627251,3905812⟩,
  ⟨3627209,3905774⟩,
  ⟨3627167,3905736⟩,
  ⟨3627125,3905698⟩,
  ⟨3627084,3905660⟩,
  ⟨3627042,3905622⟩,
  ⟨3627000,3905585⟩,
  ⟨3626958,3905547⟩,
  ⟨3626916,3905509⟩,
  ⟨3626875,3905471⟩,
  ⟨3626833,3905433⟩,
  ⟨3626791,3905395⟩,
  ⟨3626749,3905357⟩,
  ⟨3626707,3905319⟩,
  ⟨3626666,3905281⟩,
  ⟨3626624,3905243⟩,
  ⟨3626582,3905205⟩,
  ⟨3626540,3905168⟩,
  ⟨3626498,3905130⟩,
  ⟨3626457,3905092⟩,
  ⟨3626415,3905054⟩,
  ⟨3626373,3905016⟩
]

theorem screenB570600Block12736_12768 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12736 screenB570600Boundary12768 screenB570600Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12736 screenB570600Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12768_12800 : List CellEndpoint := [
  ⟨3626331,3904978⟩,
  ⟨3626290,3904940⟩,
  ⟨3626248,3904902⟩,
  ⟨3626206,3904864⟩,
  ⟨3626164,3904827⟩,
  ⟨3626123,3904789⟩,
  ⟨3626081,3904751⟩,
  ⟨3626039,3904713⟩,
  ⟨3625997,3904675⟩,
  ⟨3625956,3904637⟩,
  ⟨3625914,3904599⟩,
  ⟨3625872,3904562⟩,
  ⟨3625830,3904524⟩,
  ⟨3625789,3904486⟩,
  ⟨3625747,3904448⟩,
  ⟨3625705,3904410⟩,
  ⟨3625663,3904372⟩,
  ⟨3625622,3904335⟩,
  ⟨3625580,3904297⟩,
  ⟨3625538,3904259⟩,
  ⟨3625496,3904221⟩,
  ⟨3625455,3904183⟩,
  ⟨3625413,3904145⟩,
  ⟨3625371,3904108⟩,
  ⟨3625330,3904070⟩,
  ⟨3625288,3904032⟩,
  ⟨3625246,3903994⟩,
  ⟨3625204,3903956⟩,
  ⟨3625163,3903918⟩,
  ⟨3625121,3903881⟩,
  ⟨3625079,3903843⟩,
  ⟨3625038,3903805⟩
]

theorem screenB570600Block12768_12800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12768 screenB570600Boundary12800 screenB570600Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12768 screenB570600Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12800_12832 : List CellEndpoint := [
  ⟨3624996,3903767⟩,
  ⟨3624954,3903729⟩,
  ⟨3624913,3903692⟩,
  ⟨3624871,3903654⟩,
  ⟨3624829,3903616⟩,
  ⟨3624788,3903578⟩,
  ⟨3624746,3903541⟩,
  ⟨3624704,3903503⟩,
  ⟨3624663,3903465⟩,
  ⟨3624621,3903427⟩,
  ⟨3624579,3903389⟩,
  ⟨3624538,3903352⟩,
  ⟨3624496,3903314⟩,
  ⟨3624454,3903276⟩,
  ⟨3624413,3903238⟩,
  ⟨3624371,3903201⟩,
  ⟨3624329,3903163⟩,
  ⟨3624288,3903125⟩,
  ⟨3624246,3903087⟩,
  ⟨3624204,3903050⟩,
  ⟨3624163,3903012⟩,
  ⟨3624121,3902974⟩,
  ⟨3624079,3902936⟩,
  ⟨3624038,3902899⟩,
  ⟨3623996,3902861⟩,
  ⟨3623954,3902823⟩,
  ⟨3623913,3902785⟩,
  ⟨3623871,3902748⟩,
  ⟨3623830,3902710⟩,
  ⟨3623788,3902672⟩,
  ⟨3623746,3902635⟩,
  ⟨3623705,3902597⟩
]

theorem screenB570600Block12800_12832 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12800 screenB570600Boundary12832 screenB570600Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12800 screenB570600Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12832_12864 : List CellEndpoint := [
  ⟨3623663,3902559⟩,
  ⟨3623622,3902521⟩,
  ⟨3623580,3902484⟩,
  ⟨3623538,3902446⟩,
  ⟨3623497,3902408⟩,
  ⟨3623455,3902371⟩,
  ⟨3623414,3902333⟩,
  ⟨3623372,3902295⟩,
  ⟨3623330,3902258⟩,
  ⟨3623289,3902220⟩,
  ⟨3623247,3902182⟩,
  ⟨3623206,3902144⟩,
  ⟨3623164,3902107⟩,
  ⟨3623122,3902069⟩,
  ⟨3623081,3902031⟩,
  ⟨3623039,3901994⟩,
  ⟨3622998,3901956⟩,
  ⟨3622956,3901918⟩,
  ⟨3622915,3901881⟩,
  ⟨3622873,3901843⟩,
  ⟨3622831,3901805⟩,
  ⟨3622790,3901768⟩,
  ⟨3622748,3901730⟩,
  ⟨3622707,3901692⟩,
  ⟨3622665,3901655⟩,
  ⟨3622624,3901617⟩,
  ⟨3622582,3901579⟩,
  ⟨3622541,3901542⟩,
  ⟨3622499,3901504⟩,
  ⟨3622458,3901467⟩,
  ⟨3622416,3901429⟩,
  ⟨3622374,3901391⟩
]

theorem screenB570600Block12832_12864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12832 screenB570600Boundary12864 screenB570600Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12832 screenB570600Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12864_12896 : List CellEndpoint := [
  ⟨3622333,3901354⟩,
  ⟨3622291,3901316⟩,
  ⟨3622250,3901278⟩,
  ⟨3622208,3901241⟩,
  ⟨3622167,3901203⟩,
  ⟨3622125,3901166⟩,
  ⟨3622084,3901128⟩,
  ⟨3622042,3901090⟩,
  ⟨3622001,3901053⟩,
  ⟨3621959,3901015⟩,
  ⟨3621918,3900977⟩,
  ⟨3621876,3900940⟩,
  ⟨3621835,3900902⟩,
  ⟨3621793,3900865⟩,
  ⟨3621752,3900827⟩,
  ⟨3621710,3900789⟩,
  ⟨3621669,3900752⟩,
  ⟨3621627,3900714⟩,
  ⟨3621586,3900677⟩,
  ⟨3621544,3900639⟩,
  ⟨3621503,3900602⟩,
  ⟨3621461,3900564⟩,
  ⟨3621420,3900526⟩,
  ⟨3621378,3900489⟩,
  ⟨3621337,3900451⟩,
  ⟨3621296,3900414⟩,
  ⟨3621254,3900376⟩,
  ⟨3621213,3900339⟩,
  ⟨3621171,3900301⟩,
  ⟨3621130,3900263⟩,
  ⟨3621088,3900226⟩,
  ⟨3621047,3900188⟩
]

theorem screenB570600Block12864_12896 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12864 screenB570600Boundary12896 screenB570600Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12864 screenB570600Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12896_12928 : List CellEndpoint := [
  ⟨3621005,3900151⟩,
  ⟨3620964,3900113⟩,
  ⟨3620922,3900076⟩,
  ⟨3620881,3900038⟩,
  ⟨3620840,3900001⟩,
  ⟨3620798,3899963⟩,
  ⟨3620757,3899926⟩,
  ⟨3620715,3899888⟩,
  ⟨3620674,3899851⟩,
  ⟨3620632,3899813⟩,
  ⟨3620591,3899775⟩,
  ⟨3620550,3899738⟩,
  ⟨3620508,3899700⟩,
  ⟨3620467,3899663⟩,
  ⟨3620425,3899625⟩,
  ⟨3620384,3899588⟩,
  ⟨3620343,3899550⟩,
  ⟨3620301,3899513⟩,
  ⟨3620260,3899475⟩,
  ⟨3620218,3899438⟩,
  ⟨3620177,3899400⟩,
  ⟨3620136,3899363⟩,
  ⟨3620094,3899325⟩,
  ⟨3620053,3899288⟩,
  ⟨3620011,3899250⟩,
  ⟨3619970,3899213⟩,
  ⟨3619929,3899175⟩,
  ⟨3619887,3899138⟩,
  ⟨3619846,3899101⟩,
  ⟨3619804,3899063⟩,
  ⟨3619763,3899026⟩,
  ⟨3619722,3898988⟩
]

theorem screenB570600Block12896_12928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12896 screenB570600Boundary12928 screenB570600Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12896 screenB570600Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12928_12960 : List CellEndpoint := [
  ⟨3619680,3898951⟩,
  ⟨3619639,3898913⟩,
  ⟨3619598,3898876⟩,
  ⟨3619556,3898838⟩,
  ⟨3619515,3898801⟩,
  ⟨3619474,3898763⟩,
  ⟨3619432,3898726⟩,
  ⟨3619391,3898688⟩,
  ⟨3619350,3898651⟩,
  ⟨3619308,3898614⟩,
  ⟨3619267,3898576⟩,
  ⟨3619226,3898539⟩,
  ⟨3619184,3898501⟩,
  ⟨3619143,3898464⟩,
  ⟨3619102,3898426⟩,
  ⟨3619060,3898389⟩,
  ⟨3619019,3898352⟩,
  ⟨3618978,3898314⟩,
  ⟨3618936,3898277⟩,
  ⟨3618895,3898239⟩,
  ⟨3618854,3898202⟩,
  ⟨3618812,3898164⟩,
  ⟨3618771,3898127⟩,
  ⟨3618730,3898090⟩,
  ⟨3618688,3898052⟩,
  ⟨3618647,3898015⟩,
  ⟨3618606,3897977⟩,
  ⟨3618565,3897940⟩,
  ⟨3618523,3897903⟩,
  ⟨3618482,3897865⟩,
  ⟨3618441,3897828⟩,
  ⟨3618399,3897790⟩
]

theorem screenB570600Block12928_12960 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12928 screenB570600Boundary12960 screenB570600Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12928 screenB570600Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12960_12992 : List CellEndpoint := [
  ⟨3618358,3897753⟩,
  ⟨3618317,3897716⟩,
  ⟨3618276,3897678⟩,
  ⟨3618234,3897641⟩,
  ⟨3618193,3897604⟩,
  ⟨3618152,3897566⟩,
  ⟨3618110,3897529⟩,
  ⟨3618069,3897492⟩,
  ⟨3618028,3897454⟩,
  ⟨3617987,3897417⟩,
  ⟨3617945,3897379⟩,
  ⟨3617904,3897342⟩,
  ⟨3617863,3897305⟩,
  ⟨3617822,3897267⟩,
  ⟨3617780,3897230⟩,
  ⟨3617739,3897193⟩,
  ⟨3617698,3897155⟩,
  ⟨3617657,3897118⟩,
  ⟨3617615,3897081⟩,
  ⟨3617574,3897043⟩,
  ⟨3617533,3897006⟩,
  ⟨3617492,3896969⟩,
  ⟨3617450,3896931⟩,
  ⟨3617409,3896894⟩,
  ⟨3617368,3896857⟩,
  ⟨3617327,3896819⟩,
  ⟨3617286,3896782⟩,
  ⟨3617244,3896745⟩,
  ⟨3617203,3896707⟩,
  ⟨3617162,3896670⟩,
  ⟨3617121,3896633⟩,
  ⟨3617079,3896596⟩
]

theorem screenB570600Block12960_12992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12960 screenB570600Boundary12992 screenB570600Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12960 screenB570600Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12992_13024 : List CellEndpoint := [
  ⟨3617038,3896558⟩,
  ⟨3616997,3896521⟩,
  ⟨3616956,3896484⟩,
  ⟨3616915,3896446⟩,
  ⟨3616873,3896409⟩,
  ⟨3616832,3896372⟩,
  ⟨3616791,3896334⟩,
  ⟨3616750,3896297⟩,
  ⟨3616709,3896260⟩,
  ⟨3616668,3896223⟩,
  ⟨3616626,3896185⟩,
  ⟨3616585,3896148⟩,
  ⟨3616544,3896111⟩,
  ⟨3616503,3896074⟩,
  ⟨3616462,3896036⟩,
  ⟨3616420,3895999⟩,
  ⟨3616379,3895962⟩,
  ⟨3616338,3895924⟩,
  ⟨3616297,3895887⟩,
  ⟨3616256,3895850⟩,
  ⟨3616215,3895813⟩,
  ⟨3616173,3895775⟩,
  ⟨3616132,3895738⟩,
  ⟨3616091,3895701⟩,
  ⟨3616050,3895664⟩,
  ⟨3616009,3895626⟩,
  ⟨3615968,3895589⟩,
  ⟨3615927,3895552⟩,
  ⟨3615885,3895515⟩,
  ⟨3615844,3895478⟩,
  ⟨3615803,3895440⟩,
  ⟨3615762,3895403⟩
]

theorem screenB570600Block12992_13024 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12992 screenB570600Boundary13024 screenB570600Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 12992 screenB570600Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13024_13056 : List CellEndpoint := [
  ⟨3615721,3895366⟩,
  ⟨3615680,3895329⟩,
  ⟨3615639,3895291⟩,
  ⟨3615598,3895254⟩,
  ⟨3615556,3895217⟩,
  ⟨3615515,3895180⟩,
  ⟨3615474,3895143⟩,
  ⟨3615433,3895105⟩,
  ⟨3615392,3895068⟩,
  ⟨3615351,3895031⟩,
  ⟨3615310,3894994⟩,
  ⟨3615269,3894957⟩,
  ⟨3615228,3894919⟩,
  ⟨3615186,3894882⟩,
  ⟨3615145,3894845⟩,
  ⟨3615104,3894808⟩,
  ⟨3615063,3894771⟩,
  ⟨3615022,3894734⟩,
  ⟨3614981,3894696⟩,
  ⟨3614940,3894659⟩,
  ⟨3614899,3894622⟩,
  ⟨3614858,3894585⟩,
  ⟨3614817,3894548⟩,
  ⟨3614776,3894511⟩,
  ⟨3614735,3894473⟩,
  ⟨3614694,3894436⟩,
  ⟨3614652,3894399⟩,
  ⟨3614611,3894362⟩,
  ⟨3614570,3894325⟩,
  ⟨3614529,3894288⟩,
  ⟨3614488,3894250⟩,
  ⟨3614447,3894213⟩
]

theorem screenB570600Block13024_13056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13024 screenB570600Boundary13056 screenB570600Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13024 screenB570600Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13056_13088 : List CellEndpoint := [
  ⟨3614406,3894176⟩,
  ⟨3614365,3894139⟩,
  ⟨3614324,3894102⟩,
  ⟨3614283,3894065⟩,
  ⟨3614242,3894028⟩,
  ⟨3614201,3893991⟩,
  ⟨3614160,3893953⟩,
  ⟨3614119,3893916⟩,
  ⟨3614078,3893879⟩,
  ⟨3614037,3893842⟩,
  ⟨3613996,3893805⟩,
  ⟨3613955,3893768⟩,
  ⟨3613914,3893731⟩,
  ⟨3613873,3893694⟩,
  ⟨3613832,3893657⟩,
  ⟨3613791,3893619⟩,
  ⟨3613750,3893582⟩,
  ⟨3613709,3893545⟩,
  ⟨3613668,3893508⟩,
  ⟨3613627,3893471⟩,
  ⟨3613586,3893434⟩,
  ⟨3613545,3893397⟩,
  ⟨3613504,3893360⟩,
  ⟨3613463,3893323⟩,
  ⟨3613422,3893286⟩,
  ⟨3613381,3893249⟩,
  ⟨3613340,3893211⟩,
  ⟨3613299,3893174⟩,
  ⟨3613258,3893137⟩,
  ⟨3613217,3893100⟩,
  ⟨3613176,3893063⟩,
  ⟨3613135,3893026⟩
]

theorem screenB570600Block13056_13088 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13056 screenB570600Boundary13088 screenB570600Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13056 screenB570600Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13088_13120 : List CellEndpoint := [
  ⟨3613094,3892989⟩,
  ⟨3613053,3892952⟩,
  ⟨3613012,3892915⟩,
  ⟨3612971,3892878⟩,
  ⟨3612930,3892841⟩,
  ⟨3612889,3892804⟩,
  ⟨3612848,3892767⟩,
  ⟨3612807,3892730⟩,
  ⟨3612766,3892693⟩,
  ⟨3612725,3892656⟩,
  ⟨3612685,3892619⟩,
  ⟨3612644,3892582⟩,
  ⟨3612603,3892545⟩,
  ⟨3612562,3892508⟩,
  ⟨3612521,3892471⟩,
  ⟨3612480,3892434⟩,
  ⟨3612439,3892396⟩,
  ⟨3612398,3892359⟩,
  ⟨3612357,3892322⟩,
  ⟨3612316,3892285⟩,
  ⟨3612275,3892248⟩,
  ⟨3612234,3892211⟩,
  ⟨3612194,3892174⟩,
  ⟨3612153,3892137⟩,
  ⟨3612112,3892100⟩,
  ⟨3612071,3892063⟩,
  ⟨3612030,3892026⟩,
  ⟨3611989,3891989⟩,
  ⟨3611948,3891952⟩,
  ⟨3611907,3891915⟩,
  ⟨3611866,3891879⟩,
  ⟨3611825,3891842⟩
]

theorem screenB570600Block13088_13120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13088 screenB570600Boundary13120 screenB570600Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13088 screenB570600Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13120_13152 : List CellEndpoint := [
  ⟨3611785,3891805⟩,
  ⟨3611744,3891768⟩,
  ⟨3611703,3891731⟩,
  ⟨3611662,3891694⟩,
  ⟨3611621,3891657⟩,
  ⟨3611580,3891620⟩,
  ⟨3611539,3891583⟩,
  ⟨3611498,3891546⟩,
  ⟨3611458,3891509⟩,
  ⟨3611417,3891472⟩,
  ⟨3611376,3891435⟩,
  ⟨3611335,3891398⟩,
  ⟨3611294,3891361⟩,
  ⟨3611253,3891324⟩,
  ⟨3611212,3891287⟩,
  ⟨3611172,3891250⟩,
  ⟨3611131,3891213⟩,
  ⟨3611090,3891176⟩,
  ⟨3611049,3891139⟩,
  ⟨3611008,3891102⟩,
  ⟨3610967,3891066⟩,
  ⟨3610926,3891029⟩,
  ⟨3610886,3890992⟩,
  ⟨3610845,3890955⟩,
  ⟨3610804,3890918⟩,
  ⟨3610763,3890881⟩,
  ⟨3610722,3890844⟩,
  ⟨3610681,3890807⟩,
  ⟨3610641,3890770⟩,
  ⟨3610600,3890733⟩,
  ⟨3610559,3890696⟩,
  ⟨3610518,3890659⟩
]

theorem screenB570600Block13120_13152 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13120 screenB570600Boundary13152 screenB570600Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13120 screenB570600Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13152_13184 : List CellEndpoint := [
  ⟨3610477,3890623⟩,
  ⟨3610437,3890586⟩,
  ⟨3610396,3890549⟩,
  ⟨3610355,3890512⟩,
  ⟨3610314,3890475⟩,
  ⟨3610273,3890438⟩,
  ⟨3610232,3890401⟩,
  ⟨3610192,3890364⟩,
  ⟨3610151,3890327⟩,
  ⟨3610110,3890291⟩,
  ⟨3610069,3890254⟩,
  ⟨3610029,3890217⟩,
  ⟨3609988,3890180⟩,
  ⟨3609947,3890143⟩,
  ⟨3609906,3890106⟩,
  ⟨3609865,3890069⟩,
  ⟨3609825,3890033⟩,
  ⟨3609784,3889996⟩,
  ⟨3609743,3889959⟩,
  ⟨3609702,3889922⟩,
  ⟨3609662,3889885⟩,
  ⟨3609621,3889848⟩,
  ⟨3609580,3889811⟩,
  ⟨3609539,3889775⟩,
  ⟨3609499,3889738⟩,
  ⟨3609458,3889701⟩,
  ⟨3609417,3889664⟩,
  ⟨3609376,3889627⟩,
  ⟨3609336,3889590⟩,
  ⟨3609295,3889554⟩,
  ⟨3609254,3889517⟩,
  ⟨3609213,3889480⟩
]

theorem screenB570600Block13152_13184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13152 screenB570600Boundary13184 screenB570600Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13152 screenB570600Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13184_13216 : List CellEndpoint := [
  ⟨3609173,3889443⟩,
  ⟨3609132,3889406⟩,
  ⟨3609091,3889370⟩,
  ⟨3609050,3889333⟩,
  ⟨3609010,3889296⟩,
  ⟨3608969,3889259⟩,
  ⟨3608928,3889222⟩,
  ⟨3608887,3889185⟩,
  ⟨3608847,3889149⟩,
  ⟨3608806,3889112⟩,
  ⟨3608765,3889075⟩,
  ⟨3608725,3889038⟩,
  ⟨3608684,3889002⟩,
  ⟨3608643,3888965⟩,
  ⟨3608603,3888928⟩,
  ⟨3608562,3888891⟩,
  ⟨3608521,3888854⟩,
  ⟨3608480,3888818⟩,
  ⟨3608440,3888781⟩,
  ⟨3608399,3888744⟩,
  ⟨3608358,3888707⟩,
  ⟨3608318,3888671⟩,
  ⟨3608277,3888634⟩,
  ⟨3608236,3888597⟩,
  ⟨3608196,3888560⟩,
  ⟨3608155,3888523⟩,
  ⟨3608114,3888487⟩,
  ⟨3608074,3888450⟩,
  ⟨3608033,3888413⟩,
  ⟨3607992,3888376⟩,
  ⟨3607952,3888340⟩,
  ⟨3607911,3888303⟩
]

theorem screenB570600Block13184_13216 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13184 screenB570600Boundary13216 screenB570600Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13184 screenB570600Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13216_13248 : List CellEndpoint := [
  ⟨3607870,3888266⟩,
  ⟨3607830,3888230⟩,
  ⟨3607789,3888193⟩,
  ⟨3607748,3888156⟩,
  ⟨3607708,3888119⟩,
  ⟨3607667,3888083⟩,
  ⟨3607627,3888046⟩,
  ⟨3607586,3888009⟩,
  ⟨3607545,3887972⟩,
  ⟨3607505,3887936⟩,
  ⟨3607464,3887899⟩,
  ⟨3607423,3887862⟩,
  ⟨3607383,3887826⟩,
  ⟨3607342,3887789⟩,
  ⟨3607302,3887752⟩,
  ⟨3607261,3887715⟩,
  ⟨3607220,3887679⟩,
  ⟨3607180,3887642⟩,
  ⟨3607139,3887605⟩,
  ⟨3607098,3887569⟩,
  ⟨3607058,3887532⟩,
  ⟨3607017,3887495⟩,
  ⟨3606977,3887459⟩,
  ⟨3606936,3887422⟩,
  ⟨3606896,3887385⟩,
  ⟨3606855,3887349⟩,
  ⟨3606814,3887312⟩,
  ⟨3606774,3887275⟩,
  ⟨3606733,3887239⟩,
  ⟨3606693,3887202⟩,
  ⟨3606652,3887165⟩,
  ⟨3606611,3887129⟩
]

theorem screenB570600Block13216_13248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13216 screenB570600Boundary13248 screenB570600Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13216 screenB570600Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13248_13280 : List CellEndpoint := [
  ⟨3606571,3887092⟩,
  ⟨3606530,3887055⟩,
  ⟨3606490,3887019⟩,
  ⟨3606449,3886982⟩,
  ⟨3606409,3886945⟩,
  ⟨3606368,3886909⟩,
  ⟨3606327,3886872⟩,
  ⟨3606287,3886835⟩,
  ⟨3606246,3886799⟩,
  ⟨3606206,3886762⟩,
  ⟨3606165,3886725⟩,
  ⟨3606125,3886689⟩,
  ⟨3606084,3886652⟩,
  ⟨3606044,3886616⟩,
  ⟨3606003,3886579⟩,
  ⟨3605963,3886542⟩,
  ⟨3605922,3886506⟩,
  ⟨3605882,3886469⟩,
  ⟨3605841,3886432⟩,
  ⟨3605800,3886396⟩,
  ⟨3605760,3886359⟩,
  ⟨3605719,3886323⟩,
  ⟨3605679,3886286⟩,
  ⟨3605638,3886249⟩,
  ⟨3605598,3886213⟩,
  ⟨3605557,3886176⟩,
  ⟨3605517,3886140⟩,
  ⟨3605476,3886103⟩,
  ⟨3605436,3886066⟩,
  ⟨3605395,3886030⟩,
  ⟨3605355,3885993⟩,
  ⟨3605314,3885957⟩
]

theorem screenB570600Block13248_13280 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13248 screenB570600Boundary13280 screenB570600Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13248 screenB570600Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows13280_13312 : List CellEndpoint := [
  ⟨3605274,3885920⟩,
  ⟨3605233,3885883⟩,
  ⟨3605193,3885847⟩,
  ⟨3605152,3885810⟩,
  ⟨3605112,3885774⟩,
  ⟨3605071,3885737⟩,
  ⟨3605031,3885701⟩,
  ⟨3604990,3885664⟩,
  ⟨3604950,3885627⟩,
  ⟨3604909,3885591⟩,
  ⟨3604869,3885554⟩,
  ⟨3604828,3885518⟩,
  ⟨3604788,3885481⟩,
  ⟨3604747,3885445⟩,
  ⟨3604707,3885408⟩,
  ⟨3604667,3885372⟩,
  ⟨3604626,3885335⟩,
  ⟨3604586,3885299⟩,
  ⟨3604545,3885262⟩,
  ⟨3604505,3885225⟩,
  ⟨3604464,3885189⟩,
  ⟨3604424,3885152⟩,
  ⟨3604383,3885116⟩,
  ⟨3604343,3885079⟩,
  ⟨3604302,3885043⟩,
  ⟨3604262,3885006⟩,
  ⟨3604222,3884970⟩,
  ⟨3604181,3884933⟩,
  ⟨3604141,3884897⟩,
  ⟨3604100,3884860⟩,
  ⟨3604060,3884824⟩,
  ⟨3604019,3884787⟩
]

theorem screenB570600Block13280_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13280 screenB570600Boundary13312 screenB570600Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 13280 screenB570600Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows12288_12352 : List CellEndpoint := screenB570600Rows12288_12320++screenB570600Rows12320_12352
theorem screenB570600Block12288_12352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary12352 screenB570600Rows12288_12352 :=
  screenB570600Block12288_12320.append screenB570600Block12320_12352

def screenB570600Rows12352_12416 : List CellEndpoint := screenB570600Rows12352_12384++screenB570600Rows12384_12416
theorem screenB570600Block12352_12416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12352 screenB570600Boundary12416 screenB570600Rows12352_12416 :=
  screenB570600Block12352_12384.append screenB570600Block12384_12416

def screenB570600Rows12288_12416 : List CellEndpoint := screenB570600Rows12288_12352++screenB570600Rows12352_12416
theorem screenB570600Block12288_12416 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary12416 screenB570600Rows12288_12416 :=
  screenB570600Block12288_12352.append screenB570600Block12352_12416

def screenB570600Rows12416_12480 : List CellEndpoint := screenB570600Rows12416_12448++screenB570600Rows12448_12480
theorem screenB570600Block12416_12480 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12416 screenB570600Boundary12480 screenB570600Rows12416_12480 :=
  screenB570600Block12416_12448.append screenB570600Block12448_12480

def screenB570600Rows12480_12544 : List CellEndpoint := screenB570600Rows12480_12512++screenB570600Rows12512_12544
theorem screenB570600Block12480_12544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12480 screenB570600Boundary12544 screenB570600Rows12480_12544 :=
  screenB570600Block12480_12512.append screenB570600Block12512_12544

def screenB570600Rows12416_12544 : List CellEndpoint := screenB570600Rows12416_12480++screenB570600Rows12480_12544
theorem screenB570600Block12416_12544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12416 screenB570600Boundary12544 screenB570600Rows12416_12544 :=
  screenB570600Block12416_12480.append screenB570600Block12480_12544

def screenB570600Rows12288_12544 : List CellEndpoint := screenB570600Rows12288_12416++screenB570600Rows12416_12544
theorem screenB570600Block12288_12544 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary12544 screenB570600Rows12288_12544 :=
  screenB570600Block12288_12416.append screenB570600Block12416_12544

def screenB570600Rows12544_12608 : List CellEndpoint := screenB570600Rows12544_12576++screenB570600Rows12576_12608
theorem screenB570600Block12544_12608 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12544 screenB570600Boundary12608 screenB570600Rows12544_12608 :=
  screenB570600Block12544_12576.append screenB570600Block12576_12608

def screenB570600Rows12608_12672 : List CellEndpoint := screenB570600Rows12608_12640++screenB570600Rows12640_12672
theorem screenB570600Block12608_12672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12608 screenB570600Boundary12672 screenB570600Rows12608_12672 :=
  screenB570600Block12608_12640.append screenB570600Block12640_12672

def screenB570600Rows12544_12672 : List CellEndpoint := screenB570600Rows12544_12608++screenB570600Rows12608_12672
theorem screenB570600Block12544_12672 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12544 screenB570600Boundary12672 screenB570600Rows12544_12672 :=
  screenB570600Block12544_12608.append screenB570600Block12608_12672

def screenB570600Rows12672_12736 : List CellEndpoint := screenB570600Rows12672_12704++screenB570600Rows12704_12736
theorem screenB570600Block12672_12736 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12672 screenB570600Boundary12736 screenB570600Rows12672_12736 :=
  screenB570600Block12672_12704.append screenB570600Block12704_12736

def screenB570600Rows12736_12800 : List CellEndpoint := screenB570600Rows12736_12768++screenB570600Rows12768_12800
theorem screenB570600Block12736_12800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12736 screenB570600Boundary12800 screenB570600Rows12736_12800 :=
  screenB570600Block12736_12768.append screenB570600Block12768_12800

def screenB570600Rows12672_12800 : List CellEndpoint := screenB570600Rows12672_12736++screenB570600Rows12736_12800
theorem screenB570600Block12672_12800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12672 screenB570600Boundary12800 screenB570600Rows12672_12800 :=
  screenB570600Block12672_12736.append screenB570600Block12736_12800

def screenB570600Rows12544_12800 : List CellEndpoint := screenB570600Rows12544_12672++screenB570600Rows12672_12800
theorem screenB570600Block12544_12800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12544 screenB570600Boundary12800 screenB570600Rows12544_12800 :=
  screenB570600Block12544_12672.append screenB570600Block12672_12800

def screenB570600Rows12288_12800 : List CellEndpoint := screenB570600Rows12288_12544++screenB570600Rows12544_12800
theorem screenB570600Block12288_12800 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary12800 screenB570600Rows12288_12800 :=
  screenB570600Block12288_12544.append screenB570600Block12544_12800

def screenB570600Rows12800_12864 : List CellEndpoint := screenB570600Rows12800_12832++screenB570600Rows12832_12864
theorem screenB570600Block12800_12864 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12800 screenB570600Boundary12864 screenB570600Rows12800_12864 :=
  screenB570600Block12800_12832.append screenB570600Block12832_12864

def screenB570600Rows12864_12928 : List CellEndpoint := screenB570600Rows12864_12896++screenB570600Rows12896_12928
theorem screenB570600Block12864_12928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12864 screenB570600Boundary12928 screenB570600Rows12864_12928 :=
  screenB570600Block12864_12896.append screenB570600Block12896_12928

def screenB570600Rows12800_12928 : List CellEndpoint := screenB570600Rows12800_12864++screenB570600Rows12864_12928
theorem screenB570600Block12800_12928 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12800 screenB570600Boundary12928 screenB570600Rows12800_12928 :=
  screenB570600Block12800_12864.append screenB570600Block12864_12928

def screenB570600Rows12928_12992 : List CellEndpoint := screenB570600Rows12928_12960++screenB570600Rows12960_12992
theorem screenB570600Block12928_12992 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12928 screenB570600Boundary12992 screenB570600Rows12928_12992 :=
  screenB570600Block12928_12960.append screenB570600Block12960_12992

def screenB570600Rows12992_13056 : List CellEndpoint := screenB570600Rows12992_13024++screenB570600Rows13024_13056
theorem screenB570600Block12992_13056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12992 screenB570600Boundary13056 screenB570600Rows12992_13056 :=
  screenB570600Block12992_13024.append screenB570600Block13024_13056

def screenB570600Rows12928_13056 : List CellEndpoint := screenB570600Rows12928_12992++screenB570600Rows12992_13056
theorem screenB570600Block12928_13056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12928 screenB570600Boundary13056 screenB570600Rows12928_13056 :=
  screenB570600Block12928_12992.append screenB570600Block12992_13056

def screenB570600Rows12800_13056 : List CellEndpoint := screenB570600Rows12800_12928++screenB570600Rows12928_13056
theorem screenB570600Block12800_13056 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12800 screenB570600Boundary13056 screenB570600Rows12800_13056 :=
  screenB570600Block12800_12928.append screenB570600Block12928_13056

def screenB570600Rows13056_13120 : List CellEndpoint := screenB570600Rows13056_13088++screenB570600Rows13088_13120
theorem screenB570600Block13056_13120 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13056 screenB570600Boundary13120 screenB570600Rows13056_13120 :=
  screenB570600Block13056_13088.append screenB570600Block13088_13120

def screenB570600Rows13120_13184 : List CellEndpoint := screenB570600Rows13120_13152++screenB570600Rows13152_13184
theorem screenB570600Block13120_13184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13120 screenB570600Boundary13184 screenB570600Rows13120_13184 :=
  screenB570600Block13120_13152.append screenB570600Block13152_13184

def screenB570600Rows13056_13184 : List CellEndpoint := screenB570600Rows13056_13120++screenB570600Rows13120_13184
theorem screenB570600Block13056_13184 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13056 screenB570600Boundary13184 screenB570600Rows13056_13184 :=
  screenB570600Block13056_13120.append screenB570600Block13120_13184

def screenB570600Rows13184_13248 : List CellEndpoint := screenB570600Rows13184_13216++screenB570600Rows13216_13248
theorem screenB570600Block13184_13248 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13184 screenB570600Boundary13248 screenB570600Rows13184_13248 :=
  screenB570600Block13184_13216.append screenB570600Block13216_13248

def screenB570600Rows13248_13312 : List CellEndpoint := screenB570600Rows13248_13280++screenB570600Rows13280_13312
theorem screenB570600Block13248_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13248 screenB570600Boundary13312 screenB570600Rows13248_13312 :=
  screenB570600Block13248_13280.append screenB570600Block13280_13312

def screenB570600Rows13184_13312 : List CellEndpoint := screenB570600Rows13184_13248++screenB570600Rows13248_13312
theorem screenB570600Block13184_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13184 screenB570600Boundary13312 screenB570600Rows13184_13312 :=
  screenB570600Block13184_13248.append screenB570600Block13248_13312

def screenB570600Rows13056_13312 : List CellEndpoint := screenB570600Rows13056_13184++screenB570600Rows13184_13312
theorem screenB570600Block13056_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary13056 screenB570600Boundary13312 screenB570600Rows13056_13312 :=
  screenB570600Block13056_13184.append screenB570600Block13184_13312

def screenB570600Rows12800_13312 : List CellEndpoint := screenB570600Rows12800_13056++screenB570600Rows13056_13312
theorem screenB570600Block12800_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12800 screenB570600Boundary13312 screenB570600Rows12800_13312 :=
  screenB570600Block12800_13056.append screenB570600Block13056_13312

def screenB570600Rows12288_13312 : List CellEndpoint := screenB570600Rows12288_12800++screenB570600Rows12800_13312
theorem screenB570600Block12288_13312 : GridCertificateBlock screenB570600Parameters screenB570600Boundary12288 screenB570600Boundary13312 screenB570600Rows12288_13312 :=
  screenB570600Block12288_12800.append screenB570600Block12800_13312

end V8.RealModel.ScreenGrid
