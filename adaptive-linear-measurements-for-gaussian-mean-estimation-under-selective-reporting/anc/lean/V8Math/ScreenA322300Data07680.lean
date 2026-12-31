import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows07680_07712 : List CellEndpoint := [
  ⟨3735118,4003396⟩,
  ⟨3735052,4003334⟩,
  ⟨3734986,4003273⟩,
  ⟨3734920,4003211⟩,
  ⟨3734854,4003150⟩,
  ⟨3734789,4003088⟩,
  ⟨3734723,4003027⟩,
  ⟨3734657,4002965⟩,
  ⟨3734591,4002904⟩,
  ⟨3734526,4002842⟩,
  ⟨3734460,4002781⟩,
  ⟨3734394,4002719⟩,
  ⟨3734328,4002658⟩,
  ⟨3734263,4002596⟩,
  ⟨3734197,4002535⟩,
  ⟨3734131,4002473⟩,
  ⟨3734065,4002412⟩,
  ⟨3734000,4002350⟩,
  ⟨3733934,4002289⟩,
  ⟨3733868,4002227⟩,
  ⟨3733803,4002166⟩,
  ⟨3733737,4002104⟩,
  ⟨3733671,4002043⟩,
  ⟨3733606,4001982⟩,
  ⟨3733540,4001920⟩,
  ⟨3733474,4001859⟩,
  ⟨3733409,4001797⟩,
  ⟨3733343,4001736⟩,
  ⟨3733277,4001675⟩,
  ⟨3733212,4001613⟩,
  ⟨3733146,4001552⟩,
  ⟨3733081,4001490⟩
]

theorem screenA322300Block07680_07712 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07680 screenA322300Boundary07712 screenA322300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7680 screenA322300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07712_07744 : List CellEndpoint := [
  ⟨3733015,4001429⟩,
  ⟨3732949,4001368⟩,
  ⟨3732884,4001306⟩,
  ⟨3732818,4001245⟩,
  ⟨3732753,4001184⟩,
  ⟨3732687,4001122⟩,
  ⟨3732622,4001061⟩,
  ⟨3732556,4001000⟩,
  ⟨3732491,4000938⟩,
  ⟨3732425,4000877⟩,
  ⟨3732360,4000816⟩,
  ⟨3732294,4000755⟩,
  ⟨3732229,4000693⟩,
  ⟨3732163,4000632⟩,
  ⟨3732098,4000571⟩,
  ⟨3732032,4000510⟩,
  ⟨3731967,4000448⟩,
  ⟨3731901,4000387⟩,
  ⟨3731836,4000326⟩,
  ⟨3731770,4000265⟩,
  ⟨3731705,4000203⟩,
  ⟨3731639,4000142⟩,
  ⟨3731574,4000081⟩,
  ⟨3731508,4000020⟩,
  ⟨3731443,3999959⟩,
  ⟨3731378,3999897⟩,
  ⟨3731312,3999836⟩,
  ⟨3731247,3999775⟩,
  ⟨3731181,3999714⟩,
  ⟨3731116,3999653⟩,
  ⟨3731051,3999592⟩,
  ⟨3730985,3999531⟩
]

theorem screenA322300Block07712_07744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07712 screenA322300Boundary07744 screenA322300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7712 screenA322300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07744_07776 : List CellEndpoint := [
  ⟨3730920,3999469⟩,
  ⟨3730855,3999408⟩,
  ⟨3730789,3999347⟩,
  ⟨3730724,3999286⟩,
  ⟨3730659,3999225⟩,
  ⟨3730593,3999164⟩,
  ⟨3730528,3999103⟩,
  ⟨3730463,3999042⟩,
  ⟨3730397,3998981⟩,
  ⟨3730332,3998920⟩,
  ⟨3730267,3998858⟩,
  ⟨3730201,3998797⟩,
  ⟨3730136,3998736⟩,
  ⟨3730071,3998675⟩,
  ⟨3730006,3998614⟩,
  ⟨3729940,3998553⟩,
  ⟨3729875,3998492⟩,
  ⟨3729810,3998431⟩,
  ⟨3729745,3998370⟩,
  ⟨3729679,3998309⟩,
  ⟨3729614,3998248⟩,
  ⟨3729549,3998187⟩,
  ⟨3729484,3998126⟩,
  ⟨3729419,3998065⟩,
  ⟨3729353,3998004⟩,
  ⟨3729288,3997943⟩,
  ⟨3729223,3997882⟩,
  ⟨3729158,3997822⟩,
  ⟨3729093,3997761⟩,
  ⟨3729028,3997700⟩,
  ⟨3728962,3997639⟩,
  ⟨3728897,3997578⟩
]

theorem screenA322300Block07744_07776 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07744 screenA322300Boundary07776 screenA322300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7744 screenA322300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07776_07808 : List CellEndpoint := [
  ⟨3728832,3997517⟩,
  ⟨3728767,3997456⟩,
  ⟨3728702,3997395⟩,
  ⟨3728637,3997334⟩,
  ⟨3728572,3997273⟩,
  ⟨3728507,3997213⟩,
  ⟨3728442,3997152⟩,
  ⟨3728377,3997091⟩,
  ⟨3728311,3997030⟩,
  ⟨3728246,3996969⟩,
  ⟨3728181,3996908⟩,
  ⟨3728116,3996847⟩,
  ⟨3728051,3996787⟩,
  ⟨3727986,3996726⟩,
  ⟨3727921,3996665⟩,
  ⟨3727856,3996604⟩,
  ⟨3727791,3996543⟩,
  ⟨3727726,3996483⟩,
  ⟨3727661,3996422⟩,
  ⟨3727596,3996361⟩,
  ⟨3727531,3996300⟩,
  ⟨3727466,3996240⟩,
  ⟨3727401,3996179⟩,
  ⟨3727336,3996118⟩,
  ⟨3727271,3996057⟩,
  ⟨3727206,3995997⟩,
  ⟨3727141,3995936⟩,
  ⟨3727076,3995875⟩,
  ⟨3727011,3995814⟩,
  ⟨3726947,3995754⟩,
  ⟨3726882,3995693⟩,
  ⟨3726817,3995632⟩
]

theorem screenA322300Block07776_07808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07776 screenA322300Boundary07808 screenA322300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7776 screenA322300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07808_07840 : List CellEndpoint := [
  ⟨3726752,3995572⟩,
  ⟨3726687,3995511⟩,
  ⟨3726622,3995450⟩,
  ⟨3726557,3995390⟩,
  ⟨3726492,3995329⟩,
  ⟨3726427,3995268⟩,
  ⟨3726363,3995208⟩,
  ⟨3726298,3995147⟩,
  ⟨3726233,3995086⟩,
  ⟨3726168,3995026⟩,
  ⟨3726103,3994965⟩,
  ⟨3726038,3994905⟩,
  ⟨3725974,3994844⟩,
  ⟨3725909,3994783⟩,
  ⟨3725844,3994723⟩,
  ⟨3725779,3994662⟩,
  ⟨3725714,3994602⟩,
  ⟨3725650,3994541⟩,
  ⟨3725585,3994481⟩,
  ⟨3725520,3994420⟩,
  ⟨3725455,3994359⟩,
  ⟨3725390,3994299⟩,
  ⟨3725326,3994238⟩,
  ⟨3725261,3994178⟩,
  ⟨3725196,3994117⟩,
  ⟨3725132,3994057⟩,
  ⟨3725067,3993996⟩,
  ⟨3725002,3993936⟩,
  ⟨3724937,3993875⟩,
  ⟨3724873,3993815⟩,
  ⟨3724808,3993754⟩,
  ⟨3724743,3993694⟩
]

theorem screenA322300Block07808_07840 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07808 screenA322300Boundary07840 screenA322300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7808 screenA322300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07840_07872 : List CellEndpoint := [
  ⟨3724679,3993633⟩,
  ⟨3724614,3993573⟩,
  ⟨3724549,3993513⟩,
  ⟨3724485,3993452⟩,
  ⟨3724420,3993392⟩,
  ⟨3724355,3993331⟩,
  ⟨3724291,3993271⟩,
  ⟨3724226,3993210⟩,
  ⟨3724162,3993150⟩,
  ⟨3724097,3993090⟩,
  ⟨3724032,3993029⟩,
  ⟨3723968,3992969⟩,
  ⟨3723903,3992909⟩,
  ⟨3723839,3992848⟩,
  ⟨3723774,3992788⟩,
  ⟨3723709,3992727⟩,
  ⟨3723645,3992667⟩,
  ⟨3723580,3992607⟩,
  ⟨3723516,3992546⟩,
  ⟨3723451,3992486⟩,
  ⟨3723387,3992426⟩,
  ⟨3723322,3992365⟩,
  ⟨3723258,3992305⟩,
  ⟨3723193,3992245⟩,
  ⟨3723129,3992185⟩,
  ⟨3723064,3992124⟩,
  ⟨3723000,3992064⟩,
  ⟨3722935,3992004⟩,
  ⟨3722871,3991943⟩,
  ⟨3722806,3991883⟩,
  ⟨3722742,3991823⟩,
  ⟨3722677,3991763⟩
]

theorem screenA322300Block07840_07872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07840 screenA322300Boundary07872 screenA322300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7840 screenA322300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07872_07904 : List CellEndpoint := [
  ⟨3722613,3991702⟩,
  ⟨3722548,3991642⟩,
  ⟨3722484,3991582⟩,
  ⟨3722419,3991522⟩,
  ⟨3722355,3991461⟩,
  ⟨3722291,3991401⟩,
  ⟨3722226,3991341⟩,
  ⟨3722162,3991281⟩,
  ⟨3722097,3991221⟩,
  ⟨3722033,3991161⟩,
  ⟨3721969,3991100⟩,
  ⟨3721904,3991040⟩,
  ⟨3721840,3990980⟩,
  ⟨3721775,3990920⟩,
  ⟨3721711,3990860⟩,
  ⟨3721647,3990800⟩,
  ⟨3721582,3990739⟩,
  ⟨3721518,3990679⟩,
  ⟨3721454,3990619⟩,
  ⟨3721389,3990559⟩,
  ⟨3721325,3990499⟩,
  ⟨3721261,3990439⟩,
  ⟨3721196,3990379⟩,
  ⟨3721132,3990319⟩,
  ⟨3721068,3990259⟩,
  ⟨3721004,3990199⟩,
  ⟨3720939,3990139⟩,
  ⟨3720875,3990078⟩,
  ⟨3720811,3990018⟩,
  ⟨3720747,3989958⟩,
  ⟨3720682,3989898⟩,
  ⟨3720618,3989838⟩
]

theorem screenA322300Block07872_07904 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07872 screenA322300Boundary07904 screenA322300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7872 screenA322300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07904_07936 : List CellEndpoint := [
  ⟨3720554,3989778⟩,
  ⟨3720490,3989718⟩,
  ⟨3720425,3989658⟩,
  ⟨3720361,3989598⟩,
  ⟨3720297,3989538⟩,
  ⟨3720233,3989478⟩,
  ⟨3720169,3989418⟩,
  ⟨3720104,3989358⟩,
  ⟨3720040,3989298⟩,
  ⟨3719976,3989238⟩,
  ⟨3719912,3989178⟩,
  ⟨3719848,3989118⟩,
  ⟨3719784,3989059⟩,
  ⟨3719719,3988999⟩,
  ⟨3719655,3988939⟩,
  ⟨3719591,3988879⟩,
  ⟨3719527,3988819⟩,
  ⟨3719463,3988759⟩,
  ⟨3719399,3988699⟩,
  ⟨3719335,3988639⟩,
  ⟨3719271,3988579⟩,
  ⟨3719207,3988519⟩,
  ⟨3719142,3988459⟩,
  ⟨3719078,3988400⟩,
  ⟨3719014,3988340⟩,
  ⟨3718950,3988280⟩,
  ⟨3718886,3988220⟩,
  ⟨3718822,3988160⟩,
  ⟨3718758,3988100⟩,
  ⟨3718694,3988041⟩,
  ⟨3718630,3987981⟩,
  ⟨3718566,3987921⟩
]

theorem screenA322300Block07904_07936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07904 screenA322300Boundary07936 screenA322300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7904 screenA322300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07936_07968 : List CellEndpoint := [
  ⟨3718502,3987861⟩,
  ⟨3718438,3987801⟩,
  ⟨3718374,3987741⟩,
  ⟨3718310,3987682⟩,
  ⟨3718246,3987622⟩,
  ⟨3718182,3987562⟩,
  ⟨3718118,3987502⟩,
  ⟨3718054,3987443⟩,
  ⟨3717990,3987383⟩,
  ⟨3717926,3987323⟩,
  ⟨3717862,3987263⟩,
  ⟨3717798,3987204⟩,
  ⟨3717734,3987144⟩,
  ⟨3717671,3987084⟩,
  ⟨3717607,3987024⟩,
  ⟨3717543,3986965⟩,
  ⟨3717479,3986905⟩,
  ⟨3717415,3986845⟩,
  ⟨3717351,3986786⟩,
  ⟨3717287,3986726⟩,
  ⟨3717223,3986666⟩,
  ⟨3717159,3986607⟩,
  ⟨3717096,3986547⟩,
  ⟨3717032,3986487⟩,
  ⟨3716968,3986428⟩,
  ⟨3716904,3986368⟩,
  ⟨3716840,3986308⟩,
  ⟨3716776,3986249⟩,
  ⟨3716713,3986189⟩,
  ⟨3716649,3986130⟩,
  ⟨3716585,3986070⟩,
  ⟨3716521,3986010⟩
]

theorem screenA322300Block07936_07968 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07936 screenA322300Boundary07968 screenA322300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7936 screenA322300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07968_08000 : List CellEndpoint := [
  ⟨3716457,3985951⟩,
  ⟨3716394,3985891⟩,
  ⟨3716330,3985832⟩,
  ⟨3716266,3985772⟩,
  ⟨3716202,3985712⟩,
  ⟨3716138,3985653⟩,
  ⟨3716075,3985593⟩,
  ⟨3716011,3985534⟩,
  ⟨3715947,3985474⟩,
  ⟨3715884,3985415⟩,
  ⟨3715820,3985355⟩,
  ⟨3715756,3985296⟩,
  ⟨3715692,3985236⟩,
  ⟨3715629,3985177⟩,
  ⟨3715565,3985117⟩,
  ⟨3715501,3985058⟩,
  ⟨3715438,3984998⟩,
  ⟨3715374,3984939⟩,
  ⟨3715310,3984879⟩,
  ⟨3715247,3984820⟩,
  ⟨3715183,3984760⟩,
  ⟨3715119,3984701⟩,
  ⟨3715056,3984641⟩,
  ⟨3714992,3984582⟩,
  ⟨3714928,3984523⟩,
  ⟨3714865,3984463⟩,
  ⟨3714801,3984404⟩,
  ⟨3714738,3984344⟩,
  ⟨3714674,3984285⟩,
  ⟨3714610,3984225⟩,
  ⟨3714547,3984166⟩,
  ⟨3714483,3984107⟩
]

theorem screenA322300Block07968_08000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07968 screenA322300Boundary08000 screenA322300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 7968 screenA322300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08000_08032 : List CellEndpoint := [
  ⟨3714420,3984047⟩,
  ⟨3714356,3983988⟩,
  ⟨3714292,3983929⟩,
  ⟨3714229,3983869⟩,
  ⟨3714165,3983810⟩,
  ⟨3714102,3983751⟩,
  ⟨3714038,3983691⟩,
  ⟨3713975,3983632⟩,
  ⟨3713911,3983573⟩,
  ⟨3713848,3983513⟩,
  ⟨3713784,3983454⟩,
  ⟨3713721,3983395⟩,
  ⟨3713657,3983335⟩,
  ⟨3713594,3983276⟩,
  ⟨3713530,3983217⟩,
  ⟨3713467,3983157⟩,
  ⟨3713403,3983098⟩,
  ⟨3713340,3983039⟩,
  ⟨3713276,3982980⟩,
  ⟨3713213,3982920⟩,
  ⟨3713149,3982861⟩,
  ⟨3713086,3982802⟩,
  ⟨3713022,3982743⟩,
  ⟨3712959,3982683⟩,
  ⟨3712896,3982624⟩,
  ⟨3712832,3982565⟩,
  ⟨3712769,3982506⟩,
  ⟨3712705,3982447⟩,
  ⟨3712642,3982387⟩,
  ⟨3712579,3982328⟩,
  ⟨3712515,3982269⟩,
  ⟨3712452,3982210⟩
]

theorem screenA322300Block08000_08032 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08000 screenA322300Boundary08032 screenA322300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8000 screenA322300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08032_08064 : List CellEndpoint := [
  ⟨3712389,3982151⟩,
  ⟨3712325,3982091⟩,
  ⟨3712262,3982032⟩,
  ⟨3712198,3981973⟩,
  ⟨3712135,3981914⟩,
  ⟨3712072,3981855⟩,
  ⟨3712009,3981796⟩,
  ⟨3711945,3981737⟩,
  ⟨3711882,3981678⟩,
  ⟨3711819,3981618⟩,
  ⟨3711755,3981559⟩,
  ⟨3711692,3981500⟩,
  ⟨3711629,3981441⟩,
  ⟨3711565,3981382⟩,
  ⟨3711502,3981323⟩,
  ⟨3711439,3981264⟩,
  ⟨3711376,3981205⟩,
  ⟨3711312,3981146⟩,
  ⟨3711249,3981087⟩,
  ⟨3711186,3981028⟩,
  ⟨3711123,3980969⟩,
  ⟨3711060,3980910⟩,
  ⟨3710996,3980851⟩,
  ⟨3710933,3980792⟩,
  ⟨3710870,3980733⟩,
  ⟨3710807,3980674⟩,
  ⟨3710744,3980615⟩,
  ⟨3710680,3980556⟩,
  ⟨3710617,3980497⟩,
  ⟨3710554,3980438⟩,
  ⟨3710491,3980379⟩,
  ⟨3710428,3980320⟩
]

theorem screenA322300Block08032_08064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08032 screenA322300Boundary08064 screenA322300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8032 screenA322300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08064_08096 : List CellEndpoint := [
  ⟨3710365,3980261⟩,
  ⟨3710301,3980202⟩,
  ⟨3710238,3980143⟩,
  ⟨3710175,3980084⟩,
  ⟨3710112,3980025⟩,
  ⟨3710049,3979966⟩,
  ⟨3709986,3979907⟩,
  ⟨3709923,3979848⟩,
  ⟨3709860,3979789⟩,
  ⟨3709797,3979730⟩,
  ⟨3709733,3979671⟩,
  ⟨3709670,3979613⟩,
  ⟨3709607,3979554⟩,
  ⟨3709544,3979495⟩,
  ⟨3709481,3979436⟩,
  ⟨3709418,3979377⟩,
  ⟨3709355,3979318⟩,
  ⟨3709292,3979259⟩,
  ⟨3709229,3979201⟩,
  ⟨3709166,3979142⟩,
  ⟨3709103,3979083⟩,
  ⟨3709040,3979024⟩,
  ⟨3708977,3978965⟩,
  ⟨3708914,3978906⟩,
  ⟨3708851,3978848⟩,
  ⟨3708788,3978789⟩,
  ⟨3708725,3978730⟩,
  ⟨3708662,3978671⟩,
  ⟨3708599,3978612⟩,
  ⟨3708536,3978554⟩,
  ⟨3708473,3978495⟩,
  ⟨3708410,3978436⟩
]

theorem screenA322300Block08064_08096 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08064 screenA322300Boundary08096 screenA322300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8064 screenA322300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08096_08128 : List CellEndpoint := [
  ⟨3708347,3978377⟩,
  ⟨3708284,3978319⟩,
  ⟨3708221,3978260⟩,
  ⟨3708159,3978201⟩,
  ⟨3708096,3978143⟩,
  ⟨3708033,3978084⟩,
  ⟨3707970,3978025⟩,
  ⟨3707907,3977966⟩,
  ⟨3707844,3977908⟩,
  ⟨3707781,3977849⟩,
  ⟨3707718,3977790⟩,
  ⟨3707655,3977732⟩,
  ⟨3707593,3977673⟩,
  ⟨3707530,3977614⟩,
  ⟨3707467,3977556⟩,
  ⟨3707404,3977497⟩,
  ⟨3707341,3977438⟩,
  ⟨3707278,3977380⟩,
  ⟨3707216,3977321⟩,
  ⟨3707153,3977262⟩,
  ⟨3707090,3977204⟩,
  ⟨3707027,3977145⟩,
  ⟨3706964,3977087⟩,
  ⟨3706902,3977028⟩,
  ⟨3706839,3976969⟩,
  ⟨3706776,3976911⟩,
  ⟨3706713,3976852⟩,
  ⟨3706650,3976794⟩,
  ⟨3706588,3976735⟩,
  ⟨3706525,3976676⟩,
  ⟨3706462,3976618⟩,
  ⟨3706399,3976559⟩
]

theorem screenA322300Block08096_08128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08096 screenA322300Boundary08128 screenA322300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8096 screenA322300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08128_08160 : List CellEndpoint := [
  ⟨3706337,3976501⟩,
  ⟨3706274,3976442⟩,
  ⟨3706211,3976384⟩,
  ⟨3706149,3976325⟩,
  ⟨3706086,3976267⟩,
  ⟨3706023,3976208⟩,
  ⟨3705960,3976150⟩,
  ⟨3705898,3976091⟩,
  ⟨3705835,3976033⟩,
  ⟨3705772,3975974⟩,
  ⟨3705710,3975916⟩,
  ⟨3705647,3975857⟩,
  ⟨3705584,3975799⟩,
  ⟨3705522,3975740⟩,
  ⟨3705459,3975682⟩,
  ⟨3705397,3975623⟩,
  ⟨3705334,3975565⟩,
  ⟨3705271,3975507⟩,
  ⟨3705209,3975448⟩,
  ⟨3705146,3975390⟩,
  ⟨3705083,3975331⟩,
  ⟨3705021,3975273⟩,
  ⟨3704958,3975214⟩,
  ⟨3704896,3975156⟩,
  ⟨3704833,3975098⟩,
  ⟨3704771,3975039⟩,
  ⟨3704708,3974981⟩,
  ⟨3704645,3974923⟩,
  ⟨3704583,3974864⟩,
  ⟨3704520,3974806⟩,
  ⟨3704458,3974747⟩,
  ⟨3704395,3974689⟩
]

theorem screenA322300Block08128_08160 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08128 screenA322300Boundary08160 screenA322300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8128 screenA322300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08160_08192 : List CellEndpoint := [
  ⟨3704333,3974631⟩,
  ⟨3704270,3974572⟩,
  ⟨3704208,3974514⟩,
  ⟨3704145,3974456⟩,
  ⟨3704083,3974397⟩,
  ⟨3704020,3974339⟩,
  ⟨3703958,3974281⟩,
  ⟨3703895,3974223⟩,
  ⟨3703833,3974164⟩,
  ⟨3703770,3974106⟩,
  ⟨3703708,3974048⟩,
  ⟨3703646,3973989⟩,
  ⟨3703583,3973931⟩,
  ⟨3703521,3973873⟩,
  ⟨3703458,3973815⟩,
  ⟨3703396,3973756⟩,
  ⟨3703333,3973698⟩,
  ⟨3703271,3973640⟩,
  ⟨3703209,3973582⟩,
  ⟨3703146,3973524⟩,
  ⟨3703084,3973465⟩,
  ⟨3703022,3973407⟩,
  ⟨3702959,3973349⟩,
  ⟨3702897,3973291⟩,
  ⟨3702834,3973233⟩,
  ⟨3702772,3973174⟩,
  ⟨3702710,3973116⟩,
  ⟨3702647,3973058⟩,
  ⟨3702585,3973000⟩,
  ⟨3702523,3972942⟩,
  ⟨3702460,3972884⟩,
  ⟨3702398,3972825⟩
]

theorem screenA322300Block08160_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08160 screenA322300Boundary08192 screenA322300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8160 screenA322300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows07680_07744 : List CellEndpoint := screenA322300Rows07680_07712++screenA322300Rows07712_07744
theorem screenA322300Block07680_07744 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07680 screenA322300Boundary07744 screenA322300Rows07680_07744 :=
  screenA322300Block07680_07712.append screenA322300Block07712_07744

def screenA322300Rows07744_07808 : List CellEndpoint := screenA322300Rows07744_07776++screenA322300Rows07776_07808
theorem screenA322300Block07744_07808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07744 screenA322300Boundary07808 screenA322300Rows07744_07808 :=
  screenA322300Block07744_07776.append screenA322300Block07776_07808

def screenA322300Rows07680_07808 : List CellEndpoint := screenA322300Rows07680_07744++screenA322300Rows07744_07808
theorem screenA322300Block07680_07808 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07680 screenA322300Boundary07808 screenA322300Rows07680_07808 :=
  screenA322300Block07680_07744.append screenA322300Block07744_07808

def screenA322300Rows07808_07872 : List CellEndpoint := screenA322300Rows07808_07840++screenA322300Rows07840_07872
theorem screenA322300Block07808_07872 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07808 screenA322300Boundary07872 screenA322300Rows07808_07872 :=
  screenA322300Block07808_07840.append screenA322300Block07840_07872

def screenA322300Rows07872_07936 : List CellEndpoint := screenA322300Rows07872_07904++screenA322300Rows07904_07936
theorem screenA322300Block07872_07936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07872 screenA322300Boundary07936 screenA322300Rows07872_07936 :=
  screenA322300Block07872_07904.append screenA322300Block07904_07936

def screenA322300Rows07808_07936 : List CellEndpoint := screenA322300Rows07808_07872++screenA322300Rows07872_07936
theorem screenA322300Block07808_07936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07808 screenA322300Boundary07936 screenA322300Rows07808_07936 :=
  screenA322300Block07808_07872.append screenA322300Block07872_07936

def screenA322300Rows07680_07936 : List CellEndpoint := screenA322300Rows07680_07808++screenA322300Rows07808_07936
theorem screenA322300Block07680_07936 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07680 screenA322300Boundary07936 screenA322300Rows07680_07936 :=
  screenA322300Block07680_07808.append screenA322300Block07808_07936

def screenA322300Rows07936_08000 : List CellEndpoint := screenA322300Rows07936_07968++screenA322300Rows07968_08000
theorem screenA322300Block07936_08000 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07936 screenA322300Boundary08000 screenA322300Rows07936_08000 :=
  screenA322300Block07936_07968.append screenA322300Block07968_08000

def screenA322300Rows08000_08064 : List CellEndpoint := screenA322300Rows08000_08032++screenA322300Rows08032_08064
theorem screenA322300Block08000_08064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08000 screenA322300Boundary08064 screenA322300Rows08000_08064 :=
  screenA322300Block08000_08032.append screenA322300Block08032_08064

def screenA322300Rows07936_08064 : List CellEndpoint := screenA322300Rows07936_08000++screenA322300Rows08000_08064
theorem screenA322300Block07936_08064 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07936 screenA322300Boundary08064 screenA322300Rows07936_08064 :=
  screenA322300Block07936_08000.append screenA322300Block08000_08064

def screenA322300Rows08064_08128 : List CellEndpoint := screenA322300Rows08064_08096++screenA322300Rows08096_08128
theorem screenA322300Block08064_08128 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08064 screenA322300Boundary08128 screenA322300Rows08064_08128 :=
  screenA322300Block08064_08096.append screenA322300Block08096_08128

def screenA322300Rows08128_08192 : List CellEndpoint := screenA322300Rows08128_08160++screenA322300Rows08160_08192
theorem screenA322300Block08128_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08128 screenA322300Boundary08192 screenA322300Rows08128_08192 :=
  screenA322300Block08128_08160.append screenA322300Block08160_08192

def screenA322300Rows08064_08192 : List CellEndpoint := screenA322300Rows08064_08128++screenA322300Rows08128_08192
theorem screenA322300Block08064_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08064 screenA322300Boundary08192 screenA322300Rows08064_08192 :=
  screenA322300Block08064_08128.append screenA322300Block08128_08192

def screenA322300Rows07936_08192 : List CellEndpoint := screenA322300Rows07936_08064++screenA322300Rows08064_08192
theorem screenA322300Block07936_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07936 screenA322300Boundary08192 screenA322300Rows07936_08192 :=
  screenA322300Block07936_08064.append screenA322300Block08064_08192

def screenA322300Rows07680_08192 : List CellEndpoint := screenA322300Rows07680_07936++screenA322300Rows07936_08192
theorem screenA322300Block07680_08192 : GridCertificateBlock screenA322300Parameters screenA322300Boundary07680 screenA322300Boundary08192 screenA322300Rows07680_08192 :=
  screenA322300Block07680_07936.append screenA322300Block07936_08192

end V8.RealModel.ScreenGrid
