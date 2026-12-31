import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows07168_07200 : List CellEndpoint := [
  ⟨3721089,3990093⟩,
  ⟨3721018,3990027⟩,
  ⟨3720947,3989961⟩,
  ⟨3720877,3989895⟩,
  ⟨3720806,3989829⟩,
  ⟨3720736,3989763⟩,
  ⟨3720665,3989696⟩,
  ⟨3720594,3989630⟩,
  ⟨3720524,3989564⟩,
  ⟨3720453,3989498⟩,
  ⟨3720383,3989432⟩,
  ⟨3720312,3989366⟩,
  ⟨3720241,3989300⟩,
  ⟨3720171,3989234⟩,
  ⟨3720100,3989168⟩,
  ⟨3720030,3989102⟩,
  ⟨3719959,3989036⟩,
  ⟨3719889,3988970⟩,
  ⟨3719818,3988904⟩,
  ⟨3719748,3988837⟩,
  ⟨3719677,3988771⟩,
  ⟨3719607,3988705⟩,
  ⟨3719536,3988639⟩,
  ⟨3719466,3988573⟩,
  ⟨3719395,3988507⟩,
  ⟨3719325,3988441⟩,
  ⟨3719255,3988376⟩,
  ⟨3719184,3988310⟩,
  ⟨3719114,3988244⟩,
  ⟨3719043,3988178⟩,
  ⟨3718973,3988112⟩,
  ⟨3718903,3988046⟩
]

theorem screenA268900Block07168_07200 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07168 screenA268900Boundary07200 screenA268900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7168 screenA268900Rows07168_07200 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07200_07232 : List CellEndpoint := [
  ⟨3718832,3987980⟩,
  ⟨3718762,3987914⟩,
  ⟨3718691,3987848⟩,
  ⟨3718621,3987782⟩,
  ⟨3718551,3987716⟩,
  ⟨3718480,3987650⟩,
  ⟨3718410,3987585⟩,
  ⟨3718340,3987519⟩,
  ⟨3718269,3987453⟩,
  ⟨3718199,3987387⟩,
  ⟨3718129,3987321⟩,
  ⟨3718059,3987255⟩,
  ⟨3717988,3987189⟩,
  ⟨3717918,3987124⟩,
  ⟨3717848,3987058⟩,
  ⟨3717777,3986992⟩,
  ⟨3717707,3986926⟩,
  ⟨3717637,3986861⟩,
  ⟨3717567,3986795⟩,
  ⟨3717496,3986729⟩,
  ⟨3717426,3986663⟩,
  ⟨3717356,3986597⟩,
  ⟨3717286,3986532⟩,
  ⟨3717216,3986466⟩,
  ⟨3717145,3986400⟩,
  ⟨3717075,3986335⟩,
  ⟨3717005,3986269⟩,
  ⟨3716935,3986203⟩,
  ⟨3716865,3986137⟩,
  ⟨3716795,3986072⟩,
  ⟨3716724,3986006⟩,
  ⟨3716654,3985940⟩
]

theorem screenA268900Block07200_07232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07200 screenA268900Boundary07232 screenA268900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7200 screenA268900Rows07200_07232 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07232_07264 : List CellEndpoint := [
  ⟨3716584,3985875⟩,
  ⟨3716514,3985809⟩,
  ⟨3716444,3985743⟩,
  ⟨3716374,3985678⟩,
  ⟨3716304,3985612⟩,
  ⟨3716234,3985547⟩,
  ⟨3716164,3985481⟩,
  ⟨3716094,3985415⟩,
  ⟨3716024,3985350⟩,
  ⟨3715954,3985284⟩,
  ⟨3715884,3985219⟩,
  ⟨3715813,3985153⟩,
  ⟨3715743,3985087⟩,
  ⟨3715673,3985022⟩,
  ⟨3715603,3984956⟩,
  ⟨3715533,3984891⟩,
  ⟨3715463,3984825⟩,
  ⟨3715394,3984760⟩,
  ⟨3715324,3984694⟩,
  ⟨3715254,3984629⟩,
  ⟨3715184,3984563⟩,
  ⟨3715114,3984498⟩,
  ⟨3715044,3984432⟩,
  ⟨3714974,3984367⟩,
  ⟨3714904,3984301⟩,
  ⟨3714834,3984236⟩,
  ⟨3714764,3984170⟩,
  ⟨3714694,3984105⟩,
  ⟨3714624,3984040⟩,
  ⟨3714554,3983974⟩,
  ⟨3714485,3983909⟩,
  ⟨3714415,3983843⟩
]

theorem screenA268900Block07232_07264 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07232 screenA268900Boundary07264 screenA268900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7232 screenA268900Rows07232_07264 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07264_07296 : List CellEndpoint := [
  ⟨3714345,3983778⟩,
  ⟨3714275,3983713⟩,
  ⟨3714205,3983647⟩,
  ⟨3714135,3983582⟩,
  ⟨3714066,3983516⟩,
  ⟨3713996,3983451⟩,
  ⟨3713926,3983386⟩,
  ⟨3713856,3983320⟩,
  ⟨3713786,3983255⟩,
  ⟨3713717,3983190⟩,
  ⟨3713647,3983124⟩,
  ⟨3713577,3983059⟩,
  ⟨3713507,3982994⟩,
  ⟨3713438,3982928⟩,
  ⟨3713368,3982863⟩,
  ⟨3713298,3982798⟩,
  ⟨3713228,3982733⟩,
  ⟨3713159,3982667⟩,
  ⟨3713089,3982602⟩,
  ⟨3713019,3982537⟩,
  ⟨3712950,3982472⟩,
  ⟨3712880,3982406⟩,
  ⟨3712810,3982341⟩,
  ⟨3712741,3982276⟩,
  ⟨3712671,3982211⟩,
  ⟨3712601,3982146⟩,
  ⟨3712532,3982080⟩,
  ⟨3712462,3982015⟩,
  ⟨3712392,3981950⟩,
  ⟨3712323,3981885⟩,
  ⟨3712253,3981820⟩,
  ⟨3712184,3981754⟩
]

theorem screenA268900Block07264_07296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07264 screenA268900Boundary07296 screenA268900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7264 screenA268900Rows07264_07296 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07296_07328 : List CellEndpoint := [
  ⟨3712114,3981689⟩,
  ⟨3712044,3981624⟩,
  ⟨3711975,3981559⟩,
  ⟨3711905,3981494⟩,
  ⟨3711836,3981429⟩,
  ⟨3711766,3981364⟩,
  ⟨3711697,3981299⟩,
  ⟨3711627,3981234⟩,
  ⟨3711558,3981168⟩,
  ⟨3711488,3981103⟩,
  ⟨3711419,3981038⟩,
  ⟨3711349,3980973⟩,
  ⟨3711280,3980908⟩,
  ⟨3711210,3980843⟩,
  ⟨3711141,3980778⟩,
  ⟨3711071,3980713⟩,
  ⟨3711002,3980648⟩,
  ⟨3710932,3980583⟩,
  ⟨3710863,3980518⟩,
  ⟨3710793,3980453⟩,
  ⟨3710724,3980388⟩,
  ⟨3710655,3980323⟩,
  ⟨3710585,3980258⟩,
  ⟨3710516,3980193⟩,
  ⟨3710446,3980128⟩,
  ⟨3710377,3980063⟩,
  ⟨3710308,3979998⟩,
  ⟨3710238,3979933⟩,
  ⟨3710169,3979869⟩,
  ⟨3710100,3979804⟩,
  ⟨3710030,3979739⟩,
  ⟨3709961,3979674⟩
]

theorem screenA268900Block07296_07328 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07296 screenA268900Boundary07328 screenA268900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7296 screenA268900Rows07296_07328 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07328_07360 : List CellEndpoint := [
  ⟨3709892,3979609⟩,
  ⟨3709822,3979544⟩,
  ⟨3709753,3979479⟩,
  ⟨3709684,3979414⟩,
  ⟨3709614,3979349⟩,
  ⟨3709545,3979285⟩,
  ⟨3709476,3979220⟩,
  ⟨3709406,3979155⟩,
  ⟨3709337,3979090⟩,
  ⟨3709268,3979025⟩,
  ⟨3709199,3978960⟩,
  ⟨3709129,3978896⟩,
  ⟨3709060,3978831⟩,
  ⟨3708991,3978766⟩,
  ⟨3708922,3978701⟩,
  ⟨3708853,3978636⟩,
  ⟨3708783,3978572⟩,
  ⟨3708714,3978507⟩,
  ⟨3708645,3978442⟩,
  ⟨3708576,3978377⟩,
  ⟨3708507,3978313⟩,
  ⟨3708438,3978248⟩,
  ⟨3708368,3978183⟩,
  ⟨3708299,3978119⟩,
  ⟨3708230,3978054⟩,
  ⟨3708161,3977989⟩,
  ⟨3708092,3977924⟩,
  ⟨3708023,3977860⟩,
  ⟨3707954,3977795⟩,
  ⟨3707885,3977730⟩,
  ⟨3707815,3977666⟩,
  ⟨3707746,3977601⟩
]

theorem screenA268900Block07328_07360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07328 screenA268900Boundary07360 screenA268900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7328 screenA268900Rows07328_07360 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07360_07392 : List CellEndpoint := [
  ⟨3707677,3977537⟩,
  ⟨3707608,3977472⟩,
  ⟨3707539,3977407⟩,
  ⟨3707470,3977343⟩,
  ⟨3707401,3977278⟩,
  ⟨3707332,3977213⟩,
  ⟨3707263,3977149⟩,
  ⟨3707194,3977084⟩,
  ⟨3707125,3977020⟩,
  ⟨3707056,3976955⟩,
  ⟨3706987,3976891⟩,
  ⟨3706918,3976826⟩,
  ⟨3706849,3976761⟩,
  ⟨3706780,3976697⟩,
  ⟨3706711,3976632⟩,
  ⟨3706642,3976568⟩,
  ⟨3706573,3976503⟩,
  ⟨3706504,3976439⟩,
  ⟨3706435,3976374⟩,
  ⟨3706367,3976310⟩,
  ⟨3706298,3976245⟩,
  ⟨3706229,3976181⟩,
  ⟨3706160,3976116⟩,
  ⟨3706091,3976052⟩,
  ⟨3706022,3975988⟩,
  ⟨3705953,3975923⟩,
  ⟨3705884,3975859⟩,
  ⟨3705816,3975794⟩,
  ⟨3705747,3975730⟩,
  ⟨3705678,3975665⟩,
  ⟨3705609,3975601⟩,
  ⟨3705540,3975537⟩
]

theorem screenA268900Block07360_07392 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07360 screenA268900Boundary07392 screenA268900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7360 screenA268900Rows07360_07392 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07392_07424 : List CellEndpoint := [
  ⟨3705471,3975472⟩,
  ⟨3705403,3975408⟩,
  ⟨3705334,3975343⟩,
  ⟨3705265,3975279⟩,
  ⟨3705196,3975215⟩,
  ⟨3705127,3975150⟩,
  ⟨3705059,3975086⟩,
  ⟨3704990,3975022⟩,
  ⟨3704921,3974957⟩,
  ⟨3704852,3974893⟩,
  ⟨3704784,3974829⟩,
  ⟨3704715,3974764⟩,
  ⟨3704646,3974700⟩,
  ⟨3704578,3974636⟩,
  ⟨3704509,3974572⟩,
  ⟨3704440,3974507⟩,
  ⟨3704371,3974443⟩,
  ⟨3704303,3974379⟩,
  ⟨3704234,3974315⟩,
  ⟨3704165,3974250⟩,
  ⟨3704097,3974186⟩,
  ⟨3704028,3974122⟩,
  ⟨3703959,3974058⟩,
  ⟨3703891,3973993⟩,
  ⟨3703822,3973929⟩,
  ⟨3703754,3973865⟩,
  ⟨3703685,3973801⟩,
  ⟨3703616,3973737⟩,
  ⟨3703548,3973672⟩,
  ⟨3703479,3973608⟩,
  ⟨3703411,3973544⟩,
  ⟨3703342,3973480⟩
]

theorem screenA268900Block07392_07424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07392 screenA268900Boundary07424 screenA268900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7392 screenA268900Rows07392_07424 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07168_07232 : List CellEndpoint := screenA268900Rows07168_07200++screenA268900Rows07200_07232
theorem screenA268900Block07168_07232 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07168 screenA268900Boundary07232 screenA268900Rows07168_07232 :=
  screenA268900Block07168_07200.append screenA268900Block07200_07232

def screenA268900Rows07232_07296 : List CellEndpoint := screenA268900Rows07232_07264++screenA268900Rows07264_07296
theorem screenA268900Block07232_07296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07232 screenA268900Boundary07296 screenA268900Rows07232_07296 :=
  screenA268900Block07232_07264.append screenA268900Block07264_07296

def screenA268900Rows07168_07296 : List CellEndpoint := screenA268900Rows07168_07232++screenA268900Rows07232_07296
theorem screenA268900Block07168_07296 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07168 screenA268900Boundary07296 screenA268900Rows07168_07296 :=
  screenA268900Block07168_07232.append screenA268900Block07232_07296

def screenA268900Rows07296_07360 : List CellEndpoint := screenA268900Rows07296_07328++screenA268900Rows07328_07360
theorem screenA268900Block07296_07360 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07296 screenA268900Boundary07360 screenA268900Rows07296_07360 :=
  screenA268900Block07296_07328.append screenA268900Block07328_07360

def screenA268900Rows07360_07424 : List CellEndpoint := screenA268900Rows07360_07392++screenA268900Rows07392_07424
theorem screenA268900Block07360_07424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07360 screenA268900Boundary07424 screenA268900Rows07360_07424 :=
  screenA268900Block07360_07392.append screenA268900Block07392_07424

def screenA268900Rows07296_07424 : List CellEndpoint := screenA268900Rows07296_07360++screenA268900Rows07360_07424
theorem screenA268900Block07296_07424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07296 screenA268900Boundary07424 screenA268900Rows07296_07424 :=
  screenA268900Block07296_07360.append screenA268900Block07360_07424

def screenA268900Rows07168_07424 : List CellEndpoint := screenA268900Rows07168_07296++screenA268900Rows07296_07424
theorem screenA268900Block07168_07424 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07168 screenA268900Boundary07424 screenA268900Rows07168_07424 :=
  screenA268900Block07168_07296.append screenA268900Block07296_07424

end V8.RealModel.ScreenGrid
