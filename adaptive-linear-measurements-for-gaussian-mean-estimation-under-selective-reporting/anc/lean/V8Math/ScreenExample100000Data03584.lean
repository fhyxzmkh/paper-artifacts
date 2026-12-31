import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows03584_03616 : List CellEndpoint := [
  ⟨3807008,4070771⟩,
  ⟨3806870,4070641⟩,
  ⟨3806732,4070511⟩,
  ⟨3806594,4070381⟩,
  ⟨3806456,4070251⟩,
  ⟨3806318,4070121⟩,
  ⟨3806180,4069991⟩,
  ⟨3806042,4069862⟩,
  ⟨3805904,4069732⟩,
  ⟨3805767,4069602⟩,
  ⟨3805629,4069472⟩,
  ⟨3805491,4069343⟩,
  ⟨3805354,4069213⟩,
  ⟨3805216,4069084⟩,
  ⟨3805078,4068954⟩,
  ⟨3804941,4068825⟩,
  ⟨3804803,4068695⟩,
  ⟨3804666,4068566⟩,
  ⟨3804528,4068436⟩,
  ⟨3804391,4068307⟩,
  ⟨3804254,4068177⟩,
  ⟨3804116,4068048⟩,
  ⟨3803979,4067919⟩,
  ⟨3803842,4067790⟩,
  ⟨3803704,4067660⟩,
  ⟨3803567,4067531⟩,
  ⟨3803430,4067402⟩,
  ⟨3803293,4067273⟩,
  ⟨3803156,4067144⟩,
  ⟨3803019,4067015⟩,
  ⟨3802882,4066886⟩,
  ⟨3802745,4066757⟩
]

theorem screenExample100000Block03584_03616 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03584 screenExample100000Boundary03616 screenExample100000Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3584 screenExample100000Rows03584_03616 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03616_03648 : List CellEndpoint := [
  ⟨3802608,4066628⟩,
  ⟨3802471,4066499⟩,
  ⟨3802334,4066370⟩,
  ⟨3802197,4066241⟩,
  ⟨3802060,4066112⟩,
  ⟨3801923,4065983⟩,
  ⟨3801786,4065855⟩,
  ⟨3801650,4065726⟩,
  ⟨3801513,4065597⟩,
  ⟨3801376,4065468⟩,
  ⟨3801240,4065340⟩,
  ⟨3801103,4065211⟩,
  ⟨3800967,4065083⟩,
  ⟨3800830,4064954⟩,
  ⟨3800693,4064826⟩,
  ⟨3800557,4064697⟩,
  ⟨3800421,4064569⟩,
  ⟨3800284,4064440⟩,
  ⟨3800148,4064312⟩,
  ⟨3800011,4064183⟩,
  ⟨3799875,4064055⟩,
  ⟨3799739,4063927⟩,
  ⟨3799603,4063798⟩,
  ⟨3799466,4063670⟩,
  ⟨3799330,4063542⟩,
  ⟨3799194,4063414⟩,
  ⟨3799058,4063286⟩,
  ⟨3798922,4063158⟩,
  ⟨3798786,4063030⟩,
  ⟨3798650,4062901⟩,
  ⟨3798514,4062773⟩,
  ⟨3798378,4062645⟩
]

theorem screenExample100000Block03616_03648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03616 screenExample100000Boundary03648 screenExample100000Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3616 screenExample100000Rows03616_03648 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03648_03680 : List CellEndpoint := [
  ⟨3798242,4062518⟩,
  ⟨3798106,4062390⟩,
  ⟨3797970,4062262⟩,
  ⟨3797834,4062134⟩,
  ⟨3797699,4062006⟩,
  ⟨3797563,4061878⟩,
  ⟨3797427,4061750⟩,
  ⟨3797291,4061623⟩,
  ⟨3797156,4061495⟩,
  ⟨3797020,4061367⟩,
  ⟨3796885,4061240⟩,
  ⟨3796749,4061112⟩,
  ⟨3796614,4060985⟩,
  ⟨3796478,4060857⟩,
  ⟨3796343,4060729⟩,
  ⟨3796207,4060602⟩,
  ⟨3796072,4060475⟩,
  ⟨3795936,4060347⟩,
  ⟨3795801,4060220⟩,
  ⟨3795666,4060092⟩,
  ⟨3795531,4059965⟩,
  ⟨3795395,4059838⟩,
  ⟨3795260,4059710⟩,
  ⟨3795125,4059583⟩,
  ⟨3794990,4059456⟩,
  ⟨3794855,4059329⟩,
  ⟨3794720,4059202⟩,
  ⟨3794585,4059075⟩,
  ⟨3794450,4058947⟩,
  ⟨3794315,4058820⟩,
  ⟨3794180,4058693⟩,
  ⟨3794045,4058566⟩
]

theorem screenExample100000Block03648_03680 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03648 screenExample100000Boundary03680 screenExample100000Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3648 screenExample100000Rows03648_03680 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03680_03712 : List CellEndpoint := [
  ⟨3793910,4058439⟩,
  ⟨3793775,4058313⟩,
  ⟨3793640,4058186⟩,
  ⟨3793505,4058059⟩,
  ⟨3793371,4057932⟩,
  ⟨3793236,4057805⟩,
  ⟨3793101,4057678⟩,
  ⟨3792967,4057552⟩,
  ⟨3792832,4057425⟩,
  ⟨3792698,4057298⟩,
  ⟨3792563,4057172⟩,
  ⟨3792428,4057045⟩,
  ⟨3792294,4056918⟩,
  ⟨3792159,4056792⟩,
  ⟨3792025,4056665⟩,
  ⟨3791891,4056539⟩,
  ⟨3791756,4056412⟩,
  ⟨3791622,4056286⟩,
  ⟨3791488,4056160⟩,
  ⟨3791353,4056033⟩,
  ⟨3791219,4055907⟩,
  ⟨3791085,4055781⟩,
  ⟨3790951,4055654⟩,
  ⟨3790817,4055528⟩,
  ⟨3790683,4055402⟩,
  ⟨3790549,4055276⟩,
  ⟨3790415,4055149⟩,
  ⟨3790281,4055023⟩,
  ⟨3790147,4054897⟩,
  ⟨3790013,4054771⟩,
  ⟨3789879,4054645⟩,
  ⟨3789745,4054519⟩
]

theorem screenExample100000Block03680_03712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03680 screenExample100000Boundary03712 screenExample100000Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3680 screenExample100000Rows03680_03712 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03712_03744 : List CellEndpoint := [
  ⟨3789611,4054393⟩,
  ⟨3789477,4054267⟩,
  ⟨3789343,4054141⟩,
  ⟨3789210,4054015⟩,
  ⟨3789076,4053890⟩,
  ⟨3788942,4053764⟩,
  ⟨3788809,4053638⟩,
  ⟨3788675,4053512⟩,
  ⟨3788541,4053386⟩,
  ⟨3788408,4053261⟩,
  ⟨3788274,4053135⟩,
  ⟨3788141,4053009⟩,
  ⟨3788007,4052884⟩,
  ⟨3787874,4052758⟩,
  ⟨3787740,4052633⟩,
  ⟨3787607,4052507⟩,
  ⟨3787474,4052382⟩,
  ⟨3787340,4052256⟩,
  ⟨3787207,4052131⟩,
  ⟨3787074,4052005⟩,
  ⟨3786941,4051880⟩,
  ⟨3786807,4051755⟩,
  ⟨3786674,4051629⟩,
  ⟨3786541,4051504⟩,
  ⟨3786408,4051379⟩,
  ⟨3786275,4051254⟩,
  ⟨3786142,4051128⟩,
  ⟨3786009,4051003⟩,
  ⟨3785876,4050878⟩,
  ⟨3785743,4050753⟩,
  ⟨3785610,4050628⟩,
  ⟨3785477,4050503⟩
]

theorem screenExample100000Block03712_03744 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03712 screenExample100000Boundary03744 screenExample100000Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3712 screenExample100000Rows03712_03744 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03744_03776 : List CellEndpoint := [
  ⟨3785345,4050378⟩,
  ⟨3785212,4050253⟩,
  ⟨3785079,4050128⟩,
  ⟨3784946,4050003⟩,
  ⟨3784814,4049878⟩,
  ⟨3784681,4049753⟩,
  ⟨3784548,4049628⟩,
  ⟨3784416,4049504⟩,
  ⟨3784283,4049379⟩,
  ⟨3784150,4049254⟩,
  ⟨3784018,4049129⟩,
  ⟨3783885,4049005⟩,
  ⟨3783753,4048880⟩,
  ⟨3783620,4048755⟩,
  ⟨3783488,4048631⟩,
  ⟨3783356,4048506⟩,
  ⟨3783223,4048382⟩,
  ⟨3783091,4048257⟩,
  ⟨3782959,4048133⟩,
  ⟨3782827,4048008⟩,
  ⟨3782694,4047884⟩,
  ⟨3782562,4047760⟩,
  ⟨3782430,4047635⟩,
  ⟨3782298,4047511⟩,
  ⟨3782166,4047387⟩,
  ⟨3782034,4047262⟩,
  ⟨3781902,4047138⟩,
  ⟨3781770,4047014⟩,
  ⟨3781638,4046890⟩,
  ⟨3781506,4046765⟩,
  ⟨3781374,4046641⟩,
  ⟨3781242,4046517⟩
]

theorem screenExample100000Block03744_03776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03744 screenExample100000Boundary03776 screenExample100000Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3744 screenExample100000Rows03744_03776 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03776_03808 : List CellEndpoint := [
  ⟨3781110,4046393⟩,
  ⟨3780978,4046269⟩,
  ⟨3780847,4046145⟩,
  ⟨3780715,4046021⟩,
  ⟨3780583,4045897⟩,
  ⟨3780451,4045773⟩,
  ⟨3780320,4045649⟩,
  ⟨3780188,4045526⟩,
  ⟨3780056,4045402⟩,
  ⟨3779925,4045278⟩,
  ⟨3779793,4045154⟩,
  ⟨3779662,4045030⟩,
  ⟨3779530,4044907⟩,
  ⟨3779399,4044783⟩,
  ⟨3779268,4044659⟩,
  ⟨3779136,4044536⟩,
  ⟨3779005,4044412⟩,
  ⟨3778873,4044289⟩,
  ⟨3778742,4044165⟩,
  ⟨3778611,4044042⟩,
  ⟨3778480,4043918⟩,
  ⟨3778348,4043795⟩,
  ⟨3778217,4043671⟩,
  ⟨3778086,4043548⟩,
  ⟨3777955,4043425⟩,
  ⟨3777824,4043301⟩,
  ⟨3777693,4043178⟩,
  ⟨3777562,4043055⟩,
  ⟨3777431,4042931⟩,
  ⟨3777300,4042808⟩,
  ⟨3777169,4042685⟩,
  ⟨3777038,4042562⟩
]

theorem screenExample100000Block03776_03808 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03776 screenExample100000Boundary03808 screenExample100000Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3776 screenExample100000Rows03776_03808 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03808_03840 : List CellEndpoint := [
  ⟨3776907,4042439⟩,
  ⟨3776776,4042316⟩,
  ⟨3776646,4042193⟩,
  ⟨3776515,4042070⟩,
  ⟨3776384,4041946⟩,
  ⟨3776253,4041824⟩,
  ⟨3776123,4041701⟩,
  ⟨3775992,4041578⟩,
  ⟨3775861,4041455⟩,
  ⟨3775731,4041332⟩,
  ⟨3775600,4041209⟩,
  ⟨3775470,4041086⟩,
  ⟨3775339,4040963⟩,
  ⟨3775209,4040841⟩,
  ⟨3775078,4040718⟩,
  ⟨3774948,4040595⟩,
  ⟨3774817,4040473⟩,
  ⟨3774687,4040350⟩,
  ⟨3774557,4040227⟩,
  ⟨3774426,4040105⟩,
  ⟨3774296,4039982⟩,
  ⟨3774166,4039860⟩,
  ⟨3774036,4039737⟩,
  ⟨3773906,4039615⟩,
  ⟨3773775,4039492⟩,
  ⟨3773645,4039370⟩,
  ⟨3773515,4039248⟩,
  ⟨3773385,4039125⟩,
  ⟨3773255,4039003⟩,
  ⟨3773125,4038881⟩,
  ⟨3772995,4038758⟩,
  ⟨3772865,4038636⟩
]

theorem screenExample100000Block03808_03840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03808 screenExample100000Boundary03840 screenExample100000Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 3808 screenExample100000Rows03808_03840 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows03584_03648 : List CellEndpoint := screenExample100000Rows03584_03616++screenExample100000Rows03616_03648
theorem screenExample100000Block03584_03648 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03584 screenExample100000Boundary03648 screenExample100000Rows03584_03648 :=
  screenExample100000Block03584_03616.append screenExample100000Block03616_03648

def screenExample100000Rows03648_03712 : List CellEndpoint := screenExample100000Rows03648_03680++screenExample100000Rows03680_03712
theorem screenExample100000Block03648_03712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03648 screenExample100000Boundary03712 screenExample100000Rows03648_03712 :=
  screenExample100000Block03648_03680.append screenExample100000Block03680_03712

def screenExample100000Rows03584_03712 : List CellEndpoint := screenExample100000Rows03584_03648++screenExample100000Rows03648_03712
theorem screenExample100000Block03584_03712 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03584 screenExample100000Boundary03712 screenExample100000Rows03584_03712 :=
  screenExample100000Block03584_03648.append screenExample100000Block03648_03712

def screenExample100000Rows03712_03776 : List CellEndpoint := screenExample100000Rows03712_03744++screenExample100000Rows03744_03776
theorem screenExample100000Block03712_03776 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03712 screenExample100000Boundary03776 screenExample100000Rows03712_03776 :=
  screenExample100000Block03712_03744.append screenExample100000Block03744_03776

def screenExample100000Rows03776_03840 : List CellEndpoint := screenExample100000Rows03776_03808++screenExample100000Rows03808_03840
theorem screenExample100000Block03776_03840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03776 screenExample100000Boundary03840 screenExample100000Rows03776_03840 :=
  screenExample100000Block03776_03808.append screenExample100000Block03808_03840

def screenExample100000Rows03712_03840 : List CellEndpoint := screenExample100000Rows03712_03776++screenExample100000Rows03776_03840
theorem screenExample100000Block03712_03840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03712 screenExample100000Boundary03840 screenExample100000Rows03712_03840 :=
  screenExample100000Block03712_03776.append screenExample100000Block03776_03840

def screenExample100000Rows03584_03840 : List CellEndpoint := screenExample100000Rows03584_03712++screenExample100000Rows03712_03840
theorem screenExample100000Block03584_03840 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary03584 screenExample100000Boundary03840 screenExample100000Rows03584_03840 :=
  screenExample100000Block03584_03712.append screenExample100000Block03712_03840

end V8.RealModel.ScreenGrid
