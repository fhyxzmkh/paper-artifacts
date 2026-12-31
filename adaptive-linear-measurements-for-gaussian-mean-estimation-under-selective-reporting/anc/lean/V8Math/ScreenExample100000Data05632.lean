import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows05632_05664 : List CellEndpoint := [
  ⟨3577030,3855041⟩,
  ⟨3576936,3854954⟩,
  ⟨3576843,3854867⟩,
  ⟨3576750,3854780⟩,
  ⟨3576657,3854694⟩,
  ⟨3576564,3854607⟩,
  ⟨3576471,3854520⟩,
  ⟨3576378,3854433⟩,
  ⟨3576285,3854346⟩,
  ⟨3576193,3854260⟩,
  ⟨3576100,3854173⟩,
  ⟨3576007,3854086⟩,
  ⟨3575914,3853999⟩,
  ⟨3575821,3853913⟩,
  ⟨3575728,3853826⟩,
  ⟨3575635,3853739⟩,
  ⟨3575542,3853653⟩,
  ⟨3575449,3853566⟩,
  ⟨3575357,3853479⟩,
  ⟨3575264,3853393⟩,
  ⟨3575171,3853306⟩,
  ⟨3575078,3853220⟩,
  ⟨3574986,3853133⟩,
  ⟨3574893,3853046⟩,
  ⟨3574800,3852960⟩,
  ⟨3574707,3852873⟩,
  ⟨3574615,3852787⟩,
  ⟨3574522,3852700⟩,
  ⟨3574429,3852614⟩,
  ⟨3574337,3852527⟩,
  ⟨3574244,3852441⟩,
  ⟨3574151,3852354⟩
]

theorem screenExample100000Block05632_05664 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05632 screenExample100000Boundary05664 screenExample100000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5632 screenExample100000Rows05632_05664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05664_05696 : List CellEndpoint := [
  ⟨3574059,3852268⟩,
  ⟨3573966,3852181⟩,
  ⟨3573873,3852095⟩,
  ⟨3573781,3852009⟩,
  ⟨3573688,3851922⟩,
  ⟨3573596,3851836⟩,
  ⟨3573503,3851749⟩,
  ⟨3573411,3851663⟩,
  ⟨3573318,3851577⟩,
  ⟨3573226,3851490⟩,
  ⟨3573133,3851404⟩,
  ⟨3573041,3851318⟩,
  ⟨3572948,3851232⟩,
  ⟨3572856,3851145⟩,
  ⟨3572763,3851059⟩,
  ⟨3572671,3850973⟩,
  ⟨3572579,3850887⟩,
  ⟨3572486,3850800⟩,
  ⟨3572394,3850714⟩,
  ⟨3572301,3850628⟩,
  ⟨3572209,3850542⟩,
  ⟨3572117,3850456⟩,
  ⟨3572024,3850369⟩,
  ⟨3571932,3850283⟩,
  ⟨3571840,3850197⟩,
  ⟨3571748,3850111⟩,
  ⟨3571655,3850025⟩,
  ⟨3571563,3849939⟩,
  ⟨3571471,3849853⟩,
  ⟨3571379,3849767⟩,
  ⟨3571286,3849681⟩,
  ⟨3571194,3849595⟩
]

theorem screenExample100000Block05664_05696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05664 screenExample100000Boundary05696 screenExample100000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5664 screenExample100000Rows05664_05696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05696_05728 : List CellEndpoint := [
  ⟨3571102,3849509⟩,
  ⟨3571010,3849423⟩,
  ⟨3570918,3849337⟩,
  ⟨3570826,3849251⟩,
  ⟨3570733,3849165⟩,
  ⟨3570641,3849079⟩,
  ⟨3570549,3848993⟩,
  ⟨3570457,3848907⟩,
  ⟨3570365,3848821⟩,
  ⟨3570273,3848735⟩,
  ⟨3570181,3848649⟩,
  ⟨3570089,3848563⟩,
  ⟨3569997,3848477⟩,
  ⟨3569905,3848392⟩,
  ⟨3569813,3848306⟩,
  ⟨3569721,3848220⟩,
  ⟨3569629,3848134⟩,
  ⟨3569537,3848048⟩,
  ⟨3569445,3847963⟩,
  ⟨3569353,3847877⟩,
  ⟨3569261,3847791⟩,
  ⟨3569170,3847705⟩,
  ⟨3569078,3847620⟩,
  ⟨3568986,3847534⟩,
  ⟨3568894,3847448⟩,
  ⟨3568802,3847363⟩,
  ⟨3568710,3847277⟩,
  ⟨3568619,3847191⟩,
  ⟨3568527,3847106⟩,
  ⟨3568435,3847020⟩,
  ⟨3568343,3846934⟩,
  ⟨3568251,3846849⟩
]

theorem screenExample100000Block05696_05728 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05696 screenExample100000Boundary05728 screenExample100000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5696 screenExample100000Rows05696_05728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05728_05760 : List CellEndpoint := [
  ⟨3568160,3846763⟩,
  ⟨3568068,3846678⟩,
  ⟨3567976,3846592⟩,
  ⟨3567885,3846506⟩,
  ⟨3567793,3846421⟩,
  ⟨3567701,3846335⟩,
  ⟨3567610,3846250⟩,
  ⟨3567518,3846164⟩,
  ⟨3567426,3846079⟩,
  ⟨3567335,3845993⟩,
  ⟨3567243,3845908⟩,
  ⟨3567152,3845823⟩,
  ⟨3567060,3845737⟩,
  ⟨3566968,3845652⟩,
  ⟨3566877,3845566⟩,
  ⟨3566785,3845481⟩,
  ⟨3566694,3845395⟩,
  ⟨3566602,3845310⟩,
  ⟨3566511,3845225⟩,
  ⟨3566419,3845139⟩,
  ⟨3566328,3845054⟩,
  ⟨3566236,3844969⟩,
  ⟨3566145,3844883⟩,
  ⟨3566054,3844798⟩,
  ⟨3565962,3844713⟩,
  ⟨3565871,3844628⟩,
  ⟨3565779,3844542⟩,
  ⟨3565688,3844457⟩,
  ⟨3565597,3844372⟩,
  ⟨3565505,3844287⟩,
  ⟨3565414,3844202⟩,
  ⟨3565323,3844116⟩
]

theorem screenExample100000Block05728_05760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05728 screenExample100000Boundary05760 screenExample100000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5728 screenExample100000Rows05728_05760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05760_05792 : List CellEndpoint := [
  ⟨3565231,3844031⟩,
  ⟨3565140,3843946⟩,
  ⟨3565049,3843861⟩,
  ⟨3564957,3843776⟩,
  ⟨3564866,3843691⟩,
  ⟨3564775,3843606⟩,
  ⟨3564684,3843520⟩,
  ⟨3564593,3843435⟩,
  ⟨3564501,3843350⟩,
  ⟨3564410,3843265⟩,
  ⟨3564319,3843180⟩,
  ⟨3564228,3843095⟩,
  ⟨3564137,3843010⟩,
  ⟨3564046,3842925⟩,
  ⟨3563955,3842840⟩,
  ⟨3563863,3842755⟩,
  ⟨3563772,3842670⟩,
  ⟨3563681,3842585⟩,
  ⟨3563590,3842500⟩,
  ⟨3563499,3842415⟩,
  ⟨3563408,3842331⟩,
  ⟨3563317,3842246⟩,
  ⟨3563226,3842161⟩,
  ⟨3563135,3842076⟩,
  ⟨3563044,3841991⟩,
  ⟨3562953,3841906⟩,
  ⟨3562862,3841821⟩,
  ⟨3562771,3841737⟩,
  ⟨3562680,3841652⟩,
  ⟨3562589,3841567⟩,
  ⟨3562499,3841482⟩,
  ⟨3562408,3841397⟩
]

theorem screenExample100000Block05760_05792 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05760 screenExample100000Boundary05792 screenExample100000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5760 screenExample100000Rows05760_05792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05792_05824 : List CellEndpoint := [
  ⟨3562317,3841313⟩,
  ⟨3562226,3841228⟩,
  ⟨3562135,3841143⟩,
  ⟨3562044,3841058⟩,
  ⟨3561954,3840974⟩,
  ⟨3561863,3840889⟩,
  ⟨3561772,3840804⟩,
  ⟨3561681,3840720⟩,
  ⟨3561590,3840635⟩,
  ⟨3561500,3840550⟩,
  ⟨3561409,3840466⟩,
  ⟨3561318,3840381⟩,
  ⟨3561227,3840297⟩,
  ⟨3561137,3840212⟩,
  ⟨3561046,3840127⟩,
  ⟨3560955,3840043⟩,
  ⟨3560865,3839958⟩,
  ⟨3560774,3839874⟩,
  ⟨3560684,3839789⟩,
  ⟨3560593,3839705⟩,
  ⟨3560502,3839620⟩,
  ⟨3560412,3839536⟩,
  ⟨3560321,3839451⟩,
  ⟨3560231,3839367⟩,
  ⟨3560140,3839282⟩,
  ⟨3560049,3839198⟩,
  ⟨3559959,3839114⟩,
  ⟨3559868,3839029⟩,
  ⟨3559778,3838945⟩,
  ⟨3559687,3838860⟩,
  ⟨3559597,3838776⟩,
  ⟨3559507,3838692⟩
]

theorem screenExample100000Block05792_05824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05792 screenExample100000Boundary05824 screenExample100000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5792 screenExample100000Rows05792_05824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05824_05856 : List CellEndpoint := [
  ⟨3559416,3838607⟩,
  ⟨3559326,3838523⟩,
  ⟨3559235,3838439⟩,
  ⟨3559145,3838354⟩,
  ⟨3559054,3838270⟩,
  ⟨3558964,3838186⟩,
  ⟨3558874,3838102⟩,
  ⟨3558783,3838017⟩,
  ⟨3558693,3837933⟩,
  ⟨3558603,3837849⟩,
  ⟨3558512,3837765⟩,
  ⟨3558422,3837680⟩,
  ⟨3558332,3837596⟩,
  ⟨3558242,3837512⟩,
  ⟨3558151,3837428⟩,
  ⟨3558061,3837344⟩,
  ⟨3557971,3837260⟩,
  ⟨3557881,3837176⟩,
  ⟨3557790,3837091⟩,
  ⟨3557700,3837007⟩,
  ⟨3557610,3836923⟩,
  ⟨3557520,3836839⟩,
  ⟨3557430,3836755⟩,
  ⟨3557340,3836671⟩,
  ⟨3557249,3836587⟩,
  ⟨3557159,3836503⟩,
  ⟨3557069,3836419⟩,
  ⟨3556979,3836335⟩,
  ⟨3556889,3836251⟩,
  ⟨3556799,3836167⟩,
  ⟨3556709,3836083⟩,
  ⟨3556619,3835999⟩
]

theorem screenExample100000Block05824_05856 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05824 screenExample100000Boundary05856 screenExample100000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5824 screenExample100000Rows05824_05856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05856_05888 : List CellEndpoint := [
  ⟨3556529,3835915⟩,
  ⟨3556439,3835831⟩,
  ⟨3556349,3835747⟩,
  ⟨3556259,3835664⟩,
  ⟨3556169,3835580⟩,
  ⟨3556079,3835496⟩,
  ⟨3555989,3835412⟩,
  ⟨3555899,3835328⟩,
  ⟨3555809,3835244⟩,
  ⟨3555719,3835160⟩,
  ⟨3555629,3835077⟩,
  ⟨3555539,3834993⟩,
  ⟨3555450,3834909⟩,
  ⟨3555360,3834825⟩,
  ⟨3555270,3834742⟩,
  ⟨3555180,3834658⟩,
  ⟨3555090,3834574⟩,
  ⟨3555000,3834490⟩,
  ⟨3554911,3834407⟩,
  ⟨3554821,3834323⟩,
  ⟨3554731,3834239⟩,
  ⟨3554641,3834156⟩,
  ⟨3554552,3834072⟩,
  ⟨3554462,3833988⟩,
  ⟨3554372,3833905⟩,
  ⟨3554283,3833821⟩,
  ⟨3554193,3833737⟩,
  ⟨3554103,3833654⟩,
  ⟨3554014,3833570⟩,
  ⟨3553924,3833487⟩,
  ⟨3553834,3833403⟩,
  ⟨3553745,3833320⟩
]

theorem screenExample100000Block05856_05888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05856 screenExample100000Boundary05888 screenExample100000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5856 screenExample100000Rows05856_05888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05632_05696 : List CellEndpoint := screenExample100000Rows05632_05664++screenExample100000Rows05664_05696
theorem screenExample100000Block05632_05696 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05632 screenExample100000Boundary05696 screenExample100000Rows05632_05696 :=
  screenExample100000Block05632_05664.append screenExample100000Block05664_05696

def screenExample100000Rows05696_05760 : List CellEndpoint := screenExample100000Rows05696_05728++screenExample100000Rows05728_05760
theorem screenExample100000Block05696_05760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05696 screenExample100000Boundary05760 screenExample100000Rows05696_05760 :=
  screenExample100000Block05696_05728.append screenExample100000Block05728_05760

def screenExample100000Rows05632_05760 : List CellEndpoint := screenExample100000Rows05632_05696++screenExample100000Rows05696_05760
theorem screenExample100000Block05632_05760 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05632 screenExample100000Boundary05760 screenExample100000Rows05632_05760 :=
  screenExample100000Block05632_05696.append screenExample100000Block05696_05760

def screenExample100000Rows05760_05824 : List CellEndpoint := screenExample100000Rows05760_05792++screenExample100000Rows05792_05824
theorem screenExample100000Block05760_05824 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05760 screenExample100000Boundary05824 screenExample100000Rows05760_05824 :=
  screenExample100000Block05760_05792.append screenExample100000Block05792_05824

def screenExample100000Rows05824_05888 : List CellEndpoint := screenExample100000Rows05824_05856++screenExample100000Rows05856_05888
theorem screenExample100000Block05824_05888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05824 screenExample100000Boundary05888 screenExample100000Rows05824_05888 :=
  screenExample100000Block05824_05856.append screenExample100000Block05856_05888

def screenExample100000Rows05760_05888 : List CellEndpoint := screenExample100000Rows05760_05824++screenExample100000Rows05824_05888
theorem screenExample100000Block05760_05888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05760 screenExample100000Boundary05888 screenExample100000Rows05760_05888 :=
  screenExample100000Block05760_05824.append screenExample100000Block05824_05888

def screenExample100000Rows05632_05888 : List CellEndpoint := screenExample100000Rows05632_05760++screenExample100000Rows05760_05888
theorem screenExample100000Block05632_05888 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05632 screenExample100000Boundary05888 screenExample100000Rows05632_05888 :=
  screenExample100000Block05632_05760.append screenExample100000Block05760_05888

end V8.RealModel.ScreenGrid
