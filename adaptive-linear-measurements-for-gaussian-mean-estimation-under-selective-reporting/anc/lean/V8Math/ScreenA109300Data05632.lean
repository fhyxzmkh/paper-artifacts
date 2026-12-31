import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows05632_05664 : List CellEndpoint := [
  ⟨3600646,3877096⟩,
  ⟨3600553,3877010⟩,
  ⟨3600461,3876923⟩,
  ⟨3600368,3876837⟩,
  ⟨3600276,3876750⟩,
  ⟨3600183,3876664⟩,
  ⟨3600091,3876578⟩,
  ⟨3599999,3876491⟩,
  ⟨3599906,3876405⟩,
  ⟨3599814,3876319⟩,
  ⟨3599721,3876232⟩,
  ⟨3599629,3876146⟩,
  ⟨3599537,3876060⟩,
  ⟨3599445,3875974⟩,
  ⟨3599352,3875887⟩,
  ⟨3599260,3875801⟩,
  ⟨3599168,3875715⟩,
  ⟨3599075,3875629⟩,
  ⟨3598983,3875542⟩,
  ⟨3598891,3875456⟩,
  ⟨3598799,3875370⟩,
  ⟨3598707,3875284⟩,
  ⟨3598614,3875198⟩,
  ⟨3598522,3875112⟩,
  ⟨3598430,3875026⟩,
  ⟨3598338,3874940⟩,
  ⟨3598246,3874853⟩,
  ⟨3598154,3874767⟩,
  ⟨3598062,3874681⟩,
  ⟨3597970,3874595⟩,
  ⟨3597878,3874509⟩,
  ⟨3597786,3874423⟩
]

theorem screenA109300Block05632_05664 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05632 screenA109300Boundary05664 screenA109300Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5632 screenA109300Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05664_05696 : List CellEndpoint := [
  ⟨3597693,3874337⟩,
  ⟨3597601,3874251⟩,
  ⟨3597509,3874165⟩,
  ⟨3597417,3874079⟩,
  ⟨3597325,3873993⟩,
  ⟨3597234,3873907⟩,
  ⟨3597142,3873821⟩,
  ⟨3597050,3873736⟩,
  ⟨3596958,3873650⟩,
  ⟨3596866,3873564⟩,
  ⟨3596774,3873478⟩,
  ⟨3596682,3873392⟩,
  ⟨3596590,3873306⟩,
  ⟨3596498,3873220⟩,
  ⟨3596406,3873135⟩,
  ⟨3596315,3873049⟩,
  ⟨3596223,3872963⟩,
  ⟨3596131,3872877⟩,
  ⟨3596039,3872791⟩,
  ⟨3595947,3872706⟩,
  ⟨3595856,3872620⟩,
  ⟨3595764,3872534⟩,
  ⟨3595672,3872448⟩,
  ⟨3595581,3872363⟩,
  ⟨3595489,3872277⟩,
  ⟨3595397,3872191⟩,
  ⟨3595306,3872106⟩,
  ⟨3595214,3872020⟩,
  ⟨3595122,3871934⟩,
  ⟨3595031,3871849⟩,
  ⟨3594939,3871763⟩,
  ⟨3594847,3871678⟩
]

theorem screenA109300Block05664_05696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05664 screenA109300Boundary05696 screenA109300Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5664 screenA109300Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05696_05728 : List CellEndpoint := [
  ⟨3594756,3871592⟩,
  ⟨3594664,3871507⟩,
  ⟨3594573,3871421⟩,
  ⟨3594481,3871335⟩,
  ⟨3594390,3871250⟩,
  ⟨3594298,3871164⟩,
  ⟨3594207,3871079⟩,
  ⟨3594115,3870993⟩,
  ⟨3594024,3870908⟩,
  ⟨3593932,3870823⟩,
  ⟨3593841,3870737⟩,
  ⟨3593749,3870652⟩,
  ⟨3593658,3870566⟩,
  ⟨3593566,3870481⟩,
  ⟨3593475,3870395⟩,
  ⟨3593384,3870310⟩,
  ⟨3593292,3870225⟩,
  ⟨3593201,3870139⟩,
  ⟨3593110,3870054⟩,
  ⟨3593018,3869969⟩,
  ⟨3592927,3869883⟩,
  ⟨3592836,3869798⟩,
  ⟨3592744,3869713⟩,
  ⟨3592653,3869627⟩,
  ⟨3592562,3869542⟩,
  ⟨3592471,3869457⟩,
  ⟨3592379,3869372⟩,
  ⟨3592288,3869287⟩,
  ⟨3592197,3869201⟩,
  ⟨3592106,3869116⟩,
  ⟨3592015,3869031⟩,
  ⟨3591923,3868946⟩
]

theorem screenA109300Block05696_05728 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05696 screenA109300Boundary05728 screenA109300Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5696 screenA109300Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05728_05760 : List CellEndpoint := [
  ⟨3591832,3868861⟩,
  ⟨3591741,3868776⟩,
  ⟨3591650,3868690⟩,
  ⟨3591559,3868605⟩,
  ⟨3591468,3868520⟩,
  ⟨3591377,3868435⟩,
  ⟨3591286,3868350⟩,
  ⟨3591195,3868265⟩,
  ⟨3591104,3868180⟩,
  ⟨3591013,3868095⟩,
  ⟨3590922,3868010⟩,
  ⟨3590831,3867925⟩,
  ⟨3590740,3867840⟩,
  ⟨3590649,3867755⟩,
  ⟨3590558,3867670⟩,
  ⟨3590467,3867585⟩,
  ⟨3590376,3867500⟩,
  ⟨3590285,3867415⟩,
  ⟨3590194,3867330⟩,
  ⟨3590103,3867245⟩,
  ⟨3590012,3867160⟩,
  ⟨3589921,3867075⟩,
  ⟨3589830,3866991⟩,
  ⟨3589740,3866906⟩,
  ⟨3589649,3866821⟩,
  ⟨3589558,3866736⟩,
  ⟨3589467,3866651⟩,
  ⟨3589376,3866566⟩,
  ⟨3589286,3866482⟩,
  ⟨3589195,3866397⟩,
  ⟨3589104,3866312⟩,
  ⟨3589013,3866227⟩
]

theorem screenA109300Block05728_05760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05728 screenA109300Boundary05760 screenA109300Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5728 screenA109300Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05760_05792 : List CellEndpoint := [
  ⟨3588923,3866143⟩,
  ⟨3588832,3866058⟩,
  ⟨3588741,3865973⟩,
  ⟨3588651,3865889⟩,
  ⟨3588560,3865804⟩,
  ⟨3588469,3865719⟩,
  ⟨3588379,3865635⟩,
  ⟨3588288,3865550⟩,
  ⟨3588197,3865465⟩,
  ⟨3588107,3865381⟩,
  ⟨3588016,3865296⟩,
  ⟨3587926,3865212⟩,
  ⟨3587835,3865127⟩,
  ⟨3587745,3865042⟩,
  ⟨3587654,3864958⟩,
  ⟨3587564,3864873⟩,
  ⟨3587473,3864789⟩,
  ⟨3587383,3864704⟩,
  ⟨3587292,3864620⟩,
  ⟨3587202,3864535⟩,
  ⟨3587111,3864451⟩,
  ⟨3587021,3864366⟩,
  ⟨3586930,3864282⟩,
  ⟨3586840,3864197⟩,
  ⟨3586750,3864113⟩,
  ⟨3586659,3864029⟩,
  ⟨3586569,3863944⟩,
  ⟨3586479,3863860⟩,
  ⟨3586388,3863775⟩,
  ⟨3586298,3863691⟩,
  ⟨3586208,3863607⟩,
  ⟨3586117,3863522⟩
]

theorem screenA109300Block05760_05792 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05760 screenA109300Boundary05792 screenA109300Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5760 screenA109300Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05792_05824 : List CellEndpoint := [
  ⟨3586027,3863438⟩,
  ⟨3585937,3863354⟩,
  ⟨3585847,3863270⟩,
  ⟨3585756,3863185⟩,
  ⟨3585666,3863101⟩,
  ⟨3585576,3863017⟩,
  ⟨3585486,3862932⟩,
  ⟨3585395,3862848⟩,
  ⟨3585305,3862764⟩,
  ⟨3585215,3862680⟩,
  ⟨3585125,3862596⟩,
  ⟨3585035,3862511⟩,
  ⟨3584945,3862427⟩,
  ⟨3584855,3862343⟩,
  ⟨3584765,3862259⟩,
  ⟨3584674,3862175⟩,
  ⟨3584584,3862091⟩,
  ⟨3584494,3862007⟩,
  ⟨3584404,3861923⟩,
  ⟨3584314,3861839⟩,
  ⟨3584224,3861754⟩,
  ⟨3584134,3861670⟩,
  ⟨3584044,3861586⟩,
  ⟨3583954,3861502⟩,
  ⟨3583864,3861418⟩,
  ⟨3583774,3861334⟩,
  ⟨3583684,3861250⟩,
  ⟨3583595,3861166⟩,
  ⟨3583505,3861082⟩,
  ⟨3583415,3860999⟩,
  ⟨3583325,3860915⟩,
  ⟨3583235,3860831⟩
]

theorem screenA109300Block05792_05824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05792 screenA109300Boundary05824 screenA109300Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5792 screenA109300Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05824_05856 : List CellEndpoint := [
  ⟨3583145,3860747⟩,
  ⟨3583055,3860663⟩,
  ⟨3582965,3860579⟩,
  ⟨3582876,3860495⟩,
  ⟨3582786,3860411⟩,
  ⟨3582696,3860327⟩,
  ⟨3582606,3860244⟩,
  ⟨3582517,3860160⟩,
  ⟨3582427,3860076⟩,
  ⟨3582337,3859992⟩,
  ⟨3582247,3859908⟩,
  ⟨3582158,3859825⟩,
  ⟨3582068,3859741⟩,
  ⟨3581978,3859657⟩,
  ⟨3581889,3859573⟩,
  ⟨3581799,3859490⟩,
  ⟨3581709,3859406⟩,
  ⟨3581620,3859322⟩,
  ⟨3581530,3859239⟩,
  ⟨3581440,3859155⟩,
  ⟨3581351,3859071⟩,
  ⟨3581261,3858988⟩,
  ⟨3581172,3858904⟩,
  ⟨3581082,3858820⟩,
  ⟨3580993,3858737⟩,
  ⟨3580903,3858653⟩,
  ⟨3580813,3858570⟩,
  ⟨3580724,3858486⟩,
  ⟨3580634,3858403⟩,
  ⟨3580545,3858319⟩,
  ⟨3580456,3858235⟩,
  ⟨3580366,3858152⟩
]

theorem screenA109300Block05824_05856 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05824 screenA109300Boundary05856 screenA109300Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5824 screenA109300Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05856_05888 : List CellEndpoint := [
  ⟨3580277,3858068⟩,
  ⟨3580187,3857985⟩,
  ⟨3580098,3857901⟩,
  ⟨3580008,3857818⟩,
  ⟨3579919,3857735⟩,
  ⟨3579830,3857651⟩,
  ⟨3579740,3857568⟩,
  ⟨3579651,3857484⟩,
  ⟨3579562,3857401⟩,
  ⟨3579472,3857318⟩,
  ⟨3579383,3857234⟩,
  ⟨3579294,3857151⟩,
  ⟨3579204,3857067⟩,
  ⟨3579115,3856984⟩,
  ⟨3579026,3856901⟩,
  ⟨3578937,3856817⟩,
  ⟨3578847,3856734⟩,
  ⟨3578758,3856651⟩,
  ⟨3578669,3856568⟩,
  ⟨3578580,3856484⟩,
  ⟨3578491,3856401⟩,
  ⟨3578402,3856318⟩,
  ⟨3578312,3856235⟩,
  ⟨3578223,3856151⟩,
  ⟨3578134,3856068⟩,
  ⟨3578045,3855985⟩,
  ⟨3577956,3855902⟩,
  ⟨3577867,3855819⟩,
  ⟨3577778,3855736⟩,
  ⟨3577689,3855652⟩,
  ⟨3577600,3855569⟩,
  ⟨3577511,3855486⟩
]

theorem screenA109300Block05856_05888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05856 screenA109300Boundary05888 screenA109300Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5856 screenA109300Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05888_05920 : List CellEndpoint := [
  ⟨3577422,3855403⟩,
  ⟨3577333,3855320⟩,
  ⟨3577244,3855237⟩,
  ⟨3577155,3855154⟩,
  ⟨3577066,3855071⟩,
  ⟨3576977,3854988⟩,
  ⟨3576888,3854905⟩,
  ⟨3576799,3854822⟩,
  ⟨3576710,3854739⟩,
  ⟨3576621,3854656⟩,
  ⟨3576532,3854573⟩,
  ⟨3576443,3854490⟩,
  ⟨3576354,3854407⟩,
  ⟨3576266,3854324⟩,
  ⟨3576177,3854241⟩,
  ⟨3576088,3854158⟩,
  ⟨3575999,3854075⟩,
  ⟨3575910,3853992⟩,
  ⟨3575822,3853909⟩,
  ⟨3575733,3853827⟩,
  ⟨3575644,3853744⟩,
  ⟨3575555,3853661⟩,
  ⟨3575467,3853578⟩,
  ⟨3575378,3853495⟩,
  ⟨3575289,3853412⟩,
  ⟨3575200,3853330⟩,
  ⟨3575112,3853247⟩,
  ⟨3575023,3853164⟩,
  ⟨3574934,3853081⟩,
  ⟨3574846,3852999⟩,
  ⟨3574757,3852916⟩,
  ⟨3574669,3852833⟩
]

theorem screenA109300Block05888_05920 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05888 screenA109300Boundary05920 screenA109300Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5888 screenA109300Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05920_05952 : List CellEndpoint := [
  ⟨3574580,3852751⟩,
  ⟨3574491,3852668⟩,
  ⟨3574403,3852585⟩,
  ⟨3574314,3852503⟩,
  ⟨3574226,3852420⟩,
  ⟨3574137,3852337⟩,
  ⟨3574049,3852255⟩,
  ⟨3573960,3852172⟩,
  ⟨3573872,3852089⟩,
  ⟨3573783,3852007⟩,
  ⟨3573695,3851924⟩,
  ⟨3573606,3851842⟩,
  ⟨3573518,3851759⟩,
  ⟨3573429,3851677⟩,
  ⟨3573341,3851594⟩,
  ⟨3573252,3851512⟩,
  ⟨3573164,3851429⟩,
  ⟨3573076,3851347⟩,
  ⟨3572987,3851264⟩,
  ⟨3572899,3851182⟩,
  ⟨3572810,3851099⟩,
  ⟨3572722,3851017⟩,
  ⟨3572634,3850934⟩,
  ⟨3572546,3850852⟩,
  ⟨3572457,3850769⟩,
  ⟨3572369,3850687⟩,
  ⟨3572281,3850605⟩,
  ⟨3572192,3850522⟩,
  ⟨3572104,3850440⟩,
  ⟨3572016,3850358⟩,
  ⟨3571928,3850275⟩,
  ⟨3571839,3850193⟩
]

theorem screenA109300Block05920_05952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05920 screenA109300Boundary05952 screenA109300Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5920 screenA109300Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05952_05984 : List CellEndpoint := [
  ⟨3571751,3850111⟩,
  ⟨3571663,3850028⟩,
  ⟨3571575,3849946⟩,
  ⟨3571487,3849864⟩,
  ⟨3571399,3849782⟩,
  ⟨3571310,3849699⟩,
  ⟨3571222,3849617⟩,
  ⟨3571134,3849535⟩,
  ⟨3571046,3849453⟩,
  ⟨3570958,3849370⟩,
  ⟨3570870,3849288⟩,
  ⟨3570782,3849206⟩,
  ⟨3570694,3849124⟩,
  ⟨3570606,3849042⟩,
  ⟨3570518,3848960⟩,
  ⟨3570430,3848878⟩,
  ⟨3570342,3848795⟩,
  ⟨3570254,3848713⟩,
  ⟨3570166,3848631⟩,
  ⟨3570078,3848549⟩,
  ⟨3569990,3848467⟩,
  ⟨3569902,3848385⟩,
  ⟨3569814,3848303⟩,
  ⟨3569726,3848221⟩,
  ⟨3569638,3848139⟩,
  ⟨3569550,3848057⟩,
  ⟨3569463,3847975⟩,
  ⟨3569375,3847893⟩,
  ⟨3569287,3847811⟩,
  ⟨3569199,3847729⟩,
  ⟨3569111,3847647⟩,
  ⟨3569023,3847565⟩
]

theorem screenA109300Block05952_05984 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05952 screenA109300Boundary05984 screenA109300Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5952 screenA109300Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05984_06016 : List CellEndpoint := [
  ⟨3568936,3847483⟩,
  ⟨3568848,3847401⟩,
  ⟨3568760,3847320⟩,
  ⟨3568672,3847238⟩,
  ⟨3568585,3847156⟩,
  ⟨3568497,3847074⟩,
  ⟨3568409,3846992⟩,
  ⟨3568321,3846910⟩,
  ⟨3568234,3846828⟩,
  ⟨3568146,3846747⟩,
  ⟨3568058,3846665⟩,
  ⟨3567971,3846583⟩,
  ⟨3567883,3846501⟩,
  ⟨3567795,3846420⟩,
  ⟨3567708,3846338⟩,
  ⟨3567620,3846256⟩,
  ⟨3567533,3846174⟩,
  ⟨3567445,3846093⟩,
  ⟨3567358,3846011⟩,
  ⟨3567270,3845929⟩,
  ⟨3567182,3845848⟩,
  ⟨3567095,3845766⟩,
  ⟨3567007,3845684⟩,
  ⟨3566920,3845603⟩,
  ⟨3566832,3845521⟩,
  ⟨3566745,3845439⟩,
  ⟨3566657,3845358⟩,
  ⟨3566570,3845276⟩,
  ⟨3566483,3845195⟩,
  ⟨3566395,3845113⟩,
  ⟨3566308,3845032⟩,
  ⟨3566220,3844950⟩
]

theorem screenA109300Block05984_06016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05984 screenA109300Boundary06016 screenA109300Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 5984 screenA109300Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06016_06048 : List CellEndpoint := [
  ⟨3566133,3844868⟩,
  ⟨3566045,3844787⟩,
  ⟨3565958,3844705⟩,
  ⟨3565871,3844624⟩,
  ⟨3565783,3844542⟩,
  ⟨3565696,3844461⟩,
  ⟨3565609,3844380⟩,
  ⟨3565521,3844298⟩,
  ⟨3565434,3844217⟩,
  ⟨3565347,3844135⟩,
  ⟨3565260,3844054⟩,
  ⟨3565172,3843972⟩,
  ⟨3565085,3843891⟩,
  ⟨3564998,3843810⟩,
  ⟨3564911,3843728⟩,
  ⟨3564823,3843647⟩,
  ⟨3564736,3843566⟩,
  ⟨3564649,3843484⟩,
  ⟨3564562,3843403⟩,
  ⟨3564475,3843322⟩,
  ⟨3564388,3843240⟩,
  ⟨3564300,3843159⟩,
  ⟨3564213,3843078⟩,
  ⟨3564126,3842997⟩,
  ⟨3564039,3842915⟩,
  ⟨3563952,3842834⟩,
  ⟨3563865,3842753⟩,
  ⟨3563778,3842672⟩,
  ⟨3563691,3842590⟩,
  ⟨3563604,3842509⟩,
  ⟨3563517,3842428⟩,
  ⟨3563430,3842347⟩
]

theorem screenA109300Block06016_06048 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06016 screenA109300Boundary06048 screenA109300Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6016 screenA109300Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06048_06080 : List CellEndpoint := [
  ⟨3563343,3842266⟩,
  ⟨3563256,3842185⟩,
  ⟨3563169,3842104⟩,
  ⟨3563082,3842022⟩,
  ⟨3562995,3841941⟩,
  ⟨3562908,3841860⟩,
  ⟨3562821,3841779⟩,
  ⟨3562734,3841698⟩,
  ⟨3562647,3841617⟩,
  ⟨3562560,3841536⟩,
  ⟨3562473,3841455⟩,
  ⟨3562387,3841374⟩,
  ⟨3562300,3841293⟩,
  ⟨3562213,3841212⟩,
  ⟨3562126,3841131⟩,
  ⟨3562039,3841050⟩,
  ⟨3561952,3840969⟩,
  ⟨3561866,3840888⟩,
  ⟨3561779,3840807⟩,
  ⟨3561692,3840726⟩,
  ⟨3561605,3840645⟩,
  ⟨3561519,3840564⟩,
  ⟨3561432,3840484⟩,
  ⟨3561345,3840403⟩,
  ⟨3561259,3840322⟩,
  ⟨3561172,3840241⟩,
  ⟨3561085,3840160⟩,
  ⟨3560998,3840079⟩,
  ⟨3560912,3839998⟩,
  ⟨3560825,3839918⟩,
  ⟨3560739,3839837⟩,
  ⟨3560652,3839756⟩
]

theorem screenA109300Block06048_06080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06048 screenA109300Boundary06080 screenA109300Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6048 screenA109300Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06080_06112 : List CellEndpoint := [
  ⟨3560565,3839675⟩,
  ⟨3560479,3839595⟩,
  ⟨3560392,3839514⟩,
  ⟨3560306,3839433⟩,
  ⟨3560219,3839352⟩,
  ⟨3560132,3839272⟩,
  ⟨3560046,3839191⟩,
  ⟨3559959,3839110⟩,
  ⟨3559873,3839030⟩,
  ⟨3559786,3838949⟩,
  ⟨3559700,3838868⟩,
  ⟨3559613,3838788⟩,
  ⟨3559527,3838707⟩,
  ⟨3559441,3838626⟩,
  ⟨3559354,3838546⟩,
  ⟨3559268,3838465⟩,
  ⟨3559181,3838385⟩,
  ⟨3559095,3838304⟩,
  ⟨3559008,3838224⟩,
  ⟨3558922,3838143⟩,
  ⟨3558836,3838062⟩,
  ⟨3558749,3837982⟩,
  ⟨3558663,3837901⟩,
  ⟨3558577,3837821⟩,
  ⟨3558490,3837740⟩,
  ⟨3558404,3837660⟩,
  ⟨3558318,3837579⟩,
  ⟨3558232,3837499⟩,
  ⟨3558145,3837419⟩,
  ⟨3558059,3837338⟩,
  ⟨3557973,3837258⟩,
  ⟨3557886,3837177⟩
]

theorem screenA109300Block06080_06112 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06080 screenA109300Boundary06112 screenA109300Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6080 screenA109300Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows06112_06144 : List CellEndpoint := [
  ⟨3557800,3837097⟩,
  ⟨3557714,3837017⟩,
  ⟨3557628,3836936⟩,
  ⟨3557542,3836856⟩,
  ⟨3557455,3836775⟩,
  ⟨3557369,3836695⟩,
  ⟨3557283,3836615⟩,
  ⟨3557197,3836535⟩,
  ⟨3557111,3836454⟩,
  ⟨3557025,3836374⟩,
  ⟨3556939,3836294⟩,
  ⟨3556853,3836213⟩,
  ⟨3556767,3836133⟩,
  ⟨3556680,3836053⟩,
  ⟨3556594,3835973⟩,
  ⟨3556508,3835892⟩,
  ⟨3556422,3835812⟩,
  ⟨3556336,3835732⟩,
  ⟨3556250,3835652⟩,
  ⟨3556164,3835572⟩,
  ⟨3556078,3835491⟩,
  ⟨3555992,3835411⟩,
  ⟨3555906,3835331⟩,
  ⟨3555820,3835251⟩,
  ⟨3555735,3835171⟩,
  ⟨3555649,3835091⟩,
  ⟨3555563,3835011⟩,
  ⟨3555477,3834931⟩,
  ⟨3555391,3834851⟩,
  ⟨3555305,3834771⟩,
  ⟨3555219,3834691⟩,
  ⟨3555133,3834610⟩
]

theorem screenA109300Block06112_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06112 screenA109300Boundary06144 screenA109300Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 6112 screenA109300Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows05632_05696 : List CellEndpoint := screenA109300Rows05632_05664++screenA109300Rows05664_05696
theorem screenA109300Block05632_05696 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05632 screenA109300Boundary05696 screenA109300Rows05632_05696 :=
  screenA109300Block05632_05664.append screenA109300Block05664_05696

def screenA109300Rows05696_05760 : List CellEndpoint := screenA109300Rows05696_05728++screenA109300Rows05728_05760
theorem screenA109300Block05696_05760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05696 screenA109300Boundary05760 screenA109300Rows05696_05760 :=
  screenA109300Block05696_05728.append screenA109300Block05728_05760

def screenA109300Rows05632_05760 : List CellEndpoint := screenA109300Rows05632_05696++screenA109300Rows05696_05760
theorem screenA109300Block05632_05760 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05632 screenA109300Boundary05760 screenA109300Rows05632_05760 :=
  screenA109300Block05632_05696.append screenA109300Block05696_05760

def screenA109300Rows05760_05824 : List CellEndpoint := screenA109300Rows05760_05792++screenA109300Rows05792_05824
theorem screenA109300Block05760_05824 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05760 screenA109300Boundary05824 screenA109300Rows05760_05824 :=
  screenA109300Block05760_05792.append screenA109300Block05792_05824

def screenA109300Rows05824_05888 : List CellEndpoint := screenA109300Rows05824_05856++screenA109300Rows05856_05888
theorem screenA109300Block05824_05888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05824 screenA109300Boundary05888 screenA109300Rows05824_05888 :=
  screenA109300Block05824_05856.append screenA109300Block05856_05888

def screenA109300Rows05760_05888 : List CellEndpoint := screenA109300Rows05760_05824++screenA109300Rows05824_05888
theorem screenA109300Block05760_05888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05760 screenA109300Boundary05888 screenA109300Rows05760_05888 :=
  screenA109300Block05760_05824.append screenA109300Block05824_05888

def screenA109300Rows05632_05888 : List CellEndpoint := screenA109300Rows05632_05760++screenA109300Rows05760_05888
theorem screenA109300Block05632_05888 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05632 screenA109300Boundary05888 screenA109300Rows05632_05888 :=
  screenA109300Block05632_05760.append screenA109300Block05760_05888

def screenA109300Rows05888_05952 : List CellEndpoint := screenA109300Rows05888_05920++screenA109300Rows05920_05952
theorem screenA109300Block05888_05952 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05888 screenA109300Boundary05952 screenA109300Rows05888_05952 :=
  screenA109300Block05888_05920.append screenA109300Block05920_05952

def screenA109300Rows05952_06016 : List CellEndpoint := screenA109300Rows05952_05984++screenA109300Rows05984_06016
theorem screenA109300Block05952_06016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05952 screenA109300Boundary06016 screenA109300Rows05952_06016 :=
  screenA109300Block05952_05984.append screenA109300Block05984_06016

def screenA109300Rows05888_06016 : List CellEndpoint := screenA109300Rows05888_05952++screenA109300Rows05952_06016
theorem screenA109300Block05888_06016 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05888 screenA109300Boundary06016 screenA109300Rows05888_06016 :=
  screenA109300Block05888_05952.append screenA109300Block05952_06016

def screenA109300Rows06016_06080 : List CellEndpoint := screenA109300Rows06016_06048++screenA109300Rows06048_06080
theorem screenA109300Block06016_06080 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06016 screenA109300Boundary06080 screenA109300Rows06016_06080 :=
  screenA109300Block06016_06048.append screenA109300Block06048_06080

def screenA109300Rows06080_06144 : List CellEndpoint := screenA109300Rows06080_06112++screenA109300Rows06112_06144
theorem screenA109300Block06080_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06080 screenA109300Boundary06144 screenA109300Rows06080_06144 :=
  screenA109300Block06080_06112.append screenA109300Block06112_06144

def screenA109300Rows06016_06144 : List CellEndpoint := screenA109300Rows06016_06080++screenA109300Rows06080_06144
theorem screenA109300Block06016_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary06016 screenA109300Boundary06144 screenA109300Rows06016_06144 :=
  screenA109300Block06016_06080.append screenA109300Block06080_06144

def screenA109300Rows05888_06144 : List CellEndpoint := screenA109300Rows05888_06016++screenA109300Rows06016_06144
theorem screenA109300Block05888_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05888 screenA109300Boundary06144 screenA109300Rows05888_06144 :=
  screenA109300Block05888_06016.append screenA109300Block06016_06144

def screenA109300Rows05632_06144 : List CellEndpoint := screenA109300Rows05632_05888++screenA109300Rows05888_06144
theorem screenA109300Block05632_06144 : GridCertificateBlock screenA109300Parameters screenA109300Boundary05632 screenA109300Boundary06144 screenA109300Rows05632_06144 :=
  screenA109300Block05632_05888.append screenA109300Block05888_06144

end V8.RealModel.ScreenGrid
