import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows06144_06176 : List CellEndpoint := [
  ⟨3534694,3815570⟩,
  ⟨3534607,3815490⟩,
  ⟨3534521,3815410⟩,
  ⟨3534435,3815329⟩,
  ⟨3534348,3815249⟩,
  ⟨3534262,3815169⟩,
  ⟨3534176,3815088⟩,
  ⟨3534089,3815008⟩,
  ⟨3534003,3814928⟩,
  ⟨3533917,3814847⟩,
  ⟨3533831,3814767⟩,
  ⟨3533745,3814687⟩,
  ⟨3533658,3814607⟩,
  ⟨3533572,3814526⟩,
  ⟨3533486,3814446⟩,
  ⟨3533400,3814366⟩,
  ⟨3533314,3814286⟩,
  ⟨3533228,3814206⟩,
  ⟨3533141,3814125⟩,
  ⟨3533055,3814045⟩,
  ⟨3532969,3813965⟩,
  ⟨3532883,3813885⟩,
  ⟨3532797,3813805⟩,
  ⟨3532711,3813725⟩,
  ⟨3532625,3813645⟩,
  ⟨3532539,3813565⟩,
  ⟨3532453,3813485⟩,
  ⟨3532367,3813404⟩,
  ⟨3532281,3813324⟩,
  ⟨3532195,3813244⟩,
  ⟨3532109,3813164⟩,
  ⟨3532023,3813084⟩
]

theorem screenA101300Block06144_06176 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06144 screenA101300Boundary06176 screenA101300Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6144 screenA101300Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06176_06208 : List CellEndpoint := [
  ⟨3531937,3813004⟩,
  ⟨3531851,3812924⟩,
  ⟨3531765,3812844⟩,
  ⟨3531679,3812764⟩,
  ⟨3531593,3812684⟩,
  ⟨3531507,3812604⟩,
  ⟨3531422,3812524⟩,
  ⟨3531336,3812445⟩,
  ⟨3531250,3812365⟩,
  ⟨3531164,3812285⟩,
  ⟨3531078,3812205⟩,
  ⟨3530992,3812125⟩,
  ⟨3530907,3812045⟩,
  ⟨3530821,3811965⟩,
  ⟨3530735,3811885⟩,
  ⟨3530649,3811806⟩,
  ⟨3530563,3811726⟩,
  ⟨3530478,3811646⟩,
  ⟨3530392,3811566⟩,
  ⟨3530306,3811486⟩,
  ⟨3530220,3811406⟩,
  ⟨3530135,3811327⟩,
  ⟨3530049,3811247⟩,
  ⟨3529963,3811167⟩,
  ⟨3529878,3811087⟩,
  ⟨3529792,3811008⟩,
  ⟨3529706,3810928⟩,
  ⟨3529621,3810848⟩,
  ⟨3529535,3810769⟩,
  ⟨3529450,3810689⟩,
  ⟨3529364,3810609⟩,
  ⟨3529278,3810530⟩
]

theorem screenA101300Block06176_06208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06176 screenA101300Boundary06208 screenA101300Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6176 screenA101300Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06208_06240 : List CellEndpoint := [
  ⟨3529193,3810450⟩,
  ⟨3529107,3810370⟩,
  ⟨3529022,3810291⟩,
  ⟨3528936,3810211⟩,
  ⟨3528851,3810131⟩,
  ⟨3528765,3810052⟩,
  ⟨3528680,3809972⟩,
  ⟨3528594,3809893⟩,
  ⟨3528509,3809813⟩,
  ⟨3528423,3809734⟩,
  ⟨3528338,3809654⟩,
  ⟨3528252,3809575⟩,
  ⟨3528167,3809495⟩,
  ⟨3528081,3809416⟩,
  ⟨3527996,3809336⟩,
  ⟨3527911,3809257⟩,
  ⟨3527825,3809177⟩,
  ⟨3527740,3809098⟩,
  ⟨3527654,3809018⟩,
  ⟨3527569,3808939⟩,
  ⟨3527484,3808859⟩,
  ⟨3527398,3808780⟩,
  ⟨3527313,3808701⟩,
  ⟨3527228,3808621⟩,
  ⟨3527142,3808542⟩,
  ⟨3527057,3808462⟩,
  ⟨3526972,3808383⟩,
  ⟨3526887,3808304⟩,
  ⟨3526801,3808224⟩,
  ⟨3526716,3808145⟩,
  ⟨3526631,3808066⟩,
  ⟨3526546,3807987⟩
]

theorem screenA101300Block06208_06240 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06208 screenA101300Boundary06240 screenA101300Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6208 screenA101300Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06240_06272 : List CellEndpoint := [
  ⟨3526461,3807907⟩,
  ⟨3526375,3807828⟩,
  ⟨3526290,3807749⟩,
  ⟨3526205,3807669⟩,
  ⟨3526120,3807590⟩,
  ⟨3526035,3807511⟩,
  ⟨3525950,3807432⟩,
  ⟨3525864,3807353⟩,
  ⟨3525779,3807273⟩,
  ⟨3525694,3807194⟩,
  ⟨3525609,3807115⟩,
  ⟨3525524,3807036⟩,
  ⟨3525439,3806957⟩,
  ⟨3525354,3806878⟩,
  ⟨3525269,3806798⟩,
  ⟨3525184,3806719⟩,
  ⟨3525099,3806640⟩,
  ⟨3525014,3806561⟩,
  ⟨3524929,3806482⟩,
  ⟨3524844,3806403⟩,
  ⟨3524759,3806324⟩,
  ⟨3524674,3806245⟩,
  ⟨3524589,3806166⟩,
  ⟨3524504,3806087⟩,
  ⟨3524419,3806008⟩,
  ⟨3524334,3805929⟩,
  ⟨3524249,3805850⟩,
  ⟨3524164,3805771⟩,
  ⟨3524079,3805692⟩,
  ⟨3523994,3805613⟩,
  ⟨3523910,3805534⟩,
  ⟨3523825,3805455⟩
]

theorem screenA101300Block06240_06272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06240 screenA101300Boundary06272 screenA101300Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6240 screenA101300Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06272_06304 : List CellEndpoint := [
  ⟨3523740,3805376⟩,
  ⟨3523655,3805297⟩,
  ⟨3523570,3805218⟩,
  ⟨3523485,3805139⟩,
  ⟨3523401,3805060⟩,
  ⟨3523316,3804982⟩,
  ⟨3523231,3804903⟩,
  ⟨3523146,3804824⟩,
  ⟨3523062,3804745⟩,
  ⟨3522977,3804666⟩,
  ⟨3522892,3804587⟩,
  ⟨3522807,3804509⟩,
  ⟨3522723,3804430⟩,
  ⟨3522638,3804351⟩,
  ⟨3522553,3804272⟩,
  ⟨3522469,3804193⟩,
  ⟨3522384,3804115⟩,
  ⟨3522299,3804036⟩,
  ⟨3522215,3803957⟩,
  ⟨3522130,3803879⟩,
  ⟨3522046,3803800⟩,
  ⟨3521961,3803721⟩,
  ⟨3521876,3803642⟩,
  ⟨3521792,3803564⟩,
  ⟨3521707,3803485⟩,
  ⟨3521623,3803406⟩,
  ⟨3521538,3803328⟩,
  ⟨3521454,3803249⟩,
  ⟨3521369,3803171⟩,
  ⟨3521285,3803092⟩,
  ⟨3521200,3803013⟩,
  ⟨3521116,3802935⟩
]

theorem screenA101300Block06272_06304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06272 screenA101300Boundary06304 screenA101300Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6272 screenA101300Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06304_06336 : List CellEndpoint := [
  ⟨3521031,3802856⟩,
  ⟨3520947,3802778⟩,
  ⟨3520862,3802699⟩,
  ⟨3520778,3802621⟩,
  ⟨3520693,3802542⟩,
  ⟨3520609,3802464⟩,
  ⟨3520525,3802385⟩,
  ⟨3520440,3802307⟩,
  ⟨3520356,3802228⟩,
  ⟨3520271,3802150⟩,
  ⟨3520187,3802071⟩,
  ⟨3520103,3801993⟩,
  ⟨3520018,3801914⟩,
  ⟨3519934,3801836⟩,
  ⟨3519850,3801757⟩,
  ⟨3519765,3801679⟩,
  ⟨3519681,3801601⟩,
  ⟨3519597,3801522⟩,
  ⟨3519513,3801444⟩,
  ⟨3519428,3801365⟩,
  ⟨3519344,3801287⟩,
  ⟨3519260,3801209⟩,
  ⟨3519176,3801130⟩,
  ⟨3519091,3801052⟩,
  ⟨3519007,3800974⟩,
  ⟨3518923,3800895⟩,
  ⟨3518839,3800817⟩,
  ⟨3518755,3800739⟩,
  ⟨3518671,3800661⟩,
  ⟨3518586,3800582⟩,
  ⟨3518502,3800504⟩,
  ⟨3518418,3800426⟩
]

theorem screenA101300Block06304_06336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06304 screenA101300Boundary06336 screenA101300Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6304 screenA101300Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06336_06368 : List CellEndpoint := [
  ⟨3518334,3800348⟩,
  ⟨3518250,3800269⟩,
  ⟨3518166,3800191⟩,
  ⟨3518082,3800113⟩,
  ⟨3517998,3800035⟩,
  ⟨3517914,3799957⟩,
  ⟨3517830,3799879⟩,
  ⟨3517746,3799800⟩,
  ⟨3517662,3799722⟩,
  ⟨3517577,3799644⟩,
  ⟨3517493,3799566⟩,
  ⟨3517409,3799488⟩,
  ⟨3517326,3799410⟩,
  ⟨3517242,3799332⟩,
  ⟨3517158,3799254⟩,
  ⟨3517074,3799176⟩,
  ⟨3516990,3799098⟩,
  ⟨3516906,3799020⟩,
  ⟨3516822,3798942⟩,
  ⟨3516738,3798864⟩,
  ⟨3516654,3798785⟩,
  ⟨3516570,3798708⟩,
  ⟨3516486,3798630⟩,
  ⟨3516402,3798552⟩,
  ⟨3516319,3798474⟩,
  ⟨3516235,3798396⟩,
  ⟨3516151,3798318⟩,
  ⟨3516067,3798240⟩,
  ⟨3515983,3798162⟩,
  ⟨3515899,3798084⟩,
  ⟨3515816,3798006⟩,
  ⟨3515732,3797928⟩
]

theorem screenA101300Block06336_06368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06336 screenA101300Boundary06368 screenA101300Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6336 screenA101300Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06368_06400 : List CellEndpoint := [
  ⟨3515648,3797850⟩,
  ⟨3515564,3797772⟩,
  ⟨3515481,3797695⟩,
  ⟨3515397,3797617⟩,
  ⟨3515313,3797539⟩,
  ⟨3515230,3797461⟩,
  ⟨3515146,3797383⟩,
  ⟨3515062,3797305⟩,
  ⟨3514979,3797228⟩,
  ⟨3514895,3797150⟩,
  ⟨3514811,3797072⟩,
  ⟨3514728,3796994⟩,
  ⟨3514644,3796917⟩,
  ⟨3514560,3796839⟩,
  ⟨3514477,3796761⟩,
  ⟨3514393,3796683⟩,
  ⟨3514310,3796606⟩,
  ⟨3514226,3796528⟩,
  ⟨3514142,3796450⟩,
  ⟨3514059,3796373⟩,
  ⟨3513975,3796295⟩,
  ⟨3513892,3796217⟩,
  ⟨3513808,3796140⟩,
  ⟨3513725,3796062⟩,
  ⟨3513641,3795985⟩,
  ⟨3513558,3795907⟩,
  ⟨3513474,3795829⟩,
  ⟨3513391,3795752⟩,
  ⟨3513308,3795674⟩,
  ⟨3513224,3795597⟩,
  ⟨3513141,3795519⟩,
  ⟨3513057,3795441⟩
]

theorem screenA101300Block06368_06400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06368 screenA101300Boundary06400 screenA101300Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6368 screenA101300Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06400_06432 : List CellEndpoint := [
  ⟨3512974,3795364⟩,
  ⟨3512890,3795286⟩,
  ⟨3512807,3795209⟩,
  ⟨3512724,3795131⟩,
  ⟨3512640,3795054⟩,
  ⟨3512557,3794976⟩,
  ⟨3512474,3794899⟩,
  ⟨3512390,3794822⟩,
  ⟨3512307,3794744⟩,
  ⟨3512224,3794667⟩,
  ⟨3512140,3794589⟩,
  ⟨3512057,3794512⟩,
  ⟨3511974,3794434⟩,
  ⟨3511891,3794357⟩,
  ⟨3511807,3794280⟩,
  ⟨3511724,3794202⟩,
  ⟨3511641,3794125⟩,
  ⟨3511558,3794048⟩,
  ⟨3511475,3793970⟩,
  ⟨3511391,3793893⟩,
  ⟨3511308,3793816⟩,
  ⟨3511225,3793738⟩,
  ⟨3511142,3793661⟩,
  ⟨3511059,3793584⟩,
  ⟨3510976,3793506⟩,
  ⟨3510892,3793429⟩,
  ⟨3510809,3793352⟩,
  ⟨3510726,3793275⟩,
  ⟨3510643,3793197⟩,
  ⟨3510560,3793120⟩,
  ⟨3510477,3793043⟩,
  ⟨3510394,3792966⟩
]

theorem screenA101300Block06400_06432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06400 screenA101300Boundary06432 screenA101300Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6400 screenA101300Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06432_06464 : List CellEndpoint := [
  ⟨3510311,3792889⟩,
  ⟨3510228,3792811⟩,
  ⟨3510145,3792734⟩,
  ⟨3510062,3792657⟩,
  ⟨3509979,3792580⟩,
  ⟨3509896,3792503⟩,
  ⟨3509813,3792426⟩,
  ⟨3509730,3792349⟩,
  ⟨3509647,3792271⟩,
  ⟨3509564,3792194⟩,
  ⟨3509481,3792117⟩,
  ⟨3509398,3792040⟩,
  ⟨3509315,3791963⟩,
  ⟨3509232,3791886⟩,
  ⟨3509149,3791809⟩,
  ⟨3509066,3791732⟩,
  ⟨3508983,3791655⟩,
  ⟨3508901,3791578⟩,
  ⟨3508818,3791501⟩,
  ⟨3508735,3791424⟩,
  ⟨3508652,3791347⟩,
  ⟨3508569,3791270⟩,
  ⟨3508486,3791193⟩,
  ⟨3508404,3791116⟩,
  ⟨3508321,3791039⟩,
  ⟨3508238,3790962⟩,
  ⟨3508155,3790885⟩,
  ⟨3508072,3790808⟩,
  ⟨3507990,3790732⟩,
  ⟨3507907,3790655⟩,
  ⟨3507824,3790578⟩,
  ⟨3507741,3790501⟩
]

theorem screenA101300Block06432_06464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06432 screenA101300Boundary06464 screenA101300Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6432 screenA101300Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06464_06496 : List CellEndpoint := [
  ⟨3507659,3790424⟩,
  ⟨3507576,3790347⟩,
  ⟨3507493,3790270⟩,
  ⟨3507411,3790194⟩,
  ⟨3507328,3790117⟩,
  ⟨3507245,3790040⟩,
  ⟨3507163,3789963⟩,
  ⟨3507080,3789886⟩,
  ⟨3506998,3789810⟩,
  ⟨3506915,3789733⟩,
  ⟨3506832,3789656⟩,
  ⟨3506750,3789579⟩,
  ⟨3506667,3789503⟩,
  ⟨3506585,3789426⟩,
  ⟨3506502,3789349⟩,
  ⟨3506419,3789273⟩,
  ⟨3506337,3789196⟩,
  ⟨3506254,3789119⟩,
  ⟨3506172,3789043⟩,
  ⟨3506089,3788966⟩,
  ⟨3506007,3788889⟩,
  ⟨3505924,3788813⟩,
  ⟨3505842,3788736⟩,
  ⟨3505760,3788659⟩,
  ⟨3505677,3788583⟩,
  ⟨3505595,3788506⟩,
  ⟨3505512,3788430⟩,
  ⟨3505430,3788353⟩,
  ⟨3505347,3788276⟩,
  ⟨3505265,3788200⟩,
  ⟨3505183,3788123⟩,
  ⟨3505100,3788047⟩
]

theorem screenA101300Block06464_06496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06464 screenA101300Boundary06496 screenA101300Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6464 screenA101300Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06496_06528 : List CellEndpoint := [
  ⟨3505018,3787970⟩,
  ⟨3504935,3787894⟩,
  ⟨3504853,3787817⟩,
  ⟨3504771,3787741⟩,
  ⟨3504688,3787664⟩,
  ⟨3504606,3787588⟩,
  ⟨3504524,3787511⟩,
  ⟨3504442,3787435⟩,
  ⟨3504359,3787359⟩,
  ⟨3504277,3787282⟩,
  ⟨3504195,3787206⟩,
  ⟨3504113,3787129⟩,
  ⟨3504030,3787053⟩,
  ⟨3503948,3786976⟩,
  ⟨3503866,3786900⟩,
  ⟨3503784,3786824⟩,
  ⟨3503701,3786747⟩,
  ⟨3503619,3786671⟩,
  ⟨3503537,3786595⟩,
  ⟨3503455,3786518⟩,
  ⟨3503373,3786442⟩,
  ⟨3503291,3786366⟩,
  ⟨3503209,3786290⟩,
  ⟨3503126,3786213⟩,
  ⟨3503044,3786137⟩,
  ⟨3502962,3786061⟩,
  ⟨3502880,3785984⟩,
  ⟨3502798,3785908⟩,
  ⟨3502716,3785832⟩,
  ⟨3502634,3785756⟩,
  ⟨3502552,3785680⟩,
  ⟨3502470,3785603⟩
]

theorem screenA101300Block06496_06528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06496 screenA101300Boundary06528 screenA101300Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6496 screenA101300Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06528_06560 : List CellEndpoint := [
  ⟨3502388,3785527⟩,
  ⟨3502306,3785451⟩,
  ⟨3502224,3785375⟩,
  ⟨3502142,3785299⟩,
  ⟨3502060,3785223⟩,
  ⟨3501978,3785146⟩,
  ⟨3501896,3785070⟩,
  ⟨3501814,3784994⟩,
  ⟨3501732,3784918⟩,
  ⟨3501650,3784842⟩,
  ⟨3501568,3784766⟩,
  ⟨3501486,3784690⟩,
  ⟨3501404,3784614⟩,
  ⟨3501322,3784538⟩,
  ⟨3501241,3784462⟩,
  ⟨3501159,3784386⟩,
  ⟨3501077,3784310⟩,
  ⟨3500995,3784234⟩,
  ⟨3500913,3784158⟩,
  ⟨3500831,3784082⟩,
  ⟨3500750,3784006⟩,
  ⟨3500668,3783930⟩,
  ⟨3500586,3783854⟩,
  ⟨3500504,3783778⟩,
  ⟨3500422,3783702⟩,
  ⟨3500341,3783626⟩,
  ⟨3500259,3783550⟩,
  ⟨3500177,3783474⟩,
  ⟨3500095,3783398⟩,
  ⟨3500014,3783322⟩,
  ⟨3499932,3783246⟩,
  ⟨3499850,3783170⟩
]

theorem screenA101300Block06528_06560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06528 screenA101300Boundary06560 screenA101300Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6528 screenA101300Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06560_06592 : List CellEndpoint := [
  ⟨3499769,3783095⟩,
  ⟨3499687,3783019⟩,
  ⟨3499605,3782943⟩,
  ⟨3499524,3782867⟩,
  ⟨3499442,3782791⟩,
  ⟨3499360,3782715⟩,
  ⟨3499279,3782640⟩,
  ⟨3499197,3782564⟩,
  ⟨3499115,3782488⟩,
  ⟨3499034,3782412⟩,
  ⟨3498952,3782337⟩,
  ⟨3498871,3782261⟩,
  ⟨3498789,3782185⟩,
  ⟨3498708,3782109⟩,
  ⟨3498626,3782034⟩,
  ⟨3498545,3781958⟩,
  ⟨3498463,3781882⟩,
  ⟨3498381,3781807⟩,
  ⟨3498300,3781731⟩,
  ⟨3498218,3781655⟩,
  ⟨3498137,3781580⟩,
  ⟨3498056,3781504⟩,
  ⟨3497974,3781428⟩,
  ⟨3497893,3781353⟩,
  ⟨3497811,3781277⟩,
  ⟨3497730,3781201⟩,
  ⟨3497648,3781126⟩,
  ⟨3497567,3781050⟩,
  ⟨3497486,3780975⟩,
  ⟨3497404,3780899⟩,
  ⟨3497323,3780824⟩,
  ⟨3497241,3780748⟩
]

theorem screenA101300Block06560_06592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06560 screenA101300Boundary06592 screenA101300Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6560 screenA101300Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06592_06624 : List CellEndpoint := [
  ⟨3497160,3780672⟩,
  ⟨3497079,3780597⟩,
  ⟨3496997,3780521⟩,
  ⟨3496916,3780446⟩,
  ⟨3496835,3780370⟩,
  ⟨3496753,3780295⟩,
  ⟨3496672,3780219⟩,
  ⟨3496591,3780144⟩,
  ⟨3496510,3780069⟩,
  ⟨3496428,3779993⟩,
  ⟨3496347,3779918⟩,
  ⟨3496266,3779842⟩,
  ⟨3496185,3779767⟩,
  ⟨3496103,3779691⟩,
  ⟨3496022,3779616⟩,
  ⟨3495941,3779541⟩,
  ⟨3495860,3779465⟩,
  ⟨3495779,3779390⟩,
  ⟨3495697,3779315⟩,
  ⟨3495616,3779239⟩,
  ⟨3495535,3779164⟩,
  ⟨3495454,3779089⟩,
  ⟨3495373,3779013⟩,
  ⟨3495292,3778938⟩,
  ⟨3495211,3778863⟩,
  ⟨3495130,3778787⟩,
  ⟨3495048,3778712⟩,
  ⟨3494967,3778637⟩,
  ⟨3494886,3778562⟩,
  ⟨3494805,3778486⟩,
  ⟨3494724,3778411⟩,
  ⟨3494643,3778336⟩
]

theorem screenA101300Block06592_06624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06592 screenA101300Boundary06624 screenA101300Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6592 screenA101300Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06624_06656 : List CellEndpoint := [
  ⟨3494562,3778261⟩,
  ⟨3494481,3778185⟩,
  ⟨3494400,3778110⟩,
  ⟨3494319,3778035⟩,
  ⟨3494238,3777960⟩,
  ⟨3494157,3777885⟩,
  ⟨3494076,3777810⟩,
  ⟨3493995,3777734⟩,
  ⟨3493914,3777659⟩,
  ⟨3493833,3777584⟩,
  ⟨3493753,3777509⟩,
  ⟨3493672,3777434⟩,
  ⟨3493591,3777359⟩,
  ⟨3493510,3777284⟩,
  ⟨3493429,3777209⟩,
  ⟨3493348,3777134⟩,
  ⟨3493267,3777059⟩,
  ⟨3493186,3776984⟩,
  ⟨3493106,3776909⟩,
  ⟨3493025,3776834⟩,
  ⟨3492944,3776759⟩,
  ⟨3492863,3776684⟩,
  ⟨3492782,3776609⟩,
  ⟨3492701,3776534⟩,
  ⟨3492621,3776459⟩,
  ⟨3492540,3776384⟩,
  ⟨3492459,3776309⟩,
  ⟨3492378,3776234⟩,
  ⟨3492298,3776159⟩,
  ⟨3492217,3776084⟩,
  ⟨3492136,3776009⟩,
  ⟨3492056,3775934⟩
]

theorem screenA101300Block06624_06656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06624 screenA101300Boundary06656 screenA101300Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 6624 screenA101300Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows06144_06208 : List CellEndpoint := screenA101300Rows06144_06176++screenA101300Rows06176_06208
theorem screenA101300Block06144_06208 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06144 screenA101300Boundary06208 screenA101300Rows06144_06208 :=
  screenA101300Block06144_06176.append screenA101300Block06176_06208

def screenA101300Rows06208_06272 : List CellEndpoint := screenA101300Rows06208_06240++screenA101300Rows06240_06272
theorem screenA101300Block06208_06272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06208 screenA101300Boundary06272 screenA101300Rows06208_06272 :=
  screenA101300Block06208_06240.append screenA101300Block06240_06272

def screenA101300Rows06144_06272 : List CellEndpoint := screenA101300Rows06144_06208++screenA101300Rows06208_06272
theorem screenA101300Block06144_06272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06144 screenA101300Boundary06272 screenA101300Rows06144_06272 :=
  screenA101300Block06144_06208.append screenA101300Block06208_06272

def screenA101300Rows06272_06336 : List CellEndpoint := screenA101300Rows06272_06304++screenA101300Rows06304_06336
theorem screenA101300Block06272_06336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06272 screenA101300Boundary06336 screenA101300Rows06272_06336 :=
  screenA101300Block06272_06304.append screenA101300Block06304_06336

def screenA101300Rows06336_06400 : List CellEndpoint := screenA101300Rows06336_06368++screenA101300Rows06368_06400
theorem screenA101300Block06336_06400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06336 screenA101300Boundary06400 screenA101300Rows06336_06400 :=
  screenA101300Block06336_06368.append screenA101300Block06368_06400

def screenA101300Rows06272_06400 : List CellEndpoint := screenA101300Rows06272_06336++screenA101300Rows06336_06400
theorem screenA101300Block06272_06400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06272 screenA101300Boundary06400 screenA101300Rows06272_06400 :=
  screenA101300Block06272_06336.append screenA101300Block06336_06400

def screenA101300Rows06144_06400 : List CellEndpoint := screenA101300Rows06144_06272++screenA101300Rows06272_06400
theorem screenA101300Block06144_06400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06144 screenA101300Boundary06400 screenA101300Rows06144_06400 :=
  screenA101300Block06144_06272.append screenA101300Block06272_06400

def screenA101300Rows06400_06464 : List CellEndpoint := screenA101300Rows06400_06432++screenA101300Rows06432_06464
theorem screenA101300Block06400_06464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06400 screenA101300Boundary06464 screenA101300Rows06400_06464 :=
  screenA101300Block06400_06432.append screenA101300Block06432_06464

def screenA101300Rows06464_06528 : List CellEndpoint := screenA101300Rows06464_06496++screenA101300Rows06496_06528
theorem screenA101300Block06464_06528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06464 screenA101300Boundary06528 screenA101300Rows06464_06528 :=
  screenA101300Block06464_06496.append screenA101300Block06496_06528

def screenA101300Rows06400_06528 : List CellEndpoint := screenA101300Rows06400_06464++screenA101300Rows06464_06528
theorem screenA101300Block06400_06528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06400 screenA101300Boundary06528 screenA101300Rows06400_06528 :=
  screenA101300Block06400_06464.append screenA101300Block06464_06528

def screenA101300Rows06528_06592 : List CellEndpoint := screenA101300Rows06528_06560++screenA101300Rows06560_06592
theorem screenA101300Block06528_06592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06528 screenA101300Boundary06592 screenA101300Rows06528_06592 :=
  screenA101300Block06528_06560.append screenA101300Block06560_06592

def screenA101300Rows06592_06656 : List CellEndpoint := screenA101300Rows06592_06624++screenA101300Rows06624_06656
theorem screenA101300Block06592_06656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06592 screenA101300Boundary06656 screenA101300Rows06592_06656 :=
  screenA101300Block06592_06624.append screenA101300Block06624_06656

def screenA101300Rows06528_06656 : List CellEndpoint := screenA101300Rows06528_06592++screenA101300Rows06592_06656
theorem screenA101300Block06528_06656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06528 screenA101300Boundary06656 screenA101300Rows06528_06656 :=
  screenA101300Block06528_06592.append screenA101300Block06592_06656

def screenA101300Rows06400_06656 : List CellEndpoint := screenA101300Rows06400_06528++screenA101300Rows06528_06656
theorem screenA101300Block06400_06656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06400 screenA101300Boundary06656 screenA101300Rows06400_06656 :=
  screenA101300Block06400_06528.append screenA101300Block06528_06656

def screenA101300Rows06144_06656 : List CellEndpoint := screenA101300Rows06144_06400++screenA101300Rows06400_06656
theorem screenA101300Block06144_06656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary06144 screenA101300Boundary06656 screenA101300Rows06144_06656 :=
  screenA101300Block06144_06400.append screenA101300Block06400_06656

end V8.RealModel.ScreenGrid
