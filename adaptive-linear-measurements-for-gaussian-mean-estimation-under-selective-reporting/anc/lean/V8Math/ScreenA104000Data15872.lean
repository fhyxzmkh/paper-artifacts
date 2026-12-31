import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows15872_15904 : List CellEndpoint := [
  ⟨2987857,3325316⟩,
  ⟨2987816,3325281⟩,
  ⟨2987775,3325246⟩,
  ⟨2987733,3325210⟩,
  ⟨2987692,3325175⟩,
  ⟨2987650,3325140⟩,
  ⟨2987609,3325105⟩,
  ⟨2987567,3325070⟩,
  ⟨2987526,3325035⟩,
  ⟨2987484,3325000⟩,
  ⟨2987443,3324965⟩,
  ⟨2987402,3324930⟩,
  ⟨2987360,3324894⟩,
  ⟨2987319,3324859⟩,
  ⟨2987277,3324824⟩,
  ⟨2987236,3324789⟩,
  ⟨2987195,3324754⟩,
  ⟨2987153,3324719⟩,
  ⟨2987112,3324684⟩,
  ⟨2987070,3324649⟩,
  ⟨2987029,3324614⟩,
  ⟨2986987,3324579⟩,
  ⟨2986946,3324543⟩,
  ⟨2986905,3324508⟩,
  ⟨2986863,3324473⟩,
  ⟨2986822,3324438⟩,
  ⟨2986780,3324403⟩,
  ⟨2986739,3324368⟩,
  ⟨2986698,3324333⟩,
  ⟨2986656,3324298⟩,
  ⟨2986615,3324263⟩,
  ⟨2986573,3324228⟩
]

theorem screenA104000Block15872_15904 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15872 screenA104000Boundary15904 screenA104000Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15872 screenA104000Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15904_15936 : List CellEndpoint := [
  ⟨2986532,3324193⟩,
  ⟨2986491,3324158⟩,
  ⟨2986449,3324123⟩,
  ⟨2986408,3324088⟩,
  ⟨2986367,3324052⟩,
  ⟨2986325,3324017⟩,
  ⟨2986284,3323982⟩,
  ⟨2986242,3323947⟩,
  ⟨2986201,3323912⟩,
  ⟨2986160,3323877⟩,
  ⟨2986118,3323842⟩,
  ⟨2986077,3323807⟩,
  ⟨2986035,3323772⟩,
  ⟨2985994,3323737⟩,
  ⟨2985953,3323702⟩,
  ⟨2985911,3323667⟩,
  ⟨2985870,3323632⟩,
  ⟨2985829,3323597⟩,
  ⟨2985787,3323562⟩,
  ⟨2985746,3323527⟩,
  ⟨2985705,3323492⟩,
  ⟨2985663,3323457⟩,
  ⟨2985622,3323422⟩,
  ⟨2985581,3323387⟩,
  ⟨2985539,3323352⟩,
  ⟨2985498,3323317⟩,
  ⟨2985456,3323282⟩,
  ⟨2985415,3323247⟩,
  ⟨2985374,3323212⟩,
  ⟨2985332,3323177⟩,
  ⟨2985291,3323141⟩,
  ⟨2985250,3323106⟩
]

theorem screenA104000Block15904_15936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15904 screenA104000Boundary15936 screenA104000Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15904 screenA104000Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15936_15968 : List CellEndpoint := [
  ⟨2985208,3323071⟩,
  ⟨2985167,3323036⟩,
  ⟨2985126,3323001⟩,
  ⟨2985084,3322966⟩,
  ⟨2985043,3322931⟩,
  ⟨2985002,3322896⟩,
  ⟨2984960,3322861⟩,
  ⟨2984919,3322826⟩,
  ⟨2984878,3322791⟩,
  ⟨2984836,3322756⟩,
  ⟨2984795,3322721⟩,
  ⟨2984754,3322686⟩,
  ⟨2984712,3322652⟩,
  ⟨2984671,3322617⟩,
  ⟨2984630,3322582⟩,
  ⟨2984588,3322547⟩,
  ⟨2984547,3322512⟩,
  ⟨2984506,3322477⟩,
  ⟨2984465,3322442⟩,
  ⟨2984423,3322407⟩,
  ⟨2984382,3322372⟩,
  ⟨2984341,3322337⟩,
  ⟨2984299,3322302⟩,
  ⟨2984258,3322267⟩,
  ⟨2984217,3322232⟩,
  ⟨2984175,3322197⟩,
  ⟨2984134,3322162⟩,
  ⟨2984093,3322127⟩,
  ⟨2984052,3322092⟩,
  ⟨2984010,3322057⟩,
  ⟨2983969,3322022⟩,
  ⟨2983928,3321987⟩
]

theorem screenA104000Block15936_15968 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15936 screenA104000Boundary15968 screenA104000Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15936 screenA104000Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15968_16000 : List CellEndpoint := [
  ⟨2983886,3321952⟩,
  ⟨2983845,3321917⟩,
  ⟨2983804,3321882⟩,
  ⟨2983763,3321847⟩,
  ⟨2983721,3321812⟩,
  ⟨2983680,3321777⟩,
  ⟨2983639,3321743⟩,
  ⟨2983598,3321708⟩,
  ⟨2983556,3321673⟩,
  ⟨2983515,3321638⟩,
  ⟨2983474,3321603⟩,
  ⟨2983432,3321568⟩,
  ⟨2983391,3321533⟩,
  ⟨2983350,3321498⟩,
  ⟨2983309,3321463⟩,
  ⟨2983267,3321428⟩,
  ⟨2983226,3321393⟩,
  ⟨2983185,3321358⟩,
  ⟨2983144,3321323⟩,
  ⟨2983102,3321288⟩,
  ⟨2983061,3321254⟩,
  ⟨2983020,3321219⟩,
  ⟨2982979,3321184⟩,
  ⟨2982937,3321149⟩,
  ⟨2982896,3321114⟩,
  ⟨2982855,3321079⟩,
  ⟨2982814,3321044⟩,
  ⟨2982773,3321009⟩,
  ⟨2982731,3320974⟩,
  ⟨2982690,3320939⟩,
  ⟨2982649,3320905⟩,
  ⟨2982608,3320870⟩
]

theorem screenA104000Block15968_16000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15968 screenA104000Boundary16000 screenA104000Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 15968 screenA104000Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16000_16032 : List CellEndpoint := [
  ⟨2982566,3320835⟩,
  ⟨2982525,3320800⟩,
  ⟨2982484,3320765⟩,
  ⟨2982443,3320730⟩,
  ⟨2982402,3320695⟩,
  ⟨2982360,3320660⟩,
  ⟨2982319,3320625⟩,
  ⟨2982278,3320591⟩,
  ⟨2982237,3320556⟩,
  ⟨2982195,3320521⟩,
  ⟨2982154,3320486⟩,
  ⟨2982113,3320451⟩,
  ⟨2982072,3320416⟩,
  ⟨2982031,3320381⟩,
  ⟨2981989,3320347⟩,
  ⟨2981948,3320312⟩,
  ⟨2981907,3320277⟩,
  ⟨2981866,3320242⟩,
  ⟨2981825,3320207⟩,
  ⟨2981784,3320172⟩,
  ⟨2981742,3320137⟩,
  ⟨2981701,3320103⟩,
  ⟨2981660,3320068⟩,
  ⟨2981619,3320033⟩,
  ⟨2981578,3319998⟩,
  ⟨2981536,3319963⟩,
  ⟨2981495,3319928⟩,
  ⟨2981454,3319893⟩,
  ⟨2981413,3319859⟩,
  ⟨2981372,3319824⟩,
  ⟨2981331,3319789⟩,
  ⟨2981289,3319754⟩
]

theorem screenA104000Block16000_16032 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16000 screenA104000Boundary16032 screenA104000Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16000 screenA104000Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16032_16064 : List CellEndpoint := [
  ⟨2981248,3319719⟩,
  ⟨2981207,3319684⟩,
  ⟨2981166,3319650⟩,
  ⟨2981125,3319615⟩,
  ⟨2981084,3319580⟩,
  ⟨2981042,3319545⟩,
  ⟨2981001,3319510⟩,
  ⟨2980960,3319476⟩,
  ⟨2980919,3319441⟩,
  ⟨2980878,3319406⟩,
  ⟨2980837,3319371⟩,
  ⟨2980795,3319336⟩,
  ⟨2980754,3319301⟩,
  ⟨2980713,3319267⟩,
  ⟨2980672,3319232⟩,
  ⟨2980631,3319197⟩,
  ⟨2980590,3319162⟩,
  ⟨2980549,3319127⟩,
  ⟨2980507,3319093⟩,
  ⟨2980466,3319058⟩,
  ⟨2980425,3319023⟩,
  ⟨2980384,3318988⟩,
  ⟨2980343,3318953⟩,
  ⟨2980302,3318919⟩,
  ⟨2980261,3318884⟩,
  ⟨2980220,3318849⟩,
  ⟨2980178,3318814⟩,
  ⟨2980137,3318780⟩,
  ⟨2980096,3318745⟩,
  ⟨2980055,3318710⟩,
  ⟨2980014,3318675⟩,
  ⟨2979973,3318640⟩
]

theorem screenA104000Block16032_16064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16032 screenA104000Boundary16064 screenA104000Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16032 screenA104000Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16064_16096 : List CellEndpoint := [
  ⟨2979932,3318606⟩,
  ⟨2979891,3318571⟩,
  ⟨2979850,3318536⟩,
  ⟨2979808,3318501⟩,
  ⟨2979767,3318467⟩,
  ⟨2979726,3318432⟩,
  ⟨2979685,3318397⟩,
  ⟨2979644,3318362⟩,
  ⟨2979603,3318328⟩,
  ⟨2979562,3318293⟩,
  ⟨2979521,3318258⟩,
  ⟨2979480,3318223⟩,
  ⟨2979439,3318189⟩,
  ⟨2979398,3318154⟩,
  ⟨2979356,3318119⟩,
  ⟨2979315,3318084⟩,
  ⟨2979274,3318050⟩,
  ⟨2979233,3318015⟩,
  ⟨2979192,3317980⟩,
  ⟨2979151,3317945⟩,
  ⟨2979110,3317911⟩,
  ⟨2979069,3317876⟩,
  ⟨2979028,3317841⟩,
  ⟨2978987,3317806⟩,
  ⟨2978946,3317772⟩,
  ⟨2978905,3317737⟩,
  ⟨2978863,3317702⟩,
  ⟨2978822,3317668⟩,
  ⟨2978781,3317633⟩,
  ⟨2978740,3317598⟩,
  ⟨2978699,3317563⟩,
  ⟨2978658,3317529⟩
]

theorem screenA104000Block16064_16096 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16064 screenA104000Boundary16096 screenA104000Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16064 screenA104000Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16096_16128 : List CellEndpoint := [
  ⟨2978617,3317494⟩,
  ⟨2978576,3317459⟩,
  ⟨2978535,3317425⟩,
  ⟨2978494,3317390⟩,
  ⟨2978453,3317355⟩,
  ⟨2978412,3317320⟩,
  ⟨2978371,3317286⟩,
  ⟨2978330,3317251⟩,
  ⟨2978289,3317216⟩,
  ⟨2978248,3317182⟩,
  ⟨2978207,3317147⟩,
  ⟨2978166,3317112⟩,
  ⟨2978125,3317078⟩,
  ⟨2978083,3317043⟩,
  ⟨2978042,3317008⟩,
  ⟨2978001,3316974⟩,
  ⟨2977960,3316939⟩,
  ⟨2977919,3316904⟩,
  ⟨2977878,3316869⟩,
  ⟨2977837,3316835⟩,
  ⟨2977796,3316800⟩,
  ⟨2977755,3316765⟩,
  ⟨2977714,3316731⟩,
  ⟨2977673,3316696⟩,
  ⟨2977632,3316661⟩,
  ⟨2977591,3316627⟩,
  ⟨2977550,3316592⟩,
  ⟨2977509,3316557⟩,
  ⟨2977468,3316523⟩,
  ⟨2977427,3316488⟩,
  ⟨2977386,3316453⟩,
  ⟨2977345,3316419⟩
]

theorem screenA104000Block16096_16128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16096 screenA104000Boundary16128 screenA104000Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16096 screenA104000Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16128_16160 : List CellEndpoint := [
  ⟨2977304,3316384⟩,
  ⟨2977263,3316350⟩,
  ⟨2977222,3316315⟩,
  ⟨2977181,3316280⟩,
  ⟨2977140,3316246⟩,
  ⟨2977099,3316211⟩,
  ⟨2977058,3316176⟩,
  ⟨2977017,3316142⟩,
  ⟨2976976,3316107⟩,
  ⟨2976935,3316072⟩,
  ⟨2976894,3316038⟩,
  ⟨2976853,3316003⟩,
  ⟨2976812,3315968⟩,
  ⟨2976771,3315934⟩,
  ⟨2976730,3315899⟩,
  ⟨2976689,3315865⟩,
  ⟨2976648,3315830⟩,
  ⟨2976607,3315795⟩,
  ⟨2976566,3315761⟩,
  ⟨2976525,3315726⟩,
  ⟨2976485,3315692⟩,
  ⟨2976444,3315657⟩,
  ⟨2976403,3315622⟩,
  ⟨2976362,3315588⟩,
  ⟨2976321,3315553⟩,
  ⟨2976280,3315518⟩,
  ⟨2976239,3315484⟩,
  ⟨2976198,3315449⟩,
  ⟨2976157,3315415⟩,
  ⟨2976116,3315380⟩,
  ⟨2976075,3315345⟩,
  ⟨2976034,3315311⟩
]

theorem screenA104000Block16128_16160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16128 screenA104000Boundary16160 screenA104000Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16128 screenA104000Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16160_16192 : List CellEndpoint := [
  ⟨2975993,3315276⟩,
  ⟨2975952,3315242⟩,
  ⟨2975911,3315207⟩,
  ⟨2975870,3315172⟩,
  ⟨2975829,3315138⟩,
  ⟨2975788,3315103⟩,
  ⟨2975747,3315069⟩,
  ⟨2975706,3315034⟩,
  ⟨2975666,3315000⟩,
  ⟨2975625,3314965⟩,
  ⟨2975584,3314930⟩,
  ⟨2975543,3314896⟩,
  ⟨2975502,3314861⟩,
  ⟨2975461,3314827⟩,
  ⟨2975420,3314792⟩,
  ⟨2975379,3314758⟩,
  ⟨2975338,3314723⟩,
  ⟨2975297,3314688⟩,
  ⟨2975256,3314654⟩,
  ⟨2975215,3314619⟩,
  ⟨2975174,3314585⟩,
  ⟨2975134,3314550⟩,
  ⟨2975093,3314516⟩,
  ⟨2975052,3314481⟩,
  ⟨2975011,3314447⟩,
  ⟨2974970,3314412⟩,
  ⟨2974929,3314377⟩,
  ⟨2974888,3314343⟩,
  ⟨2974847,3314308⟩,
  ⟨2974806,3314274⟩,
  ⟨2974765,3314239⟩,
  ⟨2974725,3314205⟩
]

theorem screenA104000Block16160_16192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16160 screenA104000Boundary16192 screenA104000Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16160 screenA104000Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16192_16224 : List CellEndpoint := [
  ⟨2974684,3314170⟩,
  ⟨2974643,3314136⟩,
  ⟨2974602,3314101⟩,
  ⟨2974561,3314067⟩,
  ⟨2974520,3314032⟩,
  ⟨2974479,3313998⟩,
  ⟨2974438,3313963⟩,
  ⟨2974398,3313928⟩,
  ⟨2974357,3313894⟩,
  ⟨2974316,3313859⟩,
  ⟨2974275,3313825⟩,
  ⟨2974234,3313790⟩,
  ⟨2974193,3313756⟩,
  ⟨2974152,3313721⟩,
  ⟨2974111,3313687⟩,
  ⟨2974071,3313652⟩,
  ⟨2974030,3313618⟩,
  ⟨2973989,3313583⟩,
  ⟨2973948,3313549⟩,
  ⟨2973907,3313514⟩,
  ⟨2973866,3313480⟩,
  ⟨2973825,3313445⟩,
  ⟨2973785,3313411⟩,
  ⟨2973744,3313376⟩,
  ⟨2973703,3313342⟩,
  ⟨2973662,3313307⟩,
  ⟨2973621,3313273⟩,
  ⟨2973580,3313238⟩,
  ⟨2973540,3313204⟩,
  ⟨2973499,3313169⟩,
  ⟨2973458,3313135⟩,
  ⟨2973417,3313100⟩
]

theorem screenA104000Block16192_16224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16192 screenA104000Boundary16224 screenA104000Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16192 screenA104000Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16224_16256 : List CellEndpoint := [
  ⟨2973376,3313066⟩,
  ⟨2973335,3313032⟩,
  ⟨2973295,3312997⟩,
  ⟨2973254,3312963⟩,
  ⟨2973213,3312928⟩,
  ⟨2973172,3312894⟩,
  ⟨2973131,3312859⟩,
  ⟨2973090,3312825⟩,
  ⟨2973050,3312790⟩,
  ⟨2973009,3312756⟩,
  ⟨2972968,3312721⟩,
  ⟨2972927,3312687⟩,
  ⟨2972886,3312652⟩,
  ⟨2972846,3312618⟩,
  ⟨2972805,3312583⟩,
  ⟨2972764,3312549⟩,
  ⟨2972723,3312515⟩,
  ⟨2972682,3312480⟩,
  ⟨2972641,3312446⟩,
  ⟨2972601,3312411⟩,
  ⟨2972560,3312377⟩,
  ⟨2972519,3312342⟩,
  ⟨2972478,3312308⟩,
  ⟨2972437,3312273⟩,
  ⟨2972397,3312239⟩,
  ⟨2972356,3312205⟩,
  ⟨2972315,3312170⟩,
  ⟨2972274,3312136⟩,
  ⟨2972233,3312101⟩,
  ⟨2972193,3312067⟩,
  ⟨2972152,3312032⟩,
  ⟨2972111,3311998⟩
]

theorem screenA104000Block16224_16256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16224 screenA104000Boundary16256 screenA104000Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16224 screenA104000Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16256_16288 : List CellEndpoint := [
  ⟨2972070,3311964⟩,
  ⟨2972030,3311929⟩,
  ⟨2971989,3311895⟩,
  ⟨2971948,3311860⟩,
  ⟨2971907,3311826⟩,
  ⟨2971866,3311792⟩,
  ⟨2971826,3311757⟩,
  ⟨2971785,3311723⟩,
  ⟨2971744,3311688⟩,
  ⟨2971703,3311654⟩,
  ⟨2971663,3311620⟩,
  ⟨2971622,3311585⟩,
  ⟨2971581,3311551⟩,
  ⟨2971540,3311516⟩,
  ⟨2971500,3311482⟩,
  ⟨2971459,3311448⟩,
  ⟨2971418,3311413⟩,
  ⟨2971377,3311379⟩,
  ⟨2971336,3311344⟩,
  ⟨2971296,3311310⟩,
  ⟨2971255,3311276⟩,
  ⟨2971214,3311241⟩,
  ⟨2971174,3311207⟩,
  ⟨2971133,3311172⟩,
  ⟨2971092,3311138⟩,
  ⟨2971051,3311104⟩,
  ⟨2971011,3311069⟩,
  ⟨2970970,3311035⟩,
  ⟨2970929,3311001⟩,
  ⟨2970888,3310966⟩,
  ⟨2970848,3310932⟩,
  ⟨2970807,3310898⟩
]

theorem screenA104000Block16256_16288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16256 screenA104000Boundary16288 screenA104000Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16256 screenA104000Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16288_16320 : List CellEndpoint := [
  ⟨2970766,3310863⟩,
  ⟨2970725,3310829⟩,
  ⟨2970685,3310794⟩,
  ⟨2970644,3310760⟩,
  ⟨2970603,3310726⟩,
  ⟨2970563,3310691⟩,
  ⟨2970522,3310657⟩,
  ⟨2970481,3310623⟩,
  ⟨2970440,3310588⟩,
  ⟨2970400,3310554⟩,
  ⟨2970359,3310520⟩,
  ⟨2970318,3310485⟩,
  ⟨2970278,3310451⟩,
  ⟨2970237,3310417⟩,
  ⟨2970196,3310382⟩,
  ⟨2970155,3310348⟩,
  ⟨2970115,3310314⟩,
  ⟨2970074,3310279⟩,
  ⟨2970033,3310245⟩,
  ⟨2969993,3310211⟩,
  ⟨2969952,3310176⟩,
  ⟨2969911,3310142⟩,
  ⟨2969871,3310108⟩,
  ⟨2969830,3310073⟩,
  ⟨2969789,3310039⟩,
  ⟨2969749,3310005⟩,
  ⟨2969708,3309970⟩,
  ⟨2969667,3309936⟩,
  ⟨2969626,3309902⟩,
  ⟨2969586,3309867⟩,
  ⟨2969545,3309833⟩,
  ⟨2969504,3309799⟩
]

theorem screenA104000Block16288_16320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16288 screenA104000Boundary16320 screenA104000Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16288 screenA104000Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16320_16352 : List CellEndpoint := [
  ⟨2969464,3309764⟩,
  ⟨2969423,3309730⟩,
  ⟨2969382,3309696⟩,
  ⟨2969342,3309662⟩,
  ⟨2969301,3309627⟩,
  ⟨2969260,3309593⟩,
  ⟨2969220,3309559⟩,
  ⟨2969179,3309524⟩,
  ⟨2969139,3309490⟩,
  ⟨2969098,3309456⟩,
  ⟨2969057,3309422⟩,
  ⟨2969017,3309387⟩,
  ⟨2968976,3309353⟩,
  ⟨2968935,3309319⟩,
  ⟨2968895,3309284⟩,
  ⟨2968854,3309250⟩,
  ⟨2968813,3309216⟩,
  ⟨2968773,3309182⟩,
  ⟨2968732,3309147⟩,
  ⟨2968691,3309113⟩,
  ⟨2968651,3309079⟩,
  ⟨2968610,3309044⟩,
  ⟨2968569,3309010⟩,
  ⟨2968529,3308976⟩,
  ⟨2968488,3308942⟩,
  ⟨2968448,3308907⟩,
  ⟨2968407,3308873⟩,
  ⟨2968366,3308839⟩,
  ⟨2968326,3308805⟩,
  ⟨2968285,3308770⟩,
  ⟨2968245,3308736⟩,
  ⟨2968204,3308702⟩
]

theorem screenA104000Block16320_16352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16320 screenA104000Boundary16352 screenA104000Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16320 screenA104000Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows16352_16384 : List CellEndpoint := [
  ⟨2968163,3308668⟩,
  ⟨2968123,3308633⟩,
  ⟨2968082,3308599⟩,
  ⟨2968041,3308565⟩,
  ⟨2968001,3308531⟩,
  ⟨2967960,3308496⟩,
  ⟨2967920,3308462⟩,
  ⟨2967879,3308428⟩,
  ⟨2967838,3308394⟩,
  ⟨2967798,3308360⟩,
  ⟨2967757,3308325⟩,
  ⟨2967717,3308291⟩,
  ⟨2967676,3308257⟩,
  ⟨2967635,3308223⟩,
  ⟨2967595,3308188⟩,
  ⟨2967554,3308154⟩,
  ⟨2967514,3308120⟩,
  ⟨2967473,3308086⟩,
  ⟨2967432,3308052⟩,
  ⟨2967392,3308017⟩,
  ⟨2967351,3307983⟩,
  ⟨2967311,3307949⟩,
  ⟨2967270,3307915⟩,
  ⟨2967230,3307880⟩,
  ⟨2967189,3307846⟩,
  ⟨2967148,3307812⟩,
  ⟨2967108,3307778⟩,
  ⟨2967067,3307744⟩,
  ⟨2967027,3307709⟩,
  ⟨2966986,3307675⟩,
  ⟨2966946,3307641⟩,
  ⟨2966905,3307607⟩
]

theorem screenA104000Block16352_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16352 screenA104000Boundary16384 screenA104000Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 16352 screenA104000Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows15872_15936 : List CellEndpoint := screenA104000Rows15872_15904++screenA104000Rows15904_15936
theorem screenA104000Block15872_15936 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15872 screenA104000Boundary15936 screenA104000Rows15872_15936 :=
  screenA104000Block15872_15904.append screenA104000Block15904_15936

def screenA104000Rows15936_16000 : List CellEndpoint := screenA104000Rows15936_15968++screenA104000Rows15968_16000
theorem screenA104000Block15936_16000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15936 screenA104000Boundary16000 screenA104000Rows15936_16000 :=
  screenA104000Block15936_15968.append screenA104000Block15968_16000

def screenA104000Rows15872_16000 : List CellEndpoint := screenA104000Rows15872_15936++screenA104000Rows15936_16000
theorem screenA104000Block15872_16000 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15872 screenA104000Boundary16000 screenA104000Rows15872_16000 :=
  screenA104000Block15872_15936.append screenA104000Block15936_16000

def screenA104000Rows16000_16064 : List CellEndpoint := screenA104000Rows16000_16032++screenA104000Rows16032_16064
theorem screenA104000Block16000_16064 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16000 screenA104000Boundary16064 screenA104000Rows16000_16064 :=
  screenA104000Block16000_16032.append screenA104000Block16032_16064

def screenA104000Rows16064_16128 : List CellEndpoint := screenA104000Rows16064_16096++screenA104000Rows16096_16128
theorem screenA104000Block16064_16128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16064 screenA104000Boundary16128 screenA104000Rows16064_16128 :=
  screenA104000Block16064_16096.append screenA104000Block16096_16128

def screenA104000Rows16000_16128 : List CellEndpoint := screenA104000Rows16000_16064++screenA104000Rows16064_16128
theorem screenA104000Block16000_16128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16000 screenA104000Boundary16128 screenA104000Rows16000_16128 :=
  screenA104000Block16000_16064.append screenA104000Block16064_16128

def screenA104000Rows15872_16128 : List CellEndpoint := screenA104000Rows15872_16000++screenA104000Rows16000_16128
theorem screenA104000Block15872_16128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15872 screenA104000Boundary16128 screenA104000Rows15872_16128 :=
  screenA104000Block15872_16000.append screenA104000Block16000_16128

def screenA104000Rows16128_16192 : List CellEndpoint := screenA104000Rows16128_16160++screenA104000Rows16160_16192
theorem screenA104000Block16128_16192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16128 screenA104000Boundary16192 screenA104000Rows16128_16192 :=
  screenA104000Block16128_16160.append screenA104000Block16160_16192

def screenA104000Rows16192_16256 : List CellEndpoint := screenA104000Rows16192_16224++screenA104000Rows16224_16256
theorem screenA104000Block16192_16256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16192 screenA104000Boundary16256 screenA104000Rows16192_16256 :=
  screenA104000Block16192_16224.append screenA104000Block16224_16256

def screenA104000Rows16128_16256 : List CellEndpoint := screenA104000Rows16128_16192++screenA104000Rows16192_16256
theorem screenA104000Block16128_16256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16128 screenA104000Boundary16256 screenA104000Rows16128_16256 :=
  screenA104000Block16128_16192.append screenA104000Block16192_16256

def screenA104000Rows16256_16320 : List CellEndpoint := screenA104000Rows16256_16288++screenA104000Rows16288_16320
theorem screenA104000Block16256_16320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16256 screenA104000Boundary16320 screenA104000Rows16256_16320 :=
  screenA104000Block16256_16288.append screenA104000Block16288_16320

def screenA104000Rows16320_16384 : List CellEndpoint := screenA104000Rows16320_16352++screenA104000Rows16352_16384
theorem screenA104000Block16320_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16320 screenA104000Boundary16384 screenA104000Rows16320_16384 :=
  screenA104000Block16320_16352.append screenA104000Block16352_16384

def screenA104000Rows16256_16384 : List CellEndpoint := screenA104000Rows16256_16320++screenA104000Rows16320_16384
theorem screenA104000Block16256_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16256 screenA104000Boundary16384 screenA104000Rows16256_16384 :=
  screenA104000Block16256_16320.append screenA104000Block16320_16384

def screenA104000Rows16128_16384 : List CellEndpoint := screenA104000Rows16128_16256++screenA104000Rows16256_16384
theorem screenA104000Block16128_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary16128 screenA104000Boundary16384 screenA104000Rows16128_16384 :=
  screenA104000Block16128_16256.append screenA104000Block16256_16384

def screenA104000Rows15872_16384 : List CellEndpoint := screenA104000Rows15872_16128++screenA104000Rows16128_16384
theorem screenA104000Block15872_16384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary15872 screenA104000Boundary16384 screenA104000Rows15872_16384 :=
  screenA104000Block15872_16128.append screenA104000Block16128_16384

end V8.RealModel.ScreenGrid
