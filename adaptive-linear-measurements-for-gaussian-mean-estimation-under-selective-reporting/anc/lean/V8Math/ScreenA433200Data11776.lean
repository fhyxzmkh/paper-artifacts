import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows11776_11808 : List CellEndpoint := [
  ⟨3594046,3874244⟩,
  ⟨3594001,3874203⟩,
  ⟨3593955,3874161⟩,
  ⟨3593910,3874120⟩,
  ⟨3593864,3874079⟩,
  ⟨3593819,3874037⟩,
  ⟨3593773,3873996⟩,
  ⟨3593727,3873955⟩,
  ⟨3593682,3873913⟩,
  ⟨3593636,3873872⟩,
  ⟨3593591,3873831⟩,
  ⟨3593545,3873789⟩,
  ⟨3593500,3873748⟩,
  ⟨3593454,3873707⟩,
  ⟨3593409,3873665⟩,
  ⟨3593363,3873624⟩,
  ⟨3593318,3873583⟩,
  ⟨3593272,3873541⟩,
  ⟨3593227,3873500⟩,
  ⟨3593182,3873459⟩,
  ⟨3593136,3873417⟩,
  ⟨3593091,3873376⟩,
  ⟨3593045,3873335⟩,
  ⟨3593000,3873293⟩,
  ⟨3592954,3873252⟩,
  ⟨3592909,3873211⟩,
  ⟨3592863,3873170⟩,
  ⟨3592818,3873128⟩,
  ⟨3592772,3873087⟩,
  ⟨3592727,3873046⟩,
  ⟨3592681,3873005⟩,
  ⟨3592636,3872963⟩
]

theorem screenA433200Block11776_11808 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11776 screenA433200Boundary11808 screenA433200Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11776 screenA433200Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11808_11840 : List CellEndpoint := [
  ⟨3592591,3872922⟩,
  ⟨3592545,3872881⟩,
  ⟨3592500,3872839⟩,
  ⟨3592454,3872798⟩,
  ⟨3592409,3872757⟩,
  ⟨3592363,3872716⟩,
  ⟨3592318,3872674⟩,
  ⟨3592273,3872633⟩,
  ⟨3592227,3872592⟩,
  ⟨3592182,3872551⟩,
  ⟨3592136,3872509⟩,
  ⟨3592091,3872468⟩,
  ⟨3592045,3872427⟩,
  ⟨3592000,3872386⟩,
  ⟨3591955,3872345⟩,
  ⟨3591909,3872303⟩,
  ⟨3591864,3872262⟩,
  ⟨3591819,3872221⟩,
  ⟨3591773,3872180⟩,
  ⟨3591728,3872139⟩,
  ⟨3591682,3872097⟩,
  ⟨3591637,3872056⟩,
  ⟨3591592,3872015⟩,
  ⟨3591546,3871974⟩,
  ⟨3591501,3871933⟩,
  ⟨3591456,3871891⟩,
  ⟨3591410,3871850⟩,
  ⟨3591365,3871809⟩,
  ⟨3591319,3871768⟩,
  ⟨3591274,3871727⟩,
  ⟨3591229,3871685⟩,
  ⟨3591183,3871644⟩
]

theorem screenA433200Block11808_11840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11808 screenA433200Boundary11840 screenA433200Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11808 screenA433200Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11840_11872 : List CellEndpoint := [
  ⟨3591138,3871603⟩,
  ⟨3591093,3871562⟩,
  ⟨3591047,3871521⟩,
  ⟨3591002,3871480⟩,
  ⟨3590957,3871438⟩,
  ⟨3590911,3871397⟩,
  ⟨3590866,3871356⟩,
  ⟨3590821,3871315⟩,
  ⟨3590775,3871274⟩,
  ⟨3590730,3871233⟩,
  ⟨3590685,3871192⟩,
  ⟨3590639,3871150⟩,
  ⟨3590594,3871109⟩,
  ⟨3590549,3871068⟩,
  ⟨3590503,3871027⟩,
  ⟨3590458,3870986⟩,
  ⟨3590413,3870945⟩,
  ⟨3590368,3870904⟩,
  ⟨3590322,3870863⟩,
  ⟨3590277,3870821⟩,
  ⟨3590232,3870780⟩,
  ⟨3590186,3870739⟩,
  ⟨3590141,3870698⟩,
  ⟨3590096,3870657⟩,
  ⟨3590051,3870616⟩,
  ⟨3590005,3870575⟩,
  ⟨3589960,3870534⟩,
  ⟨3589915,3870493⟩,
  ⟨3589870,3870452⟩,
  ⟨3589824,3870411⟩,
  ⟨3589779,3870369⟩,
  ⟨3589734,3870328⟩
]

theorem screenA433200Block11840_11872 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11840 screenA433200Boundary11872 screenA433200Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11840 screenA433200Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11872_11904 : List CellEndpoint := [
  ⟨3589688,3870287⟩,
  ⟨3589643,3870246⟩,
  ⟨3589598,3870205⟩,
  ⟨3589553,3870164⟩,
  ⟨3589508,3870123⟩,
  ⟨3589462,3870082⟩,
  ⟨3589417,3870041⟩,
  ⟨3589372,3870000⟩,
  ⟨3589327,3869959⟩,
  ⟨3589281,3869918⟩,
  ⟨3589236,3869877⟩,
  ⟨3589191,3869836⟩,
  ⟨3589146,3869795⟩,
  ⟨3589101,3869754⟩,
  ⟨3589055,3869713⟩,
  ⟨3589010,3869672⟩,
  ⟨3588965,3869631⟩,
  ⟨3588920,3869590⟩,
  ⟨3588875,3869549⟩,
  ⟨3588829,3869508⟩,
  ⟨3588784,3869467⟩,
  ⟨3588739,3869426⟩,
  ⟨3588694,3869385⟩,
  ⟨3588649,3869344⟩,
  ⟨3588603,3869303⟩,
  ⟨3588558,3869262⟩,
  ⟨3588513,3869221⟩,
  ⟨3588468,3869180⟩,
  ⟨3588423,3869139⟩,
  ⟨3588378,3869098⟩,
  ⟨3588332,3869057⟩,
  ⟨3588287,3869016⟩
]

theorem screenA433200Block11872_11904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11872 screenA433200Boundary11904 screenA433200Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11872 screenA433200Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11904_11936 : List CellEndpoint := [
  ⟨3588242,3868975⟩,
  ⟨3588197,3868934⟩,
  ⟨3588152,3868893⟩,
  ⟨3588107,3868852⟩,
  ⟨3588061,3868811⟩,
  ⟨3588016,3868770⟩,
  ⟨3587971,3868729⟩,
  ⟨3587926,3868688⟩,
  ⟨3587881,3868647⟩,
  ⟨3587836,3868606⟩,
  ⟨3587791,3868565⟩,
  ⟨3587746,3868524⟩,
  ⟨3587700,3868483⟩,
  ⟨3587655,3868442⟩,
  ⟨3587610,3868401⟩,
  ⟨3587565,3868361⟩,
  ⟨3587520,3868320⟩,
  ⟨3587475,3868279⟩,
  ⟨3587430,3868238⟩,
  ⟨3587385,3868197⟩,
  ⟨3587340,3868156⟩,
  ⟨3587295,3868115⟩,
  ⟨3587249,3868074⟩,
  ⟨3587204,3868033⟩,
  ⟨3587159,3867992⟩,
  ⟨3587114,3867951⟩,
  ⟨3587069,3867911⟩,
  ⟨3587024,3867870⟩,
  ⟨3586979,3867829⟩,
  ⟨3586934,3867788⟩,
  ⟨3586889,3867747⟩,
  ⟨3586844,3867706⟩
]

theorem screenA433200Block11904_11936 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11904 screenA433200Boundary11936 screenA433200Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11904 screenA433200Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11936_11968 : List CellEndpoint := [
  ⟨3586799,3867665⟩,
  ⟨3586754,3867624⟩,
  ⟨3586709,3867584⟩,
  ⟨3586664,3867543⟩,
  ⟨3586618,3867502⟩,
  ⟨3586573,3867461⟩,
  ⟨3586528,3867420⟩,
  ⟨3586483,3867379⟩,
  ⟨3586438,3867338⟩,
  ⟨3586393,3867298⟩,
  ⟨3586348,3867257⟩,
  ⟨3586303,3867216⟩,
  ⟨3586258,3867175⟩,
  ⟨3586213,3867134⟩,
  ⟨3586168,3867093⟩,
  ⟨3586123,3867053⟩,
  ⟨3586078,3867012⟩,
  ⟨3586033,3866971⟩,
  ⟨3585988,3866930⟩,
  ⟨3585943,3866889⟩,
  ⟨3585898,3866848⟩,
  ⟨3585853,3866808⟩,
  ⟨3585808,3866767⟩,
  ⟨3585763,3866726⟩,
  ⟨3585718,3866685⟩,
  ⟨3585673,3866644⟩,
  ⟨3585628,3866604⟩,
  ⟨3585583,3866563⟩,
  ⟨3585538,3866522⟩,
  ⟨3585493,3866481⟩,
  ⟨3585448,3866440⟩,
  ⟨3585403,3866400⟩
]

theorem screenA433200Block11936_11968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11936 screenA433200Boundary11968 screenA433200Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11936 screenA433200Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11968_12000 : List CellEndpoint := [
  ⟨3585358,3866359⟩,
  ⟨3585313,3866318⟩,
  ⟨3585268,3866277⟩,
  ⟨3585224,3866237⟩,
  ⟨3585179,3866196⟩,
  ⟨3585134,3866155⟩,
  ⟨3585089,3866114⟩,
  ⟨3585044,3866074⟩,
  ⟨3584999,3866033⟩,
  ⟨3584954,3865992⟩,
  ⟨3584909,3865951⟩,
  ⟨3584864,3865911⟩,
  ⟨3584819,3865870⟩,
  ⟨3584774,3865829⟩,
  ⟨3584729,3865788⟩,
  ⟨3584684,3865748⟩,
  ⟨3584639,3865707⟩,
  ⟨3584594,3865666⟩,
  ⟨3584550,3865625⟩,
  ⟨3584505,3865585⟩,
  ⟨3584460,3865544⟩,
  ⟨3584415,3865503⟩,
  ⟨3584370,3865463⟩,
  ⟨3584325,3865422⟩,
  ⟨3584280,3865381⟩,
  ⟨3584235,3865340⟩,
  ⟨3584190,3865300⟩,
  ⟨3584145,3865259⟩,
  ⟨3584101,3865218⟩,
  ⟨3584056,3865178⟩,
  ⟨3584011,3865137⟩,
  ⟨3583966,3865096⟩
]

theorem screenA433200Block11968_12000 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11968 screenA433200Boundary12000 screenA433200Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11968 screenA433200Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12000_12032 : List CellEndpoint := [
  ⟨3583921,3865056⟩,
  ⟨3583876,3865015⟩,
  ⟨3583831,3864974⟩,
  ⟨3583786,3864934⟩,
  ⟨3583742,3864893⟩,
  ⟨3583697,3864852⟩,
  ⟨3583652,3864812⟩,
  ⟨3583607,3864771⟩,
  ⟨3583562,3864730⟩,
  ⟨3583517,3864690⟩,
  ⟨3583473,3864649⟩,
  ⟨3583428,3864608⟩,
  ⟨3583383,3864568⟩,
  ⟨3583338,3864527⟩,
  ⟨3583293,3864486⟩,
  ⟨3583248,3864446⟩,
  ⟨3583204,3864405⟩,
  ⟨3583159,3864365⟩,
  ⟨3583114,3864324⟩,
  ⟨3583069,3864283⟩,
  ⟨3583024,3864243⟩,
  ⟨3582980,3864202⟩,
  ⟨3582935,3864161⟩,
  ⟨3582890,3864121⟩,
  ⟨3582845,3864080⟩,
  ⟨3582800,3864040⟩,
  ⟨3582756,3863999⟩,
  ⟨3582711,3863958⟩,
  ⟨3582666,3863918⟩,
  ⟨3582621,3863877⟩,
  ⟨3582576,3863837⟩,
  ⟨3582532,3863796⟩
]

theorem screenA433200Block12000_12032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12000 screenA433200Boundary12032 screenA433200Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12000 screenA433200Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12032_12064 : List CellEndpoint := [
  ⟨3582487,3863755⟩,
  ⟨3582442,3863715⟩,
  ⟨3582397,3863674⟩,
  ⟨3582353,3863634⟩,
  ⟨3582308,3863593⟩,
  ⟨3582263,3863553⟩,
  ⟨3582218,3863512⟩,
  ⟨3582174,3863471⟩,
  ⟨3582129,3863431⟩,
  ⟨3582084,3863390⟩,
  ⟨3582039,3863350⟩,
  ⟨3581995,3863309⟩,
  ⟨3581950,3863269⟩,
  ⟨3581905,3863228⟩,
  ⟨3581860,3863188⟩,
  ⟨3581816,3863147⟩,
  ⟨3581771,3863107⟩,
  ⟨3581726,3863066⟩,
  ⟨3581681,3863025⟩,
  ⟨3581637,3862985⟩,
  ⟨3581592,3862944⟩,
  ⟨3581547,3862904⟩,
  ⟨3581503,3862863⟩,
  ⟨3581458,3862823⟩,
  ⟨3581413,3862782⟩,
  ⟨3581368,3862742⟩,
  ⟨3581324,3862701⟩,
  ⟨3581279,3862661⟩,
  ⟨3581234,3862620⟩,
  ⟨3581190,3862580⟩,
  ⟨3581145,3862539⟩,
  ⟨3581100,3862499⟩
]

theorem screenA433200Block12032_12064 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12032 screenA433200Boundary12064 screenA433200Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12032 screenA433200Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12064_12096 : List CellEndpoint := [
  ⟨3581056,3862458⟩,
  ⟨3581011,3862418⟩,
  ⟨3580966,3862377⟩,
  ⟨3580922,3862337⟩,
  ⟨3580877,3862296⟩,
  ⟨3580832,3862256⟩,
  ⟨3580788,3862215⟩,
  ⟨3580743,3862175⟩,
  ⟨3580698,3862135⟩,
  ⟨3580654,3862094⟩,
  ⟨3580609,3862054⟩,
  ⟨3580564,3862013⟩,
  ⟨3580520,3861973⟩,
  ⟨3580475,3861932⟩,
  ⟨3580430,3861892⟩,
  ⟨3580386,3861851⟩,
  ⟨3580341,3861811⟩,
  ⟨3580296,3861770⟩,
  ⟨3580252,3861730⟩,
  ⟨3580207,3861690⟩,
  ⟨3580162,3861649⟩,
  ⟨3580118,3861609⟩,
  ⟨3580073,3861568⟩,
  ⟨3580029,3861528⟩,
  ⟨3579984,3861487⟩,
  ⟨3579939,3861447⟩,
  ⟨3579895,3861407⟩,
  ⟨3579850,3861366⟩,
  ⟨3579806,3861326⟩,
  ⟨3579761,3861285⟩,
  ⟨3579716,3861245⟩,
  ⟨3579672,3861205⟩
]

theorem screenA433200Block12064_12096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12064 screenA433200Boundary12096 screenA433200Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12064 screenA433200Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12096_12128 : List CellEndpoint := [
  ⟨3579627,3861164⟩,
  ⟨3579583,3861124⟩,
  ⟨3579538,3861083⟩,
  ⟨3579493,3861043⟩,
  ⟨3579449,3861003⟩,
  ⟨3579404,3860962⟩,
  ⟨3579360,3860922⟩,
  ⟨3579315,3860882⟩,
  ⟨3579271,3860841⟩,
  ⟨3579226,3860801⟩,
  ⟨3579181,3860760⟩,
  ⟨3579137,3860720⟩,
  ⟨3579092,3860680⟩,
  ⟨3579048,3860639⟩,
  ⟨3579003,3860599⟩,
  ⟨3578959,3860559⟩,
  ⟨3578914,3860518⟩,
  ⟨3578870,3860478⟩,
  ⟨3578825,3860438⟩,
  ⟨3578781,3860397⟩,
  ⟨3578736,3860357⟩,
  ⟨3578691,3860317⟩,
  ⟨3578647,3860276⟩,
  ⟨3578602,3860236⟩,
  ⟨3578558,3860196⟩,
  ⟨3578513,3860155⟩,
  ⟨3578469,3860115⟩,
  ⟨3578424,3860075⟩,
  ⟨3578380,3860034⟩,
  ⟨3578335,3859994⟩,
  ⟨3578291,3859954⟩,
  ⟨3578246,3859914⟩
]

theorem screenA433200Block12096_12128 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12096 screenA433200Boundary12128 screenA433200Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12096 screenA433200Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12128_12160 : List CellEndpoint := [
  ⟨3578202,3859873⟩,
  ⟨3578157,3859833⟩,
  ⟨3578113,3859793⟩,
  ⟨3578068,3859752⟩,
  ⟨3578024,3859712⟩,
  ⟨3577979,3859672⟩,
  ⟨3577935,3859631⟩,
  ⟨3577890,3859591⟩,
  ⟨3577846,3859551⟩,
  ⟨3577801,3859511⟩,
  ⟨3577757,3859470⟩,
  ⟨3577713,3859430⟩,
  ⟨3577668,3859390⟩,
  ⟨3577624,3859350⟩,
  ⟨3577579,3859309⟩,
  ⟨3577535,3859269⟩,
  ⟨3577490,3859229⟩,
  ⟨3577446,3859189⟩,
  ⟨3577401,3859148⟩,
  ⟨3577357,3859108⟩,
  ⟨3577312,3859068⟩,
  ⟨3577268,3859028⟩,
  ⟨3577224,3858987⟩,
  ⟨3577179,3858947⟩,
  ⟨3577135,3858907⟩,
  ⟨3577090,3858867⟩,
  ⟨3577046,3858826⟩,
  ⟨3577002,3858786⟩,
  ⟨3576957,3858746⟩,
  ⟨3576913,3858706⟩,
  ⟨3576868,3858666⟩,
  ⟨3576824,3858625⟩
]

theorem screenA433200Block12128_12160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12128 screenA433200Boundary12160 screenA433200Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12128 screenA433200Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12160_12192 : List CellEndpoint := [
  ⟨3576779,3858585⟩,
  ⟨3576735,3858545⟩,
  ⟨3576691,3858505⟩,
  ⟨3576646,3858465⟩,
  ⟨3576602,3858424⟩,
  ⟨3576558,3858384⟩,
  ⟨3576513,3858344⟩,
  ⟨3576469,3858304⟩,
  ⟨3576424,3858264⟩,
  ⟨3576380,3858223⟩,
  ⟨3576336,3858183⟩,
  ⟨3576291,3858143⟩,
  ⟨3576247,3858103⟩,
  ⟨3576202,3858063⟩,
  ⟨3576158,3858023⟩,
  ⟨3576114,3857982⟩,
  ⟨3576069,3857942⟩,
  ⟨3576025,3857902⟩,
  ⟨3575981,3857862⟩,
  ⟨3575936,3857822⟩,
  ⟨3575892,3857782⟩,
  ⟨3575848,3857742⟩,
  ⟨3575803,3857701⟩,
  ⟨3575759,3857661⟩,
  ⟨3575715,3857621⟩,
  ⟨3575670,3857581⟩,
  ⟨3575626,3857541⟩,
  ⟨3575582,3857501⟩,
  ⟨3575537,3857461⟩,
  ⟨3575493,3857420⟩,
  ⟨3575449,3857380⟩,
  ⟨3575404,3857340⟩
]

theorem screenA433200Block12160_12192 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12160 screenA433200Boundary12192 screenA433200Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12160 screenA433200Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12192_12224 : List CellEndpoint := [
  ⟨3575360,3857300⟩,
  ⟨3575316,3857260⟩,
  ⟨3575271,3857220⟩,
  ⟨3575227,3857180⟩,
  ⟨3575183,3857140⟩,
  ⟨3575139,3857100⟩,
  ⟨3575094,3857060⟩,
  ⟨3575050,3857019⟩,
  ⟨3575006,3856979⟩,
  ⟨3574961,3856939⟩,
  ⟨3574917,3856899⟩,
  ⟨3574873,3856859⟩,
  ⟨3574829,3856819⟩,
  ⟨3574784,3856779⟩,
  ⟨3574740,3856739⟩,
  ⟨3574696,3856699⟩,
  ⟨3574651,3856659⟩,
  ⟨3574607,3856619⟩,
  ⟨3574563,3856579⟩,
  ⟨3574519,3856539⟩,
  ⟨3574474,3856499⟩,
  ⟨3574430,3856458⟩,
  ⟨3574386,3856418⟩,
  ⟨3574342,3856378⟩,
  ⟨3574297,3856338⟩,
  ⟨3574253,3856298⟩,
  ⟨3574209,3856258⟩,
  ⟨3574165,3856218⟩,
  ⟨3574120,3856178⟩,
  ⟨3574076,3856138⟩,
  ⟨3574032,3856098⟩,
  ⟨3573988,3856058⟩
]

theorem screenA433200Block12192_12224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12192 screenA433200Boundary12224 screenA433200Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12192 screenA433200Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12224_12256 : List CellEndpoint := [
  ⟨3573944,3856018⟩,
  ⟨3573899,3855978⟩,
  ⟨3573855,3855938⟩,
  ⟨3573811,3855898⟩,
  ⟨3573767,3855858⟩,
  ⟨3573722,3855818⟩,
  ⟨3573678,3855778⟩,
  ⟨3573634,3855738⟩,
  ⟨3573590,3855698⟩,
  ⟨3573546,3855658⟩,
  ⟨3573501,3855618⟩,
  ⟨3573457,3855578⟩,
  ⟨3573413,3855538⟩,
  ⟨3573369,3855498⟩,
  ⟨3573325,3855458⟩,
  ⟨3573281,3855418⟩,
  ⟨3573236,3855378⟩,
  ⟨3573192,3855338⟩,
  ⟨3573148,3855298⟩,
  ⟨3573104,3855258⟩,
  ⟨3573060,3855218⟩,
  ⟨3573016,3855178⟩,
  ⟨3572971,3855138⟩,
  ⟨3572927,3855098⟩,
  ⟨3572883,3855059⟩,
  ⟨3572839,3855019⟩,
  ⟨3572795,3854979⟩,
  ⟨3572751,3854939⟩,
  ⟨3572706,3854899⟩,
  ⟨3572662,3854859⟩,
  ⟨3572618,3854819⟩,
  ⟨3572574,3854779⟩
]

theorem screenA433200Block12224_12256 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12224 screenA433200Boundary12256 screenA433200Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12224 screenA433200Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows12256_12288 : List CellEndpoint := [
  ⟨3572530,3854739⟩,
  ⟨3572486,3854699⟩,
  ⟨3572442,3854659⟩,
  ⟨3572397,3854619⟩,
  ⟨3572353,3854579⟩,
  ⟨3572309,3854539⟩,
  ⟨3572265,3854500⟩,
  ⟨3572221,3854460⟩,
  ⟨3572177,3854420⟩,
  ⟨3572133,3854380⟩,
  ⟨3572089,3854340⟩,
  ⟨3572045,3854300⟩,
  ⟨3572000,3854260⟩,
  ⟨3571956,3854220⟩,
  ⟨3571912,3854180⟩,
  ⟨3571868,3854140⟩,
  ⟨3571824,3854101⟩,
  ⟨3571780,3854061⟩,
  ⟨3571736,3854021⟩,
  ⟨3571692,3853981⟩,
  ⟨3571648,3853941⟩,
  ⟨3571604,3853901⟩,
  ⟨3571560,3853861⟩,
  ⟨3571516,3853822⟩,
  ⟨3571472,3853782⟩,
  ⟨3571427,3853742⟩,
  ⟨3571383,3853702⟩,
  ⟨3571339,3853662⟩,
  ⟨3571295,3853622⟩,
  ⟨3571251,3853582⟩,
  ⟨3571207,3853543⟩,
  ⟨3571163,3853503⟩
]

theorem screenA433200Block12256_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12256 screenA433200Boundary12288 screenA433200Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 12256 screenA433200Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11776_11840 : List CellEndpoint := screenA433200Rows11776_11808++screenA433200Rows11808_11840
theorem screenA433200Block11776_11840 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11776 screenA433200Boundary11840 screenA433200Rows11776_11840 :=
  screenA433200Block11776_11808.append screenA433200Block11808_11840

def screenA433200Rows11840_11904 : List CellEndpoint := screenA433200Rows11840_11872++screenA433200Rows11872_11904
theorem screenA433200Block11840_11904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11840 screenA433200Boundary11904 screenA433200Rows11840_11904 :=
  screenA433200Block11840_11872.append screenA433200Block11872_11904

def screenA433200Rows11776_11904 : List CellEndpoint := screenA433200Rows11776_11840++screenA433200Rows11840_11904
theorem screenA433200Block11776_11904 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11776 screenA433200Boundary11904 screenA433200Rows11776_11904 :=
  screenA433200Block11776_11840.append screenA433200Block11840_11904

def screenA433200Rows11904_11968 : List CellEndpoint := screenA433200Rows11904_11936++screenA433200Rows11936_11968
theorem screenA433200Block11904_11968 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11904 screenA433200Boundary11968 screenA433200Rows11904_11968 :=
  screenA433200Block11904_11936.append screenA433200Block11936_11968

def screenA433200Rows11968_12032 : List CellEndpoint := screenA433200Rows11968_12000++screenA433200Rows12000_12032
theorem screenA433200Block11968_12032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11968 screenA433200Boundary12032 screenA433200Rows11968_12032 :=
  screenA433200Block11968_12000.append screenA433200Block12000_12032

def screenA433200Rows11904_12032 : List CellEndpoint := screenA433200Rows11904_11968++screenA433200Rows11968_12032
theorem screenA433200Block11904_12032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11904 screenA433200Boundary12032 screenA433200Rows11904_12032 :=
  screenA433200Block11904_11968.append screenA433200Block11968_12032

def screenA433200Rows11776_12032 : List CellEndpoint := screenA433200Rows11776_11904++screenA433200Rows11904_12032
theorem screenA433200Block11776_12032 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11776 screenA433200Boundary12032 screenA433200Rows11776_12032 :=
  screenA433200Block11776_11904.append screenA433200Block11904_12032

def screenA433200Rows12032_12096 : List CellEndpoint := screenA433200Rows12032_12064++screenA433200Rows12064_12096
theorem screenA433200Block12032_12096 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12032 screenA433200Boundary12096 screenA433200Rows12032_12096 :=
  screenA433200Block12032_12064.append screenA433200Block12064_12096

def screenA433200Rows12096_12160 : List CellEndpoint := screenA433200Rows12096_12128++screenA433200Rows12128_12160
theorem screenA433200Block12096_12160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12096 screenA433200Boundary12160 screenA433200Rows12096_12160 :=
  screenA433200Block12096_12128.append screenA433200Block12128_12160

def screenA433200Rows12032_12160 : List CellEndpoint := screenA433200Rows12032_12096++screenA433200Rows12096_12160
theorem screenA433200Block12032_12160 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12032 screenA433200Boundary12160 screenA433200Rows12032_12160 :=
  screenA433200Block12032_12096.append screenA433200Block12096_12160

def screenA433200Rows12160_12224 : List CellEndpoint := screenA433200Rows12160_12192++screenA433200Rows12192_12224
theorem screenA433200Block12160_12224 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12160 screenA433200Boundary12224 screenA433200Rows12160_12224 :=
  screenA433200Block12160_12192.append screenA433200Block12192_12224

def screenA433200Rows12224_12288 : List CellEndpoint := screenA433200Rows12224_12256++screenA433200Rows12256_12288
theorem screenA433200Block12224_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12224 screenA433200Boundary12288 screenA433200Rows12224_12288 :=
  screenA433200Block12224_12256.append screenA433200Block12256_12288

def screenA433200Rows12160_12288 : List CellEndpoint := screenA433200Rows12160_12224++screenA433200Rows12224_12288
theorem screenA433200Block12160_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12160 screenA433200Boundary12288 screenA433200Rows12160_12288 :=
  screenA433200Block12160_12224.append screenA433200Block12224_12288

def screenA433200Rows12032_12288 : List CellEndpoint := screenA433200Rows12032_12160++screenA433200Rows12160_12288
theorem screenA433200Block12032_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary12032 screenA433200Boundary12288 screenA433200Rows12032_12288 :=
  screenA433200Block12032_12160.append screenA433200Block12160_12288

def screenA433200Rows11776_12288 : List CellEndpoint := screenA433200Rows11776_12032++screenA433200Rows12032_12288
theorem screenA433200Block11776_12288 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11776 screenA433200Boundary12288 screenA433200Rows11776_12288 :=
  screenA433200Block11776_12032.append screenA433200Block12032_12288

end V8.RealModel.ScreenGrid
