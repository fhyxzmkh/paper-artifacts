import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows11776_11808 : List CellEndpoint := [
  ⟨3484127,3770747⟩,
  ⟨3484081,3770705⟩,
  ⟨3484034,3770663⟩,
  ⟨3483988,3770620⟩,
  ⟨3483941,3770578⟩,
  ⟨3483894,3770535⟩,
  ⟨3483848,3770493⟩,
  ⟨3483801,3770451⟩,
  ⟨3483755,3770408⟩,
  ⟨3483708,3770366⟩,
  ⟨3483662,3770324⟩,
  ⟨3483615,3770281⟩,
  ⟨3483569,3770239⟩,
  ⟨3483522,3770197⟩,
  ⟨3483476,3770154⟩,
  ⟨3483429,3770112⟩,
  ⟨3483383,3770070⟩,
  ⟨3483336,3770027⟩,
  ⟨3483290,3769985⟩,
  ⟨3483243,3769943⟩,
  ⟨3483197,3769900⟩,
  ⟨3483150,3769858⟩,
  ⟨3483104,3769816⟩,
  ⟨3483058,3769773⟩,
  ⟨3483011,3769731⟩,
  ⟨3482965,3769689⟩,
  ⟨3482918,3769646⟩,
  ⟨3482872,3769604⟩,
  ⟨3482825,3769562⟩,
  ⟨3482779,3769520⟩,
  ⟨3482732,3769477⟩,
  ⟨3482686,3769435⟩
]

theorem screenA294200Block11776_11808 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11776 screenA294200Boundary11808 screenA294200Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11776 screenA294200Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11808_11840 : List CellEndpoint := [
  ⟨3482639,3769393⟩,
  ⟨3482593,3769350⟩,
  ⟨3482547,3769308⟩,
  ⟨3482500,3769266⟩,
  ⟨3482454,3769224⟩,
  ⟨3482407,3769181⟩,
  ⟨3482361,3769139⟩,
  ⟨3482314,3769097⟩,
  ⟨3482268,3769055⟩,
  ⟨3482222,3769012⟩,
  ⟨3482175,3768970⟩,
  ⟨3482129,3768928⟩,
  ⟨3482082,3768886⟩,
  ⟨3482036,3768843⟩,
  ⟨3481990,3768801⟩,
  ⟨3481943,3768759⟩,
  ⟨3481897,3768717⟩,
  ⟨3481850,3768674⟩,
  ⟨3481804,3768632⟩,
  ⟨3481758,3768590⟩,
  ⟨3481711,3768548⟩,
  ⟨3481665,3768506⟩,
  ⟨3481618,3768463⟩,
  ⟨3481572,3768421⟩,
  ⟨3481526,3768379⟩,
  ⟨3481479,3768337⟩,
  ⟨3481433,3768295⟩,
  ⟨3481387,3768252⟩,
  ⟨3481340,3768210⟩,
  ⟨3481294,3768168⟩,
  ⟨3481247,3768126⟩,
  ⟨3481201,3768084⟩
]

theorem screenA294200Block11808_11840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11808 screenA294200Boundary11840 screenA294200Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11808 screenA294200Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11840_11872 : List CellEndpoint := [
  ⟨3481155,3768041⟩,
  ⟨3481108,3767999⟩,
  ⟨3481062,3767957⟩,
  ⟨3481016,3767915⟩,
  ⟨3480969,3767873⟩,
  ⟨3480923,3767831⟩,
  ⟨3480877,3767788⟩,
  ⟨3480830,3767746⟩,
  ⟨3480784,3767704⟩,
  ⟨3480738,3767662⟩,
  ⟨3480691,3767620⟩,
  ⟨3480645,3767578⟩,
  ⟨3480599,3767536⟩,
  ⟨3480552,3767493⟩,
  ⟨3480506,3767451⟩,
  ⟨3480460,3767409⟩,
  ⟨3480414,3767367⟩,
  ⟨3480367,3767325⟩,
  ⟨3480321,3767283⟩,
  ⟨3480275,3767241⟩,
  ⟨3480228,3767199⟩,
  ⟨3480182,3767156⟩,
  ⟨3480136,3767114⟩,
  ⟨3480090,3767072⟩,
  ⟨3480043,3767030⟩,
  ⟨3479997,3766988⟩,
  ⟨3479951,3766946⟩,
  ⟨3479904,3766904⟩,
  ⟨3479858,3766862⟩,
  ⟨3479812,3766820⟩,
  ⟨3479766,3766778⟩,
  ⟨3479719,3766735⟩
]

theorem screenA294200Block11840_11872 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11840 screenA294200Boundary11872 screenA294200Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11840 screenA294200Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11872_11904 : List CellEndpoint := [
  ⟨3479673,3766693⟩,
  ⟨3479627,3766651⟩,
  ⟨3479581,3766609⟩,
  ⟨3479534,3766567⟩,
  ⟨3479488,3766525⟩,
  ⟨3479442,3766483⟩,
  ⟨3479396,3766441⟩,
  ⟨3479350,3766399⟩,
  ⟨3479303,3766357⟩,
  ⟨3479257,3766315⟩,
  ⟨3479211,3766273⟩,
  ⟨3479165,3766231⟩,
  ⟨3479118,3766189⟩,
  ⟨3479072,3766147⟩,
  ⟨3479026,3766105⟩,
  ⟨3478980,3766063⟩,
  ⟨3478934,3766021⟩,
  ⟨3478887,3765979⟩,
  ⟨3478841,3765937⟩,
  ⟨3478795,3765895⟩,
  ⟨3478749,3765852⟩,
  ⟨3478703,3765810⟩,
  ⟨3478657,3765768⟩,
  ⟨3478610,3765726⟩,
  ⟨3478564,3765684⟩,
  ⟨3478518,3765642⟩,
  ⟨3478472,3765600⟩,
  ⟨3478426,3765558⟩,
  ⟨3478379,3765516⟩,
  ⟨3478333,3765474⟩,
  ⟨3478287,3765432⟩,
  ⟨3478241,3765391⟩
]

theorem screenA294200Block11872_11904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11872 screenA294200Boundary11904 screenA294200Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11872 screenA294200Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11904_11936 : List CellEndpoint := [
  ⟨3478195,3765349⟩,
  ⟨3478149,3765307⟩,
  ⟨3478103,3765265⟩,
  ⟨3478056,3765223⟩,
  ⟨3478010,3765181⟩,
  ⟨3477964,3765139⟩,
  ⟨3477918,3765097⟩,
  ⟨3477872,3765055⟩,
  ⟨3477826,3765013⟩,
  ⟨3477780,3764971⟩,
  ⟨3477734,3764929⟩,
  ⟨3477687,3764887⟩,
  ⟨3477641,3764845⟩,
  ⟨3477595,3764803⟩,
  ⟨3477549,3764761⟩,
  ⟨3477503,3764719⟩,
  ⟨3477457,3764677⟩,
  ⟨3477411,3764635⟩,
  ⟨3477365,3764593⟩,
  ⟨3477319,3764552⟩,
  ⟨3477273,3764510⟩,
  ⟨3477226,3764468⟩,
  ⟨3477180,3764426⟩,
  ⟨3477134,3764384⟩,
  ⟨3477088,3764342⟩,
  ⟨3477042,3764300⟩,
  ⟨3476996,3764258⟩,
  ⟨3476950,3764216⟩,
  ⟨3476904,3764174⟩,
  ⟨3476858,3764133⟩,
  ⟨3476812,3764091⟩,
  ⟨3476766,3764049⟩
]

theorem screenA294200Block11904_11936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11904 screenA294200Boundary11936 screenA294200Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11904 screenA294200Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11936_11968 : List CellEndpoint := [
  ⟨3476720,3764007⟩,
  ⟨3476674,3763965⟩,
  ⟨3476628,3763923⟩,
  ⟨3476582,3763881⟩,
  ⟨3476536,3763839⟩,
  ⟨3476489,3763798⟩,
  ⟨3476443,3763756⟩,
  ⟨3476397,3763714⟩,
  ⟨3476351,3763672⟩,
  ⟨3476305,3763630⟩,
  ⟨3476259,3763588⟩,
  ⟨3476213,3763546⟩,
  ⟨3476167,3763505⟩,
  ⟨3476121,3763463⟩,
  ⟨3476075,3763421⟩,
  ⟨3476029,3763379⟩,
  ⟨3475983,3763337⟩,
  ⟨3475937,3763295⟩,
  ⟨3475891,3763254⟩,
  ⟨3475845,3763212⟩,
  ⟨3475799,3763170⟩,
  ⟨3475753,3763128⟩,
  ⟨3475707,3763086⟩,
  ⟨3475661,3763044⟩,
  ⟨3475615,3763003⟩,
  ⟨3475569,3762961⟩,
  ⟨3475523,3762919⟩,
  ⟨3475477,3762877⟩,
  ⟨3475431,3762835⟩,
  ⟨3475385,3762794⟩,
  ⟨3475339,3762752⟩,
  ⟨3475294,3762710⟩
]

theorem screenA294200Block11936_11968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11936 screenA294200Boundary11968 screenA294200Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11936 screenA294200Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11968_12000 : List CellEndpoint := [
  ⟨3475248,3762668⟩,
  ⟨3475202,3762627⟩,
  ⟨3475156,3762585⟩,
  ⟨3475110,3762543⟩,
  ⟨3475064,3762501⟩,
  ⟨3475018,3762459⟩,
  ⟨3474972,3762418⟩,
  ⟨3474926,3762376⟩,
  ⟨3474880,3762334⟩,
  ⟨3474834,3762292⟩,
  ⟨3474788,3762251⟩,
  ⟨3474742,3762209⟩,
  ⟨3474696,3762167⟩,
  ⟨3474650,3762125⟩,
  ⟨3474604,3762084⟩,
  ⟨3474558,3762042⟩,
  ⟨3474513,3762000⟩,
  ⟨3474467,3761959⟩,
  ⟨3474421,3761917⟩,
  ⟨3474375,3761875⟩,
  ⟨3474329,3761833⟩,
  ⟨3474283,3761792⟩,
  ⟨3474237,3761750⟩,
  ⟨3474191,3761708⟩,
  ⟨3474145,3761667⟩,
  ⟨3474099,3761625⟩,
  ⟨3474054,3761583⟩,
  ⟨3474008,3761541⟩,
  ⟨3473962,3761500⟩,
  ⟨3473916,3761458⟩,
  ⟨3473870,3761416⟩,
  ⟨3473824,3761375⟩
]

theorem screenA294200Block11968_12000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11968 screenA294200Boundary12000 screenA294200Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11968 screenA294200Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12000_12032 : List CellEndpoint := [
  ⟨3473778,3761333⟩,
  ⟨3473733,3761291⟩,
  ⟨3473687,3761250⟩,
  ⟨3473641,3761208⟩,
  ⟨3473595,3761166⟩,
  ⟨3473549,3761125⟩,
  ⟨3473503,3761083⟩,
  ⟨3473457,3761041⟩,
  ⟨3473412,3761000⟩,
  ⟨3473366,3760958⟩,
  ⟨3473320,3760916⟩,
  ⟨3473274,3760875⟩,
  ⟨3473228,3760833⟩,
  ⟨3473182,3760791⟩,
  ⟨3473137,3760750⟩,
  ⟨3473091,3760708⟩,
  ⟨3473045,3760666⟩,
  ⟨3472999,3760625⟩,
  ⟨3472953,3760583⟩,
  ⟨3472908,3760542⟩,
  ⟨3472862,3760500⟩,
  ⟨3472816,3760458⟩,
  ⟨3472770,3760417⟩,
  ⟨3472724,3760375⟩,
  ⟨3472679,3760334⟩,
  ⟨3472633,3760292⟩,
  ⟨3472587,3760250⟩,
  ⟨3472541,3760209⟩,
  ⟨3472496,3760167⟩,
  ⟨3472450,3760126⟩,
  ⟨3472404,3760084⟩,
  ⟨3472358,3760042⟩
]

theorem screenA294200Block12000_12032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12000 screenA294200Boundary12032 screenA294200Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12000 screenA294200Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12032_12064 : List CellEndpoint := [
  ⟨3472312,3760001⟩,
  ⟨3472267,3759959⟩,
  ⟨3472221,3759918⟩,
  ⟨3472175,3759876⟩,
  ⟨3472129,3759834⟩,
  ⟨3472084,3759793⟩,
  ⟨3472038,3759751⟩,
  ⟨3471992,3759710⟩,
  ⟨3471946,3759668⟩,
  ⟨3471901,3759627⟩,
  ⟨3471855,3759585⟩,
  ⟨3471809,3759544⟩,
  ⟨3471764,3759502⟩,
  ⟨3471718,3759460⟩,
  ⟨3471672,3759419⟩,
  ⟨3471626,3759377⟩,
  ⟨3471581,3759336⟩,
  ⟨3471535,3759294⟩,
  ⟨3471489,3759253⟩,
  ⟨3471444,3759211⟩,
  ⟨3471398,3759170⟩,
  ⟨3471352,3759128⟩,
  ⟨3471306,3759087⟩,
  ⟨3471261,3759045⟩,
  ⟨3471215,3759004⟩,
  ⟨3471169,3758962⟩,
  ⟨3471124,3758921⟩,
  ⟨3471078,3758879⟩,
  ⟨3471032,3758838⟩,
  ⟨3470987,3758796⟩,
  ⟨3470941,3758755⟩,
  ⟨3470895,3758713⟩
]

theorem screenA294200Block12032_12064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12032 screenA294200Boundary12064 screenA294200Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12032 screenA294200Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12064_12096 : List CellEndpoint := [
  ⟨3470850,3758672⟩,
  ⟨3470804,3758630⟩,
  ⟨3470758,3758589⟩,
  ⟨3470713,3758547⟩,
  ⟨3470667,3758506⟩,
  ⟨3470621,3758464⟩,
  ⟨3470576,3758423⟩,
  ⟨3470530,3758381⟩,
  ⟨3470484,3758340⟩,
  ⟨3470439,3758298⟩,
  ⟨3470393,3758257⟩,
  ⟨3470347,3758215⟩,
  ⟨3470302,3758174⟩,
  ⟨3470256,3758133⟩,
  ⟨3470210,3758091⟩,
  ⟨3470165,3758050⟩,
  ⟨3470119,3758008⟩,
  ⟨3470074,3757967⟩,
  ⟨3470028,3757925⟩,
  ⟨3469982,3757884⟩,
  ⟨3469937,3757843⟩,
  ⟨3469891,3757801⟩,
  ⟨3469845,3757760⟩,
  ⟨3469800,3757718⟩,
  ⟨3469754,3757677⟩,
  ⟨3469709,3757635⟩,
  ⟨3469663,3757594⟩,
  ⟨3469617,3757553⟩,
  ⟨3469572,3757511⟩,
  ⟨3469526,3757470⟩,
  ⟨3469481,3757428⟩,
  ⟨3469435,3757387⟩
]

theorem screenA294200Block12064_12096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12064 screenA294200Boundary12096 screenA294200Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12064 screenA294200Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12096_12128 : List CellEndpoint := [
  ⟨3469390,3757346⟩,
  ⟨3469344,3757304⟩,
  ⟨3469298,3757263⟩,
  ⟨3469253,3757221⟩,
  ⟨3469207,3757180⟩,
  ⟨3469162,3757139⟩,
  ⟨3469116,3757097⟩,
  ⟨3469071,3757056⟩,
  ⟨3469025,3757015⟩,
  ⟨3468979,3756973⟩,
  ⟨3468934,3756932⟩,
  ⟨3468888,3756891⟩,
  ⟨3468843,3756849⟩,
  ⟨3468797,3756808⟩,
  ⟨3468752,3756766⟩,
  ⟨3468706,3756725⟩,
  ⟨3468661,3756684⟩,
  ⟨3468615,3756642⟩,
  ⟨3468570,3756601⟩,
  ⟨3468524,3756560⟩,
  ⟨3468479,3756518⟩,
  ⟨3468433,3756477⟩,
  ⟨3468388,3756436⟩,
  ⟨3468342,3756394⟩,
  ⟨3468297,3756353⟩,
  ⟨3468251,3756312⟩,
  ⟨3468206,3756271⟩,
  ⟨3468160,3756229⟩,
  ⟨3468115,3756188⟩,
  ⟨3468069,3756147⟩,
  ⟨3468024,3756105⟩,
  ⟨3467978,3756064⟩
]

theorem screenA294200Block12096_12128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12096 screenA294200Boundary12128 screenA294200Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12096 screenA294200Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12128_12160 : List CellEndpoint := [
  ⟨3467933,3756023⟩,
  ⟨3467887,3755981⟩,
  ⟨3467842,3755940⟩,
  ⟨3467796,3755899⟩,
  ⟨3467751,3755858⟩,
  ⟨3467705,3755816⟩,
  ⟨3467660,3755775⟩,
  ⟨3467614,3755734⟩,
  ⟨3467569,3755692⟩,
  ⟨3467524,3755651⟩,
  ⟨3467478,3755610⟩,
  ⟨3467433,3755569⟩,
  ⟨3467387,3755527⟩,
  ⟨3467342,3755486⟩,
  ⟨3467296,3755445⟩,
  ⟨3467251,3755404⟩,
  ⟨3467205,3755362⟩,
  ⟨3467160,3755321⟩,
  ⟨3467115,3755280⟩,
  ⟨3467069,3755239⟩,
  ⟨3467024,3755197⟩,
  ⟨3466978,3755156⟩,
  ⟨3466933,3755115⟩,
  ⟨3466887,3755074⟩,
  ⟨3466842,3755033⟩,
  ⟨3466797,3754991⟩,
  ⟨3466751,3754950⟩,
  ⟨3466706,3754909⟩,
  ⟨3466660,3754868⟩,
  ⟨3466615,3754826⟩,
  ⟨3466570,3754785⟩,
  ⟨3466524,3754744⟩
]

theorem screenA294200Block12128_12160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12128 screenA294200Boundary12160 screenA294200Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12128 screenA294200Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12160_12192 : List CellEndpoint := [
  ⟨3466479,3754703⟩,
  ⟨3466434,3754662⟩,
  ⟨3466388,3754620⟩,
  ⟨3466343,3754579⟩,
  ⟨3466297,3754538⟩,
  ⟨3466252,3754497⟩,
  ⟨3466207,3754456⟩,
  ⟨3466161,3754415⟩,
  ⟨3466116,3754373⟩,
  ⟨3466071,3754332⟩,
  ⟨3466025,3754291⟩,
  ⟨3465980,3754250⟩,
  ⟨3465935,3754209⟩,
  ⟨3465889,3754168⟩,
  ⟨3465844,3754126⟩,
  ⟨3465798,3754085⟩,
  ⟨3465753,3754044⟩,
  ⟨3465708,3754003⟩,
  ⟨3465662,3753962⟩,
  ⟨3465617,3753921⟩,
  ⟨3465572,3753879⟩,
  ⟨3465526,3753838⟩,
  ⟨3465481,3753797⟩,
  ⟨3465436,3753756⟩,
  ⟨3465390,3753715⟩,
  ⟨3465345,3753674⟩,
  ⟨3465300,3753633⟩,
  ⟨3465255,3753592⟩,
  ⟨3465209,3753550⟩,
  ⟨3465164,3753509⟩,
  ⟨3465119,3753468⟩,
  ⟨3465073,3753427⟩
]

theorem screenA294200Block12160_12192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12160 screenA294200Boundary12192 screenA294200Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12160 screenA294200Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12192_12224 : List CellEndpoint := [
  ⟨3465028,3753386⟩,
  ⟨3464983,3753345⟩,
  ⟨3464937,3753304⟩,
  ⟨3464892,3753263⟩,
  ⟨3464847,3753222⟩,
  ⟨3464802,3753181⟩,
  ⟨3464756,3753139⟩,
  ⟨3464711,3753098⟩,
  ⟨3464666,3753057⟩,
  ⟨3464620,3753016⟩,
  ⟨3464575,3752975⟩,
  ⟨3464530,3752934⟩,
  ⟨3464485,3752893⟩,
  ⟨3464439,3752852⟩,
  ⟨3464394,3752811⟩,
  ⟨3464349,3752770⟩,
  ⟨3464304,3752729⟩,
  ⟨3464258,3752688⟩,
  ⟨3464213,3752647⟩,
  ⟨3464168,3752606⟩,
  ⟨3464123,3752565⟩,
  ⟨3464077,3752524⟩,
  ⟨3464032,3752483⟩,
  ⟨3463987,3752441⟩,
  ⟨3463942,3752400⟩,
  ⟨3463896,3752359⟩,
  ⟨3463851,3752318⟩,
  ⟨3463806,3752277⟩,
  ⟨3463761,3752236⟩,
  ⟨3463716,3752195⟩,
  ⟨3463670,3752154⟩,
  ⟨3463625,3752113⟩
]

theorem screenA294200Block12192_12224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12192 screenA294200Boundary12224 screenA294200Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12192 screenA294200Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12224_12256 : List CellEndpoint := [
  ⟨3463580,3752072⟩,
  ⟨3463535,3752031⟩,
  ⟨3463490,3751990⟩,
  ⟨3463444,3751949⟩,
  ⟨3463399,3751908⟩,
  ⟨3463354,3751867⟩,
  ⟨3463309,3751826⟩,
  ⟨3463264,3751785⟩,
  ⟨3463218,3751744⟩,
  ⟨3463173,3751703⟩,
  ⟨3463128,3751662⟩,
  ⟨3463083,3751621⟩,
  ⟨3463038,3751580⟩,
  ⟨3462993,3751539⟩,
  ⟨3462947,3751498⟩,
  ⟨3462902,3751458⟩,
  ⟨3462857,3751417⟩,
  ⟨3462812,3751376⟩,
  ⟨3462767,3751335⟩,
  ⟨3462722,3751294⟩,
  ⟨3462676,3751253⟩,
  ⟨3462631,3751212⟩,
  ⟨3462586,3751171⟩,
  ⟨3462541,3751130⟩,
  ⟨3462496,3751089⟩,
  ⟨3462451,3751048⟩,
  ⟨3462406,3751007⟩,
  ⟨3462361,3750966⟩,
  ⟨3462315,3750925⟩,
  ⟨3462270,3750884⟩,
  ⟨3462225,3750843⟩,
  ⟨3462180,3750802⟩
]

theorem screenA294200Block12224_12256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12224 screenA294200Boundary12256 screenA294200Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12224 screenA294200Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows12256_12288 : List CellEndpoint := [
  ⟨3462135,3750762⟩,
  ⟨3462090,3750721⟩,
  ⟨3462045,3750680⟩,
  ⟨3462000,3750639⟩,
  ⟨3461955,3750598⟩,
  ⟨3461910,3750557⟩,
  ⟨3461864,3750516⟩,
  ⟨3461819,3750475⟩,
  ⟨3461774,3750434⟩,
  ⟨3461729,3750393⟩,
  ⟨3461684,3750353⟩,
  ⟨3461639,3750312⟩,
  ⟨3461594,3750271⟩,
  ⟨3461549,3750230⟩,
  ⟨3461504,3750189⟩,
  ⟨3461459,3750148⟩,
  ⟨3461414,3750107⟩,
  ⟨3461369,3750066⟩,
  ⟨3461324,3750026⟩,
  ⟨3461279,3749985⟩,
  ⟨3461234,3749944⟩,
  ⟨3461188,3749903⟩,
  ⟨3461143,3749862⟩,
  ⟨3461098,3749821⟩,
  ⟨3461053,3749780⟩,
  ⟨3461008,3749740⟩,
  ⟨3460963,3749699⟩,
  ⟨3460918,3749658⟩,
  ⟨3460873,3749617⟩,
  ⟨3460828,3749576⟩,
  ⟨3460783,3749535⟩,
  ⟨3460738,3749495⟩
]

theorem screenA294200Block12256_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12256 screenA294200Boundary12288 screenA294200Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 12256 screenA294200Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11776_11840 : List CellEndpoint := screenA294200Rows11776_11808++screenA294200Rows11808_11840
theorem screenA294200Block11776_11840 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11776 screenA294200Boundary11840 screenA294200Rows11776_11840 :=
  screenA294200Block11776_11808.append screenA294200Block11808_11840

def screenA294200Rows11840_11904 : List CellEndpoint := screenA294200Rows11840_11872++screenA294200Rows11872_11904
theorem screenA294200Block11840_11904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11840 screenA294200Boundary11904 screenA294200Rows11840_11904 :=
  screenA294200Block11840_11872.append screenA294200Block11872_11904

def screenA294200Rows11776_11904 : List CellEndpoint := screenA294200Rows11776_11840++screenA294200Rows11840_11904
theorem screenA294200Block11776_11904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11776 screenA294200Boundary11904 screenA294200Rows11776_11904 :=
  screenA294200Block11776_11840.append screenA294200Block11840_11904

def screenA294200Rows11904_11968 : List CellEndpoint := screenA294200Rows11904_11936++screenA294200Rows11936_11968
theorem screenA294200Block11904_11968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11904 screenA294200Boundary11968 screenA294200Rows11904_11968 :=
  screenA294200Block11904_11936.append screenA294200Block11936_11968

def screenA294200Rows11968_12032 : List CellEndpoint := screenA294200Rows11968_12000++screenA294200Rows12000_12032
theorem screenA294200Block11968_12032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11968 screenA294200Boundary12032 screenA294200Rows11968_12032 :=
  screenA294200Block11968_12000.append screenA294200Block12000_12032

def screenA294200Rows11904_12032 : List CellEndpoint := screenA294200Rows11904_11968++screenA294200Rows11968_12032
theorem screenA294200Block11904_12032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11904 screenA294200Boundary12032 screenA294200Rows11904_12032 :=
  screenA294200Block11904_11968.append screenA294200Block11968_12032

def screenA294200Rows11776_12032 : List CellEndpoint := screenA294200Rows11776_11904++screenA294200Rows11904_12032
theorem screenA294200Block11776_12032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11776 screenA294200Boundary12032 screenA294200Rows11776_12032 :=
  screenA294200Block11776_11904.append screenA294200Block11904_12032

def screenA294200Rows12032_12096 : List CellEndpoint := screenA294200Rows12032_12064++screenA294200Rows12064_12096
theorem screenA294200Block12032_12096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12032 screenA294200Boundary12096 screenA294200Rows12032_12096 :=
  screenA294200Block12032_12064.append screenA294200Block12064_12096

def screenA294200Rows12096_12160 : List CellEndpoint := screenA294200Rows12096_12128++screenA294200Rows12128_12160
theorem screenA294200Block12096_12160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12096 screenA294200Boundary12160 screenA294200Rows12096_12160 :=
  screenA294200Block12096_12128.append screenA294200Block12128_12160

def screenA294200Rows12032_12160 : List CellEndpoint := screenA294200Rows12032_12096++screenA294200Rows12096_12160
theorem screenA294200Block12032_12160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12032 screenA294200Boundary12160 screenA294200Rows12032_12160 :=
  screenA294200Block12032_12096.append screenA294200Block12096_12160

def screenA294200Rows12160_12224 : List CellEndpoint := screenA294200Rows12160_12192++screenA294200Rows12192_12224
theorem screenA294200Block12160_12224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12160 screenA294200Boundary12224 screenA294200Rows12160_12224 :=
  screenA294200Block12160_12192.append screenA294200Block12192_12224

def screenA294200Rows12224_12288 : List CellEndpoint := screenA294200Rows12224_12256++screenA294200Rows12256_12288
theorem screenA294200Block12224_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12224 screenA294200Boundary12288 screenA294200Rows12224_12288 :=
  screenA294200Block12224_12256.append screenA294200Block12256_12288

def screenA294200Rows12160_12288 : List CellEndpoint := screenA294200Rows12160_12224++screenA294200Rows12224_12288
theorem screenA294200Block12160_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12160 screenA294200Boundary12288 screenA294200Rows12160_12288 :=
  screenA294200Block12160_12224.append screenA294200Block12224_12288

def screenA294200Rows12032_12288 : List CellEndpoint := screenA294200Rows12032_12160++screenA294200Rows12160_12288
theorem screenA294200Block12032_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary12032 screenA294200Boundary12288 screenA294200Rows12032_12288 :=
  screenA294200Block12032_12160.append screenA294200Block12160_12288

def screenA294200Rows11776_12288 : List CellEndpoint := screenA294200Rows11776_12032++screenA294200Rows12032_12288
theorem screenA294200Block11776_12288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11776 screenA294200Boundary12288 screenA294200Rows11776_12288 :=
  screenA294200Block11776_12032.append screenA294200Block12032_12288

end V8.RealModel.ScreenGrid
