import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows11776_11808 : List CellEndpoint := [
  ⟨3191057,3501783⟩,
  ⟨3191006,3501737⟩,
  ⟨3190955,3501692⟩,
  ⟨3190905,3501647⟩,
  ⟨3190854,3501602⟩,
  ⟨3190803,3501556⟩,
  ⟨3190752,3501511⟩,
  ⟨3190701,3501466⟩,
  ⟨3190650,3501421⟩,
  ⟨3190599,3501375⟩,
  ⟨3190548,3501330⟩,
  ⟨3190497,3501285⟩,
  ⟨3190446,3501240⟩,
  ⟨3190395,3501195⟩,
  ⟨3190344,3501149⟩,
  ⟨3190293,3501104⟩,
  ⟨3190242,3501059⟩,
  ⟨3190192,3501014⟩,
  ⟨3190141,3500969⟩,
  ⟨3190090,3500923⟩,
  ⟨3190039,3500878⟩,
  ⟨3189988,3500833⟩,
  ⟨3189937,3500788⟩,
  ⟨3189886,3500743⟩,
  ⟨3189835,3500697⟩,
  ⟨3189784,3500652⟩,
  ⟨3189734,3500607⟩,
  ⟨3189683,3500562⟩,
  ⟨3189632,3500517⟩,
  ⟨3189581,3500472⟩,
  ⟨3189530,3500426⟩,
  ⟨3189479,3500381⟩
]

theorem screenA109300Block11776_11808 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11776 screenA109300Boundary11808 screenA109300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11776 screenA109300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11808_11840 : List CellEndpoint := [
  ⟨3189428,3500336⟩,
  ⟨3189378,3500291⟩,
  ⟨3189327,3500246⟩,
  ⟨3189276,3500201⟩,
  ⟨3189225,3500156⟩,
  ⟨3189174,3500110⟩,
  ⟨3189123,3500065⟩,
  ⟨3189073,3500020⟩,
  ⟨3189022,3499975⟩,
  ⟨3188971,3499930⟩,
  ⟨3188920,3499885⟩,
  ⟨3188869,3499840⟩,
  ⟨3188818,3499795⟩,
  ⟨3188768,3499750⟩,
  ⟨3188717,3499704⟩,
  ⟨3188666,3499659⟩,
  ⟨3188615,3499614⟩,
  ⟨3188564,3499569⟩,
  ⟨3188514,3499524⟩,
  ⟨3188463,3499479⟩,
  ⟨3188412,3499434⟩,
  ⟨3188361,3499389⟩,
  ⟨3188310,3499344⟩,
  ⟨3188260,3499299⟩,
  ⟨3188209,3499254⟩,
  ⟨3188158,3499209⟩,
  ⟨3188107,3499163⟩,
  ⟨3188057,3499118⟩,
  ⟨3188006,3499073⟩,
  ⟨3187955,3499028⟩,
  ⟨3187904,3498983⟩,
  ⟨3187854,3498938⟩
]

theorem screenA109300Block11808_11840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11808 screenA109300Boundary11840 screenA109300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11808 screenA109300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11840_11872 : List CellEndpoint := [
  ⟨3187803,3498893⟩,
  ⟨3187752,3498848⟩,
  ⟨3187701,3498803⟩,
  ⟨3187651,3498758⟩,
  ⟨3187600,3498713⟩,
  ⟨3187549,3498668⟩,
  ⟨3187498,3498623⟩,
  ⟨3187448,3498578⟩,
  ⟨3187397,3498533⟩,
  ⟨3187346,3498488⟩,
  ⟨3187296,3498443⟩,
  ⟨3187245,3498398⟩,
  ⟨3187194,3498353⟩,
  ⟨3187143,3498308⟩,
  ⟨3187093,3498263⟩,
  ⟨3187042,3498218⟩,
  ⟨3186991,3498173⟩,
  ⟨3186941,3498128⟩,
  ⟨3186890,3498083⟩,
  ⟨3186839,3498038⟩,
  ⟨3186789,3497993⟩,
  ⟨3186738,3497948⟩,
  ⟨3186687,3497903⟩,
  ⟨3186637,3497858⟩,
  ⟨3186586,3497813⟩,
  ⟨3186535,3497768⟩,
  ⟨3186485,3497723⟩,
  ⟨3186434,3497678⟩,
  ⟨3186383,3497633⟩,
  ⟨3186333,3497588⟩,
  ⟨3186282,3497543⟩,
  ⟨3186231,3497498⟩
]

theorem screenA109300Block11840_11872 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11840 screenA109300Boundary11872 screenA109300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11840 screenA109300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11872_11904 : List CellEndpoint := [
  ⟨3186181,3497454⟩,
  ⟨3186130,3497409⟩,
  ⟨3186079,3497364⟩,
  ⟨3186029,3497319⟩,
  ⟨3185978,3497274⟩,
  ⟨3185927,3497229⟩,
  ⟨3185877,3497184⟩,
  ⟨3185826,3497139⟩,
  ⟨3185776,3497094⟩,
  ⟨3185725,3497049⟩,
  ⟨3185674,3497004⟩,
  ⟨3185624,3496959⟩,
  ⟨3185573,3496915⟩,
  ⟨3185523,3496870⟩,
  ⟨3185472,3496825⟩,
  ⟨3185421,3496780⟩,
  ⟨3185371,3496735⟩,
  ⟨3185320,3496690⟩,
  ⟨3185270,3496645⟩,
  ⟨3185219,3496600⟩,
  ⟨3185168,3496556⟩,
  ⟨3185118,3496511⟩,
  ⟨3185067,3496466⟩,
  ⟨3185017,3496421⟩,
  ⟨3184966,3496376⟩,
  ⟨3184916,3496331⟩,
  ⟨3184865,3496286⟩,
  ⟨3184814,3496241⟩,
  ⟨3184764,3496197⟩,
  ⟨3184713,3496152⟩,
  ⟨3184663,3496107⟩,
  ⟨3184612,3496062⟩
]

theorem screenA109300Block11872_11904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11872 screenA109300Boundary11904 screenA109300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11872 screenA109300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11904_11936 : List CellEndpoint := [
  ⟨3184562,3496017⟩,
  ⟨3184511,3495972⟩,
  ⟨3184461,3495928⟩,
  ⟨3184410,3495883⟩,
  ⟨3184359,3495838⟩,
  ⟨3184309,3495793⟩,
  ⟨3184258,3495748⟩,
  ⟨3184208,3495704⟩,
  ⟨3184157,3495659⟩,
  ⟨3184107,3495614⟩,
  ⟨3184056,3495569⟩,
  ⟨3184006,3495524⟩,
  ⟨3183955,3495480⟩,
  ⟨3183905,3495435⟩,
  ⟨3183854,3495390⟩,
  ⟨3183804,3495345⟩,
  ⟨3183753,3495300⟩,
  ⟨3183703,3495256⟩,
  ⟨3183652,3495211⟩,
  ⟨3183602,3495166⟩,
  ⟨3183551,3495121⟩,
  ⟨3183501,3495077⟩,
  ⟨3183450,3495032⟩,
  ⟨3183400,3494987⟩,
  ⟨3183349,3494942⟩,
  ⟨3183299,3494898⟩,
  ⟨3183248,3494853⟩,
  ⟨3183198,3494808⟩,
  ⟨3183148,3494763⟩,
  ⟨3183097,3494719⟩,
  ⟨3183047,3494674⟩,
  ⟨3182996,3494629⟩
]

theorem screenA109300Block11904_11936 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11904 screenA109300Boundary11936 screenA109300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11904 screenA109300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11936_11968 : List CellEndpoint := [
  ⟨3182946,3494584⟩,
  ⟨3182895,3494540⟩,
  ⟨3182845,3494495⟩,
  ⟨3182794,3494450⟩,
  ⟨3182744,3494405⟩,
  ⟨3182693,3494361⟩,
  ⟨3182643,3494316⟩,
  ⟨3182593,3494271⟩,
  ⟨3182542,3494227⟩,
  ⟨3182492,3494182⟩,
  ⟨3182441,3494137⟩,
  ⟨3182391,3494093⟩,
  ⟨3182341,3494048⟩,
  ⟨3182290,3494003⟩,
  ⟨3182240,3493958⟩,
  ⟨3182189,3493914⟩,
  ⟨3182139,3493869⟩,
  ⟨3182089,3493824⟩,
  ⟨3182038,3493780⟩,
  ⟨3181988,3493735⟩,
  ⟨3181937,3493690⟩,
  ⟨3181887,3493646⟩,
  ⟨3181837,3493601⟩,
  ⟨3181786,3493556⟩,
  ⟨3181736,3493512⟩,
  ⟨3181685,3493467⟩,
  ⟨3181635,3493423⟩,
  ⟨3181585,3493378⟩,
  ⟨3181534,3493333⟩,
  ⟨3181484,3493289⟩,
  ⟨3181434,3493244⟩,
  ⟨3181383,3493199⟩
]

theorem screenA109300Block11936_11968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11936 screenA109300Boundary11968 screenA109300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11936 screenA109300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11968_12000 : List CellEndpoint := [
  ⟨3181333,3493155⟩,
  ⟨3181283,3493110⟩,
  ⟨3181232,3493066⟩,
  ⟨3181182,3493021⟩,
  ⟨3181132,3492976⟩,
  ⟨3181081,3492932⟩,
  ⟨3181031,3492887⟩,
  ⟨3180981,3492842⟩,
  ⟨3180930,3492798⟩,
  ⟨3180880,3492753⟩,
  ⟨3180830,3492709⟩,
  ⟨3180779,3492664⟩,
  ⟨3180729,3492620⟩,
  ⟨3180679,3492575⟩,
  ⟨3180628,3492530⟩,
  ⟨3180578,3492486⟩,
  ⟨3180528,3492441⟩,
  ⟨3180478,3492397⟩,
  ⟨3180427,3492352⟩,
  ⟨3180377,3492307⟩,
  ⟨3180327,3492263⟩,
  ⟨3180276,3492218⟩,
  ⟨3180226,3492174⟩,
  ⟨3180176,3492129⟩,
  ⟨3180126,3492085⟩,
  ⟨3180075,3492040⟩,
  ⟨3180025,3491996⟩,
  ⟨3179975,3491951⟩,
  ⟨3179925,3491907⟩,
  ⟨3179874,3491862⟩,
  ⟨3179824,3491817⟩,
  ⟨3179774,3491773⟩
]

theorem screenA109300Block11968_12000 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11968 screenA109300Boundary12000 screenA109300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 11968 screenA109300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12000_12032 : List CellEndpoint := [
  ⟨3179724,3491728⟩,
  ⟨3179673,3491684⟩,
  ⟨3179623,3491639⟩,
  ⟨3179573,3491595⟩,
  ⟨3179523,3491550⟩,
  ⟨3179472,3491506⟩,
  ⟨3179422,3491461⟩,
  ⟨3179372,3491417⟩,
  ⟨3179322,3491372⟩,
  ⟨3179272,3491328⟩,
  ⟨3179221,3491283⟩,
  ⟨3179171,3491239⟩,
  ⟨3179121,3491194⟩,
  ⟨3179071,3491150⟩,
  ⟨3179021,3491105⟩,
  ⟨3178970,3491061⟩,
  ⟨3178920,3491017⟩,
  ⟨3178870,3490972⟩,
  ⟨3178820,3490928⟩,
  ⟨3178770,3490883⟩,
  ⟨3178719,3490839⟩,
  ⟨3178669,3490794⟩,
  ⟨3178619,3490750⟩,
  ⟨3178569,3490705⟩,
  ⟨3178519,3490661⟩,
  ⟨3178469,3490616⟩,
  ⟨3178418,3490572⟩,
  ⟨3178368,3490528⟩,
  ⟨3178318,3490483⟩,
  ⟨3178268,3490439⟩,
  ⟨3178218,3490394⟩,
  ⟨3178168,3490350⟩
]

theorem screenA109300Block12000_12032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12000 screenA109300Boundary12032 screenA109300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12000 screenA109300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12032_12064 : List CellEndpoint := [
  ⟨3178117,3490305⟩,
  ⟨3178067,3490261⟩,
  ⟨3178017,3490217⟩,
  ⟨3177967,3490172⟩,
  ⟨3177917,3490128⟩,
  ⟨3177867,3490083⟩,
  ⟨3177817,3490039⟩,
  ⟨3177767,3489995⟩,
  ⟨3177716,3489950⟩,
  ⟨3177666,3489906⟩,
  ⟨3177616,3489861⟩,
  ⟨3177566,3489817⟩,
  ⟨3177516,3489773⟩,
  ⟨3177466,3489728⟩,
  ⟨3177416,3489684⟩,
  ⟨3177366,3489640⟩,
  ⟨3177315,3489595⟩,
  ⟨3177265,3489551⟩,
  ⟨3177215,3489506⟩,
  ⟨3177165,3489462⟩,
  ⟨3177115,3489418⟩,
  ⟨3177065,3489373⟩,
  ⟨3177015,3489329⟩,
  ⟨3176965,3489285⟩,
  ⟨3176915,3489240⟩,
  ⟨3176865,3489196⟩,
  ⟨3176815,3489152⟩,
  ⟨3176765,3489107⟩,
  ⟨3176715,3489063⟩,
  ⟨3176664,3489019⟩,
  ⟨3176614,3488974⟩,
  ⟨3176564,3488930⟩
]

theorem screenA109300Block12032_12064 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12032 screenA109300Boundary12064 screenA109300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12032 screenA109300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12064_12096 : List CellEndpoint := [
  ⟨3176514,3488886⟩,
  ⟨3176464,3488841⟩,
  ⟨3176414,3488797⟩,
  ⟨3176364,3488753⟩,
  ⟨3176314,3488708⟩,
  ⟨3176264,3488664⟩,
  ⟨3176214,3488620⟩,
  ⟨3176164,3488576⟩,
  ⟨3176114,3488531⟩,
  ⟨3176064,3488487⟩,
  ⟨3176014,3488443⟩,
  ⟨3175964,3488398⟩,
  ⟨3175914,3488354⟩,
  ⟨3175864,3488310⟩,
  ⟨3175814,3488266⟩,
  ⟨3175764,3488221⟩,
  ⟨3175714,3488177⟩,
  ⟨3175664,3488133⟩,
  ⟨3175614,3488089⟩,
  ⟨3175564,3488044⟩,
  ⟨3175514,3488000⟩,
  ⟨3175464,3487956⟩,
  ⟨3175414,3487912⟩,
  ⟨3175364,3487867⟩,
  ⟨3175314,3487823⟩,
  ⟨3175264,3487779⟩,
  ⟨3175214,3487735⟩,
  ⟨3175164,3487690⟩,
  ⟨3175114,3487646⟩,
  ⟨3175064,3487602⟩,
  ⟨3175014,3487558⟩,
  ⟨3174964,3487513⟩
]

theorem screenA109300Block12064_12096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12064 screenA109300Boundary12096 screenA109300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12064 screenA109300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12096_12128 : List CellEndpoint := [
  ⟨3174914,3487469⟩,
  ⟨3174864,3487425⟩,
  ⟨3174814,3487381⟩,
  ⟨3174764,3487337⟩,
  ⟨3174715,3487292⟩,
  ⟨3174665,3487248⟩,
  ⟨3174615,3487204⟩,
  ⟨3174565,3487160⟩,
  ⟨3174515,3487116⟩,
  ⟨3174465,3487071⟩,
  ⟨3174415,3487027⟩,
  ⟨3174365,3486983⟩,
  ⟨3174315,3486939⟩,
  ⟨3174265,3486895⟩,
  ⟨3174215,3486851⟩,
  ⟨3174165,3486806⟩,
  ⟨3174116,3486762⟩,
  ⟨3174066,3486718⟩,
  ⟨3174016,3486674⟩,
  ⟨3173966,3486630⟩,
  ⟨3173916,3486586⟩,
  ⟨3173866,3486541⟩,
  ⟨3173816,3486497⟩,
  ⟨3173766,3486453⟩,
  ⟨3173716,3486409⟩,
  ⟨3173667,3486365⟩,
  ⟨3173617,3486321⟩,
  ⟨3173567,3486277⟩,
  ⟨3173517,3486232⟩,
  ⟨3173467,3486188⟩,
  ⟨3173417,3486144⟩,
  ⟨3173367,3486100⟩
]

theorem screenA109300Block12096_12128 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12096 screenA109300Boundary12128 screenA109300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12096 screenA109300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12128_12160 : List CellEndpoint := [
  ⟨3173318,3486056⟩,
  ⟨3173268,3486012⟩,
  ⟨3173218,3485968⟩,
  ⟨3173168,3485924⟩,
  ⟨3173118,3485880⟩,
  ⟨3173068,3485835⟩,
  ⟨3173018,3485791⟩,
  ⟨3172969,3485747⟩,
  ⟨3172919,3485703⟩,
  ⟨3172869,3485659⟩,
  ⟨3172819,3485615⟩,
  ⟨3172769,3485571⟩,
  ⟨3172720,3485527⟩,
  ⟨3172670,3485483⟩,
  ⟨3172620,3485439⟩,
  ⟨3172570,3485395⟩,
  ⟨3172520,3485351⟩,
  ⟨3172471,3485306⟩,
  ⟨3172421,3485262⟩,
  ⟨3172371,3485218⟩,
  ⟨3172321,3485174⟩,
  ⟨3172271,3485130⟩,
  ⟨3172222,3485086⟩,
  ⟨3172172,3485042⟩,
  ⟨3172122,3484998⟩,
  ⟨3172072,3484954⟩,
  ⟨3172022,3484910⟩,
  ⟨3171973,3484866⟩,
  ⟨3171923,3484822⟩,
  ⟨3171873,3484778⟩,
  ⟨3171823,3484734⟩,
  ⟨3171774,3484690⟩
]

theorem screenA109300Block12128_12160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12128 screenA109300Boundary12160 screenA109300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12128 screenA109300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12160_12192 : List CellEndpoint := [
  ⟨3171724,3484646⟩,
  ⟨3171674,3484602⟩,
  ⟨3171624,3484558⟩,
  ⟨3171575,3484514⟩,
  ⟨3171525,3484470⟩,
  ⟨3171475,3484426⟩,
  ⟨3171425,3484382⟩,
  ⟨3171376,3484338⟩,
  ⟨3171326,3484294⟩,
  ⟨3171276,3484250⟩,
  ⟨3171226,3484206⟩,
  ⟨3171177,3484162⟩,
  ⟨3171127,3484118⟩,
  ⟨3171077,3484074⟩,
  ⟨3171028,3484030⟩,
  ⟨3170978,3483986⟩,
  ⟨3170928,3483942⟩,
  ⟨3170878,3483898⟩,
  ⟨3170829,3483854⟩,
  ⟨3170779,3483810⟩,
  ⟨3170729,3483766⟩,
  ⟨3170680,3483722⟩,
  ⟨3170630,3483678⟩,
  ⟨3170580,3483634⟩,
  ⟨3170531,3483590⟩,
  ⟨3170481,3483547⟩,
  ⟨3170431,3483503⟩,
  ⟨3170381,3483459⟩,
  ⟨3170332,3483415⟩,
  ⟨3170282,3483371⟩,
  ⟨3170232,3483327⟩,
  ⟨3170183,3483283⟩
]

theorem screenA109300Block12160_12192 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12160 screenA109300Boundary12192 screenA109300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12160 screenA109300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12192_12224 : List CellEndpoint := [
  ⟨3170133,3483239⟩,
  ⟨3170083,3483195⟩,
  ⟨3170034,3483151⟩,
  ⟨3169984,3483107⟩,
  ⟨3169935,3483063⟩,
  ⟨3169885,3483020⟩,
  ⟨3169835,3482976⟩,
  ⟨3169786,3482932⟩,
  ⟨3169736,3482888⟩,
  ⟨3169686,3482844⟩,
  ⟨3169637,3482800⟩,
  ⟨3169587,3482756⟩,
  ⟨3169537,3482712⟩,
  ⟨3169488,3482668⟩,
  ⟨3169438,3482625⟩,
  ⟨3169389,3482581⟩,
  ⟨3169339,3482537⟩,
  ⟨3169289,3482493⟩,
  ⟨3169240,3482449⟩,
  ⟨3169190,3482405⟩,
  ⟨3169141,3482361⟩,
  ⟨3169091,3482318⟩,
  ⟨3169041,3482274⟩,
  ⟨3168992,3482230⟩,
  ⟨3168942,3482186⟩,
  ⟨3168893,3482142⟩,
  ⟨3168843,3482098⟩,
  ⟨3168793,3482055⟩,
  ⟨3168744,3482011⟩,
  ⟨3168694,3481967⟩,
  ⟨3168645,3481923⟩,
  ⟨3168595,3481879⟩
]

theorem screenA109300Block12192_12224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12192 screenA109300Boundary12224 screenA109300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12192 screenA109300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12224_12256 : List CellEndpoint := [
  ⟨3168546,3481835⟩,
  ⟨3168496,3481792⟩,
  ⟨3168446,3481748⟩,
  ⟨3168397,3481704⟩,
  ⟨3168347,3481660⟩,
  ⟨3168298,3481616⟩,
  ⟨3168248,3481573⟩,
  ⟨3168199,3481529⟩,
  ⟨3168149,3481485⟩,
  ⟨3168100,3481441⟩,
  ⟨3168050,3481397⟩,
  ⟨3168001,3481354⟩,
  ⟨3167951,3481310⟩,
  ⟨3167902,3481266⟩,
  ⟨3167852,3481222⟩,
  ⟨3167803,3481179⟩,
  ⟨3167753,3481135⟩,
  ⟨3167704,3481091⟩,
  ⟨3167654,3481047⟩,
  ⟨3167605,3481004⟩,
  ⟨3167555,3480960⟩,
  ⟨3167506,3480916⟩,
  ⟨3167456,3480872⟩,
  ⟨3167407,3480829⟩,
  ⟨3167357,3480785⟩,
  ⟨3167308,3480741⟩,
  ⟨3167258,3480697⟩,
  ⟨3167209,3480654⟩,
  ⟨3167159,3480610⟩,
  ⟨3167110,3480566⟩,
  ⟨3167060,3480522⟩,
  ⟨3167011,3480479⟩
]

theorem screenA109300Block12224_12256 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12224 screenA109300Boundary12256 screenA109300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12224 screenA109300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12256_12288 : List CellEndpoint := [
  ⟨3166961,3480435⟩,
  ⟨3166912,3480391⟩,
  ⟨3166862,3480348⟩,
  ⟨3166813,3480304⟩,
  ⟨3166763,3480260⟩,
  ⟨3166714,3480216⟩,
  ⟨3166664,3480173⟩,
  ⟨3166615,3480129⟩,
  ⟨3166566,3480085⟩,
  ⟨3166516,3480042⟩,
  ⟨3166467,3479998⟩,
  ⟨3166417,3479954⟩,
  ⟨3166368,3479911⟩,
  ⟨3166318,3479867⟩,
  ⟨3166269,3479823⟩,
  ⟨3166220,3479780⟩,
  ⟨3166170,3479736⟩,
  ⟨3166121,3479692⟩,
  ⟨3166071,3479649⟩,
  ⟨3166022,3479605⟩,
  ⟨3165972,3479561⟩,
  ⟨3165923,3479518⟩,
  ⟨3165874,3479474⟩,
  ⟨3165824,3479430⟩,
  ⟨3165775,3479387⟩,
  ⟨3165725,3479343⟩,
  ⟨3165676,3479299⟩,
  ⟨3165627,3479256⟩,
  ⟨3165577,3479212⟩,
  ⟨3165528,3479169⟩,
  ⟨3165479,3479125⟩,
  ⟨3165429,3479081⟩
]

theorem screenA109300Block12256_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12256 screenA109300Boundary12288 screenA109300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12256 screenA109300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows11776_11840 : List CellEndpoint := screenA109300Rows11776_11808++screenA109300Rows11808_11840
theorem screenA109300Block11776_11840 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11776 screenA109300Boundary11840 screenA109300Rows11776_11840 :=
  screenA109300Block11776_11808.append screenA109300Block11808_11840

def screenA109300Rows11840_11904 : List CellEndpoint := screenA109300Rows11840_11872++screenA109300Rows11872_11904
theorem screenA109300Block11840_11904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11840 screenA109300Boundary11904 screenA109300Rows11840_11904 :=
  screenA109300Block11840_11872.append screenA109300Block11872_11904

def screenA109300Rows11776_11904 : List CellEndpoint := screenA109300Rows11776_11840++screenA109300Rows11840_11904
theorem screenA109300Block11776_11904 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11776 screenA109300Boundary11904 screenA109300Rows11776_11904 :=
  screenA109300Block11776_11840.append screenA109300Block11840_11904

def screenA109300Rows11904_11968 : List CellEndpoint := screenA109300Rows11904_11936++screenA109300Rows11936_11968
theorem screenA109300Block11904_11968 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11904 screenA109300Boundary11968 screenA109300Rows11904_11968 :=
  screenA109300Block11904_11936.append screenA109300Block11936_11968

def screenA109300Rows11968_12032 : List CellEndpoint := screenA109300Rows11968_12000++screenA109300Rows12000_12032
theorem screenA109300Block11968_12032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11968 screenA109300Boundary12032 screenA109300Rows11968_12032 :=
  screenA109300Block11968_12000.append screenA109300Block12000_12032

def screenA109300Rows11904_12032 : List CellEndpoint := screenA109300Rows11904_11968++screenA109300Rows11968_12032
theorem screenA109300Block11904_12032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11904 screenA109300Boundary12032 screenA109300Rows11904_12032 :=
  screenA109300Block11904_11968.append screenA109300Block11968_12032

def screenA109300Rows11776_12032 : List CellEndpoint := screenA109300Rows11776_11904++screenA109300Rows11904_12032
theorem screenA109300Block11776_12032 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11776 screenA109300Boundary12032 screenA109300Rows11776_12032 :=
  screenA109300Block11776_11904.append screenA109300Block11904_12032

def screenA109300Rows12032_12096 : List CellEndpoint := screenA109300Rows12032_12064++screenA109300Rows12064_12096
theorem screenA109300Block12032_12096 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12032 screenA109300Boundary12096 screenA109300Rows12032_12096 :=
  screenA109300Block12032_12064.append screenA109300Block12064_12096

def screenA109300Rows12096_12160 : List CellEndpoint := screenA109300Rows12096_12128++screenA109300Rows12128_12160
theorem screenA109300Block12096_12160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12096 screenA109300Boundary12160 screenA109300Rows12096_12160 :=
  screenA109300Block12096_12128.append screenA109300Block12128_12160

def screenA109300Rows12032_12160 : List CellEndpoint := screenA109300Rows12032_12096++screenA109300Rows12096_12160
theorem screenA109300Block12032_12160 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12032 screenA109300Boundary12160 screenA109300Rows12032_12160 :=
  screenA109300Block12032_12096.append screenA109300Block12096_12160

def screenA109300Rows12160_12224 : List CellEndpoint := screenA109300Rows12160_12192++screenA109300Rows12192_12224
theorem screenA109300Block12160_12224 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12160 screenA109300Boundary12224 screenA109300Rows12160_12224 :=
  screenA109300Block12160_12192.append screenA109300Block12192_12224

def screenA109300Rows12224_12288 : List CellEndpoint := screenA109300Rows12224_12256++screenA109300Rows12256_12288
theorem screenA109300Block12224_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12224 screenA109300Boundary12288 screenA109300Rows12224_12288 :=
  screenA109300Block12224_12256.append screenA109300Block12256_12288

def screenA109300Rows12160_12288 : List CellEndpoint := screenA109300Rows12160_12224++screenA109300Rows12224_12288
theorem screenA109300Block12160_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12160 screenA109300Boundary12288 screenA109300Rows12160_12288 :=
  screenA109300Block12160_12224.append screenA109300Block12224_12288

def screenA109300Rows12032_12288 : List CellEndpoint := screenA109300Rows12032_12160++screenA109300Rows12160_12288
theorem screenA109300Block12032_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12032 screenA109300Boundary12288 screenA109300Rows12032_12288 :=
  screenA109300Block12032_12160.append screenA109300Block12160_12288

def screenA109300Rows11776_12288 : List CellEndpoint := screenA109300Rows11776_12032++screenA109300Rows12032_12288
theorem screenA109300Block11776_12288 : GridCertificateBlock screenA109300Parameters screenA109300Boundary11776 screenA109300Boundary12288 screenA109300Rows11776_12288 :=
  screenA109300Block11776_12032.append screenA109300Block12032_12288

end V8.RealModel.ScreenGrid
