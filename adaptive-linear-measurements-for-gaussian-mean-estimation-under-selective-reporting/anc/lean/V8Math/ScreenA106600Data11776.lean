import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows11776_11808 : List CellEndpoint := [
  ⟨3183544,3495115⟩,
  ⟨3183493,3495070⟩,
  ⟨3183442,3495025⟩,
  ⟨3183391,3494979⟩,
  ⟨3183340,3494934⟩,
  ⟨3183288,3494889⟩,
  ⟨3183237,3494844⟩,
  ⟨3183186,3494798⟩,
  ⟨3183135,3494753⟩,
  ⟨3183084,3494708⟩,
  ⟨3183033,3494662⟩,
  ⟨3182982,3494617⟩,
  ⟨3182931,3494572⟩,
  ⟨3182880,3494526⟩,
  ⟨3182829,3494481⟩,
  ⟨3182778,3494436⟩,
  ⟨3182727,3494391⟩,
  ⟨3182675,3494345⟩,
  ⟨3182624,3494300⟩,
  ⟨3182573,3494255⟩,
  ⟨3182522,3494210⟩,
  ⟨3182471,3494164⟩,
  ⟨3182420,3494119⟩,
  ⟨3182369,3494074⟩,
  ⟨3182318,3494028⟩,
  ⟨3182267,3493983⟩,
  ⟨3182216,3493938⟩,
  ⟨3182165,3493893⟩,
  ⟨3182114,3493848⟩,
  ⟨3182063,3493802⟩,
  ⟨3182012,3493757⟩,
  ⟨3181961,3493712⟩
]

theorem screenA106600Block11776_11808 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11776 screenA106600Boundary11808 screenA106600Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11776 screenA106600Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11808_11840 : List CellEndpoint := [
  ⟨3181910,3493667⟩,
  ⟨3181859,3493621⟩,
  ⟨3181808,3493576⟩,
  ⟨3181757,3493531⟩,
  ⟨3181706,3493486⟩,
  ⟨3181655,3493441⟩,
  ⟨3181604,3493395⟩,
  ⟨3181553,3493350⟩,
  ⟨3181502,3493305⟩,
  ⟨3181451,3493260⟩,
  ⟨3181400,3493215⟩,
  ⟨3181349,3493169⟩,
  ⟨3181298,3493124⟩,
  ⟨3181247,3493079⟩,
  ⟨3181196,3493034⟩,
  ⟨3181145,3492989⟩,
  ⟨3181094,3492943⟩,
  ⟨3181043,3492898⟩,
  ⟨3180992,3492853⟩,
  ⟨3180941,3492808⟩,
  ⟨3180890,3492763⟩,
  ⟨3180839,3492718⟩,
  ⟨3180788,3492673⟩,
  ⟨3180737,3492627⟩,
  ⟨3180686,3492582⟩,
  ⟨3180635,3492537⟩,
  ⟨3180585,3492492⟩,
  ⟨3180534,3492447⟩,
  ⟨3180483,3492402⟩,
  ⟨3180432,3492357⟩,
  ⟨3180381,3492311⟩,
  ⟨3180330,3492266⟩
]

theorem screenA106600Block11808_11840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11808 screenA106600Boundary11840 screenA106600Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11808 screenA106600Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11840_11872 : List CellEndpoint := [
  ⟨3180279,3492221⟩,
  ⟨3180228,3492176⟩,
  ⟨3180177,3492131⟩,
  ⟨3180126,3492086⟩,
  ⟨3180075,3492041⟩,
  ⟨3180025,3491996⟩,
  ⟨3179974,3491951⟩,
  ⟨3179923,3491905⟩,
  ⟨3179872,3491860⟩,
  ⟨3179821,3491815⟩,
  ⟨3179770,3491770⟩,
  ⟨3179719,3491725⟩,
  ⟨3179668,3491680⟩,
  ⟨3179617,3491635⟩,
  ⟨3179567,3491590⟩,
  ⟨3179516,3491545⟩,
  ⟨3179465,3491500⟩,
  ⟨3179414,3491455⟩,
  ⟨3179363,3491410⟩,
  ⟨3179312,3491365⟩,
  ⟨3179261,3491320⟩,
  ⟨3179211,3491274⟩,
  ⟨3179160,3491229⟩,
  ⟨3179109,3491184⟩,
  ⟨3179058,3491139⟩,
  ⟨3179007,3491094⟩,
  ⟨3178956,3491049⟩,
  ⟨3178906,3491004⟩,
  ⟨3178855,3490959⟩,
  ⟨3178804,3490914⟩,
  ⟨3178753,3490869⟩,
  ⟨3178702,3490824⟩
]

theorem screenA106600Block11840_11872 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11840 screenA106600Boundary11872 screenA106600Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11840 screenA106600Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11872_11904 : List CellEndpoint := [
  ⟨3178652,3490779⟩,
  ⟨3178601,3490734⟩,
  ⟨3178550,3490689⟩,
  ⟨3178499,3490644⟩,
  ⟨3178448,3490599⟩,
  ⟨3178398,3490554⟩,
  ⟨3178347,3490509⟩,
  ⟨3178296,3490464⟩,
  ⟨3178245,3490419⟩,
  ⟨3178194,3490374⟩,
  ⟨3178144,3490329⟩,
  ⟨3178093,3490284⟩,
  ⟨3178042,3490239⟩,
  ⟨3177991,3490194⟩,
  ⟨3177941,3490149⟩,
  ⟨3177890,3490104⟩,
  ⟨3177839,3490059⟩,
  ⟨3177788,3490014⟩,
  ⟨3177738,3489969⟩,
  ⟨3177687,3489925⟩,
  ⟨3177636,3489880⟩,
  ⟨3177585,3489835⟩,
  ⟨3177535,3489790⟩,
  ⟨3177484,3489745⟩,
  ⟨3177433,3489700⟩,
  ⟨3177382,3489655⟩,
  ⟨3177332,3489610⟩,
  ⟨3177281,3489565⟩,
  ⟨3177230,3489520⟩,
  ⟨3177179,3489475⟩,
  ⟨3177129,3489430⟩,
  ⟨3177078,3489385⟩
]

theorem screenA106600Block11872_11904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11872 screenA106600Boundary11904 screenA106600Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11872 screenA106600Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11904_11936 : List CellEndpoint := [
  ⟨3177027,3489340⟩,
  ⟨3176977,3489296⟩,
  ⟨3176926,3489251⟩,
  ⟨3176875,3489206⟩,
  ⟨3176824,3489161⟩,
  ⟨3176774,3489116⟩,
  ⟨3176723,3489071⟩,
  ⟨3176672,3489026⟩,
  ⟨3176622,3488981⟩,
  ⟨3176571,3488936⟩,
  ⟨3176520,3488892⟩,
  ⟨3176470,3488847⟩,
  ⟨3176419,3488802⟩,
  ⟨3176368,3488757⟩,
  ⟨3176318,3488712⟩,
  ⟨3176267,3488667⟩,
  ⟨3176216,3488622⟩,
  ⟨3176166,3488578⟩,
  ⟨3176115,3488533⟩,
  ⟨3176064,3488488⟩,
  ⟨3176014,3488443⟩,
  ⟨3175963,3488398⟩,
  ⟨3175912,3488353⟩,
  ⟨3175862,3488308⟩,
  ⟨3175811,3488264⟩,
  ⟨3175760,3488219⟩,
  ⟨3175710,3488174⟩,
  ⟨3175659,3488129⟩,
  ⟨3175609,3488084⟩,
  ⟨3175558,3488040⟩,
  ⟨3175507,3487995⟩,
  ⟨3175457,3487950⟩
]

theorem screenA106600Block11904_11936 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11904 screenA106600Boundary11936 screenA106600Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11904 screenA106600Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11936_11968 : List CellEndpoint := [
  ⟨3175406,3487905⟩,
  ⟨3175356,3487860⟩,
  ⟨3175305,3487816⟩,
  ⟨3175254,3487771⟩,
  ⟨3175204,3487726⟩,
  ⟨3175153,3487681⟩,
  ⟨3175103,3487636⟩,
  ⟨3175052,3487592⟩,
  ⟨3175001,3487547⟩,
  ⟨3174951,3487502⟩,
  ⟨3174900,3487457⟩,
  ⟨3174850,3487412⟩,
  ⟨3174799,3487368⟩,
  ⟨3174748,3487323⟩,
  ⟨3174698,3487278⟩,
  ⟨3174647,3487233⟩,
  ⟨3174597,3487189⟩,
  ⟨3174546,3487144⟩,
  ⟨3174496,3487099⟩,
  ⟨3174445,3487054⟩,
  ⟨3174395,3487010⟩,
  ⟨3174344,3486965⟩,
  ⟨3174293,3486920⟩,
  ⟨3174243,3486876⟩,
  ⟨3174192,3486831⟩,
  ⟨3174142,3486786⟩,
  ⟨3174091,3486741⟩,
  ⟨3174041,3486697⟩,
  ⟨3173990,3486652⟩,
  ⟨3173940,3486607⟩,
  ⟨3173889,3486563⟩,
  ⟨3173839,3486518⟩
]

theorem screenA106600Block11936_11968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11936 screenA106600Boundary11968 screenA106600Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11936 screenA106600Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11968_12000 : List CellEndpoint := [
  ⟨3173788,3486473⟩,
  ⟨3173738,3486428⟩,
  ⟨3173687,3486384⟩,
  ⟨3173637,3486339⟩,
  ⟨3173586,3486294⟩,
  ⟨3173536,3486250⟩,
  ⟨3173485,3486205⟩,
  ⟨3173435,3486160⟩,
  ⟨3173384,3486116⟩,
  ⟨3173334,3486071⟩,
  ⟨3173283,3486026⟩,
  ⟨3173233,3485982⟩,
  ⟨3173182,3485937⟩,
  ⟨3173132,3485892⟩,
  ⟨3173081,3485848⟩,
  ⟨3173031,3485803⟩,
  ⟨3172981,3485758⟩,
  ⟨3172930,3485714⟩,
  ⟨3172880,3485669⟩,
  ⟨3172829,3485624⟩,
  ⟨3172779,3485580⟩,
  ⟨3172728,3485535⟩,
  ⟨3172678,3485491⟩,
  ⟨3172627,3485446⟩,
  ⟨3172577,3485401⟩,
  ⟨3172527,3485357⟩,
  ⟨3172476,3485312⟩,
  ⟨3172426,3485267⟩,
  ⟨3172375,3485223⟩,
  ⟨3172325,3485178⟩,
  ⟨3172274,3485134⟩,
  ⟨3172224,3485089⟩
]

theorem screenA106600Block11968_12000 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11968 screenA106600Boundary12000 screenA106600Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 11968 screenA106600Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12000_12032 : List CellEndpoint := [
  ⟨3172174,3485044⟩,
  ⟨3172123,3485000⟩,
  ⟨3172073,3484955⟩,
  ⟨3172022,3484911⟩,
  ⟨3171972,3484866⟩,
  ⟨3171922,3484821⟩,
  ⟨3171871,3484777⟩,
  ⟨3171821,3484732⟩,
  ⟨3171770,3484688⟩,
  ⟨3171720,3484643⟩,
  ⟨3171670,3484599⟩,
  ⟨3171619,3484554⟩,
  ⟨3171569,3484509⟩,
  ⟨3171519,3484465⟩,
  ⟨3171468,3484420⟩,
  ⟨3171418,3484376⟩,
  ⟨3171367,3484331⟩,
  ⟨3171317,3484287⟩,
  ⟨3171267,3484242⟩,
  ⟨3171216,3484198⟩,
  ⟨3171166,3484153⟩,
  ⟨3171116,3484109⟩,
  ⟨3171065,3484064⟩,
  ⟨3171015,3484020⟩,
  ⟨3170965,3483975⟩,
  ⟨3170914,3483931⟩,
  ⟨3170864,3483886⟩,
  ⟨3170814,3483841⟩,
  ⟨3170763,3483797⟩,
  ⟨3170713,3483752⟩,
  ⟨3170663,3483708⟩,
  ⟨3170612,3483663⟩
]

theorem screenA106600Block12000_12032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12000 screenA106600Boundary12032 screenA106600Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12000 screenA106600Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12032_12064 : List CellEndpoint := [
  ⟨3170562,3483619⟩,
  ⟨3170512,3483574⟩,
  ⟨3170461,3483530⟩,
  ⟨3170411,3483486⟩,
  ⟨3170361,3483441⟩,
  ⟨3170311,3483397⟩,
  ⟨3170260,3483352⟩,
  ⟨3170210,3483308⟩,
  ⟨3170160,3483263⟩,
  ⟨3170109,3483219⟩,
  ⟨3170059,3483174⟩,
  ⟨3170009,3483130⟩,
  ⟨3169959,3483085⟩,
  ⟨3169908,3483041⟩,
  ⟨3169858,3482996⟩,
  ⟨3169808,3482952⟩,
  ⟨3169758,3482907⟩,
  ⟨3169707,3482863⟩,
  ⟨3169657,3482819⟩,
  ⟨3169607,3482774⟩,
  ⟨3169556,3482730⟩,
  ⟨3169506,3482685⟩,
  ⟨3169456,3482641⟩,
  ⟨3169406,3482596⟩,
  ⟨3169356,3482552⟩,
  ⟨3169305,3482508⟩,
  ⟨3169255,3482463⟩,
  ⟨3169205,3482419⟩,
  ⟨3169155,3482374⟩,
  ⟨3169104,3482330⟩,
  ⟨3169054,3482286⟩,
  ⟨3169004,3482241⟩
]

theorem screenA106600Block12032_12064 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12032 screenA106600Boundary12064 screenA106600Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12032 screenA106600Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12064_12096 : List CellEndpoint := [
  ⟨3168954,3482197⟩,
  ⟨3168904,3482152⟩,
  ⟨3168853,3482108⟩,
  ⟨3168803,3482064⟩,
  ⟨3168753,3482019⟩,
  ⟨3168703,3481975⟩,
  ⟨3168653,3481931⟩,
  ⟨3168602,3481886⟩,
  ⟨3168552,3481842⟩,
  ⟨3168502,3481797⟩,
  ⟨3168452,3481753⟩,
  ⟨3168402,3481709⟩,
  ⟨3168351,3481664⟩,
  ⟨3168301,3481620⟩,
  ⟨3168251,3481576⟩,
  ⟨3168201,3481531⟩,
  ⟨3168151,3481487⟩,
  ⟨3168101,3481443⟩,
  ⟨3168050,3481398⟩,
  ⟨3168000,3481354⟩,
  ⟨3167950,3481310⟩,
  ⟨3167900,3481265⟩,
  ⟨3167850,3481221⟩,
  ⟨3167800,3481177⟩,
  ⟨3167750,3481132⟩,
  ⟨3167700,3481088⟩,
  ⟨3167649,3481044⟩,
  ⟨3167599,3480999⟩,
  ⟨3167549,3480955⟩,
  ⟨3167499,3480911⟩,
  ⟨3167449,3480867⟩,
  ⟨3167399,3480822⟩
]

theorem screenA106600Block12064_12096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12064 screenA106600Boundary12096 screenA106600Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12064 screenA106600Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12096_12128 : List CellEndpoint := [
  ⟨3167349,3480778⟩,
  ⟨3167299,3480734⟩,
  ⟨3167248,3480689⟩,
  ⟨3167198,3480645⟩,
  ⟨3167148,3480601⟩,
  ⟨3167098,3480557⟩,
  ⟨3167048,3480512⟩,
  ⟨3166998,3480468⟩,
  ⟨3166948,3480424⟩,
  ⟨3166898,3480379⟩,
  ⟨3166848,3480335⟩,
  ⟨3166798,3480291⟩,
  ⟨3166748,3480247⟩,
  ⟨3166697,3480202⟩,
  ⟨3166647,3480158⟩,
  ⟨3166597,3480114⟩,
  ⟨3166547,3480070⟩,
  ⟨3166497,3480025⟩,
  ⟨3166447,3479981⟩,
  ⟨3166397,3479937⟩,
  ⟨3166347,3479893⟩,
  ⟨3166297,3479849⟩,
  ⟨3166247,3479804⟩,
  ⟨3166197,3479760⟩,
  ⟨3166147,3479716⟩,
  ⟨3166097,3479672⟩,
  ⟨3166047,3479627⟩,
  ⟨3165997,3479583⟩,
  ⟨3165947,3479539⟩,
  ⟨3165897,3479495⟩,
  ⟨3165847,3479451⟩,
  ⟨3165797,3479407⟩
]

theorem screenA106600Block12096_12128 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12096 screenA106600Boundary12128 screenA106600Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12096 screenA106600Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12128_12160 : List CellEndpoint := [
  ⟨3165747,3479362⟩,
  ⟨3165697,3479318⟩,
  ⟨3165647,3479274⟩,
  ⟨3165597,3479230⟩,
  ⟨3165547,3479186⟩,
  ⟨3165497,3479141⟩,
  ⟨3165447,3479097⟩,
  ⟨3165397,3479053⟩,
  ⟨3165347,3479009⟩,
  ⟨3165297,3478965⟩,
  ⟨3165247,3478921⟩,
  ⟨3165197,3478876⟩,
  ⟨3165147,3478832⟩,
  ⟨3165097,3478788⟩,
  ⟨3165047,3478744⟩,
  ⟨3164997,3478700⟩,
  ⟨3164947,3478656⟩,
  ⟨3164897,3478612⟩,
  ⟨3164847,3478567⟩,
  ⟨3164797,3478523⟩,
  ⟨3164747,3478479⟩,
  ⟨3164697,3478435⟩,
  ⟨3164647,3478391⟩,
  ⟨3164597,3478347⟩,
  ⟨3164547,3478303⟩,
  ⟨3164497,3478259⟩,
  ⟨3164447,3478214⟩,
  ⟨3164397,3478170⟩,
  ⟨3164347,3478126⟩,
  ⟨3164297,3478082⟩,
  ⟨3164247,3478038⟩,
  ⟨3164197,3477994⟩
]

theorem screenA106600Block12128_12160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12128 screenA106600Boundary12160 screenA106600Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12128 screenA106600Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12160_12192 : List CellEndpoint := [
  ⟨3164148,3477950⟩,
  ⟨3164098,3477906⟩,
  ⟨3164048,3477862⟩,
  ⟨3163998,3477818⟩,
  ⟨3163948,3477774⟩,
  ⟨3163898,3477729⟩,
  ⟨3163848,3477685⟩,
  ⟨3163798,3477641⟩,
  ⟨3163748,3477597⟩,
  ⟨3163698,3477553⟩,
  ⟨3163648,3477509⟩,
  ⟨3163599,3477465⟩,
  ⟨3163549,3477421⟩,
  ⟨3163499,3477377⟩,
  ⟨3163449,3477333⟩,
  ⟨3163399,3477289⟩,
  ⟨3163349,3477245⟩,
  ⟨3163299,3477201⟩,
  ⟨3163249,3477157⟩,
  ⟨3163200,3477113⟩,
  ⟨3163150,3477069⟩,
  ⟨3163100,3477025⟩,
  ⟨3163050,3476981⟩,
  ⟨3163000,3476937⟩,
  ⟨3162950,3476893⟩,
  ⟨3162900,3476849⟩,
  ⟨3162851,3476805⟩,
  ⟨3162801,3476761⟩,
  ⟨3162751,3476717⟩,
  ⟨3162701,3476673⟩,
  ⟨3162651,3476629⟩,
  ⟨3162602,3476585⟩
]

theorem screenA106600Block12160_12192 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12160 screenA106600Boundary12192 screenA106600Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12160 screenA106600Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12192_12224 : List CellEndpoint := [
  ⟨3162552,3476541⟩,
  ⟨3162502,3476497⟩,
  ⟨3162452,3476453⟩,
  ⟨3162402,3476409⟩,
  ⟨3162352,3476365⟩,
  ⟨3162303,3476321⟩,
  ⟨3162253,3476277⟩,
  ⟨3162203,3476233⟩,
  ⟨3162153,3476189⟩,
  ⟨3162103,3476145⟩,
  ⟨3162054,3476101⟩,
  ⟨3162004,3476057⟩,
  ⟨3161954,3476013⟩,
  ⟨3161904,3475969⟩,
  ⟨3161855,3475925⟩,
  ⟨3161805,3475881⟩,
  ⟨3161755,3475837⟩,
  ⟨3161705,3475793⟩,
  ⟨3161655,3475749⟩,
  ⟨3161606,3475705⟩,
  ⟨3161556,3475662⟩,
  ⟨3161506,3475618⟩,
  ⟨3161456,3475574⟩,
  ⟨3161407,3475530⟩,
  ⟨3161357,3475486⟩,
  ⟨3161307,3475442⟩,
  ⟨3161257,3475398⟩,
  ⟨3161208,3475354⟩,
  ⟨3161158,3475310⟩,
  ⟨3161108,3475266⟩,
  ⟨3161058,3475222⟩,
  ⟨3161009,3475179⟩
]

theorem screenA106600Block12192_12224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12192 screenA106600Boundary12224 screenA106600Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12192 screenA106600Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12224_12256 : List CellEndpoint := [
  ⟨3160959,3475135⟩,
  ⟨3160909,3475091⟩,
  ⟨3160860,3475047⟩,
  ⟨3160810,3475003⟩,
  ⟨3160760,3474959⟩,
  ⟨3160710,3474915⟩,
  ⟨3160661,3474871⟩,
  ⟨3160611,3474828⟩,
  ⟨3160561,3474784⟩,
  ⟨3160512,3474740⟩,
  ⟨3160462,3474696⟩,
  ⟨3160412,3474652⟩,
  ⟨3160363,3474608⟩,
  ⟨3160313,3474564⟩,
  ⟨3160263,3474521⟩,
  ⟨3160213,3474477⟩,
  ⟨3160164,3474433⟩,
  ⟨3160114,3474389⟩,
  ⟨3160064,3474345⟩,
  ⟨3160015,3474301⟩,
  ⟨3159965,3474258⟩,
  ⟨3159915,3474214⟩,
  ⟨3159866,3474170⟩,
  ⟨3159816,3474126⟩,
  ⟨3159766,3474082⟩,
  ⟨3159717,3474038⟩,
  ⟨3159667,3473995⟩,
  ⟨3159618,3473951⟩,
  ⟨3159568,3473907⟩,
  ⟨3159518,3473863⟩,
  ⟨3159469,3473819⟩,
  ⟨3159419,3473776⟩
]

theorem screenA106600Block12224_12256 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12224 screenA106600Boundary12256 screenA106600Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12224 screenA106600Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12256_12288 : List CellEndpoint := [
  ⟨3159369,3473732⟩,
  ⟨3159320,3473688⟩,
  ⟨3159270,3473644⟩,
  ⟨3159220,3473600⟩,
  ⟨3159171,3473557⟩,
  ⟨3159121,3473513⟩,
  ⟨3159072,3473469⟩,
  ⟨3159022,3473425⟩,
  ⟨3158972,3473382⟩,
  ⟨3158923,3473338⟩,
  ⟨3158873,3473294⟩,
  ⟨3158824,3473250⟩,
  ⟨3158774,3473207⟩,
  ⟨3158724,3473163⟩,
  ⟨3158675,3473119⟩,
  ⟨3158625,3473075⟩,
  ⟨3158576,3473032⟩,
  ⟨3158526,3472988⟩,
  ⟨3158476,3472944⟩,
  ⟨3158427,3472900⟩,
  ⟨3158377,3472857⟩,
  ⟨3158328,3472813⟩,
  ⟨3158278,3472769⟩,
  ⟨3158229,3472726⟩,
  ⟨3158179,3472682⟩,
  ⟨3158129,3472638⟩,
  ⟨3158080,3472594⟩,
  ⟨3158030,3472551⟩,
  ⟨3157981,3472507⟩,
  ⟨3157931,3472463⟩,
  ⟨3157882,3472420⟩,
  ⟨3157832,3472376⟩
]

theorem screenA106600Block12256_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12256 screenA106600Boundary12288 screenA106600Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12256 screenA106600Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows11776_11840 : List CellEndpoint := screenA106600Rows11776_11808++screenA106600Rows11808_11840
theorem screenA106600Block11776_11840 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11776 screenA106600Boundary11840 screenA106600Rows11776_11840 :=
  screenA106600Block11776_11808.append screenA106600Block11808_11840

def screenA106600Rows11840_11904 : List CellEndpoint := screenA106600Rows11840_11872++screenA106600Rows11872_11904
theorem screenA106600Block11840_11904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11840 screenA106600Boundary11904 screenA106600Rows11840_11904 :=
  screenA106600Block11840_11872.append screenA106600Block11872_11904

def screenA106600Rows11776_11904 : List CellEndpoint := screenA106600Rows11776_11840++screenA106600Rows11840_11904
theorem screenA106600Block11776_11904 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11776 screenA106600Boundary11904 screenA106600Rows11776_11904 :=
  screenA106600Block11776_11840.append screenA106600Block11840_11904

def screenA106600Rows11904_11968 : List CellEndpoint := screenA106600Rows11904_11936++screenA106600Rows11936_11968
theorem screenA106600Block11904_11968 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11904 screenA106600Boundary11968 screenA106600Rows11904_11968 :=
  screenA106600Block11904_11936.append screenA106600Block11936_11968

def screenA106600Rows11968_12032 : List CellEndpoint := screenA106600Rows11968_12000++screenA106600Rows12000_12032
theorem screenA106600Block11968_12032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11968 screenA106600Boundary12032 screenA106600Rows11968_12032 :=
  screenA106600Block11968_12000.append screenA106600Block12000_12032

def screenA106600Rows11904_12032 : List CellEndpoint := screenA106600Rows11904_11968++screenA106600Rows11968_12032
theorem screenA106600Block11904_12032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11904 screenA106600Boundary12032 screenA106600Rows11904_12032 :=
  screenA106600Block11904_11968.append screenA106600Block11968_12032

def screenA106600Rows11776_12032 : List CellEndpoint := screenA106600Rows11776_11904++screenA106600Rows11904_12032
theorem screenA106600Block11776_12032 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11776 screenA106600Boundary12032 screenA106600Rows11776_12032 :=
  screenA106600Block11776_11904.append screenA106600Block11904_12032

def screenA106600Rows12032_12096 : List CellEndpoint := screenA106600Rows12032_12064++screenA106600Rows12064_12096
theorem screenA106600Block12032_12096 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12032 screenA106600Boundary12096 screenA106600Rows12032_12096 :=
  screenA106600Block12032_12064.append screenA106600Block12064_12096

def screenA106600Rows12096_12160 : List CellEndpoint := screenA106600Rows12096_12128++screenA106600Rows12128_12160
theorem screenA106600Block12096_12160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12096 screenA106600Boundary12160 screenA106600Rows12096_12160 :=
  screenA106600Block12096_12128.append screenA106600Block12128_12160

def screenA106600Rows12032_12160 : List CellEndpoint := screenA106600Rows12032_12096++screenA106600Rows12096_12160
theorem screenA106600Block12032_12160 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12032 screenA106600Boundary12160 screenA106600Rows12032_12160 :=
  screenA106600Block12032_12096.append screenA106600Block12096_12160

def screenA106600Rows12160_12224 : List CellEndpoint := screenA106600Rows12160_12192++screenA106600Rows12192_12224
theorem screenA106600Block12160_12224 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12160 screenA106600Boundary12224 screenA106600Rows12160_12224 :=
  screenA106600Block12160_12192.append screenA106600Block12192_12224

def screenA106600Rows12224_12288 : List CellEndpoint := screenA106600Rows12224_12256++screenA106600Rows12256_12288
theorem screenA106600Block12224_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12224 screenA106600Boundary12288 screenA106600Rows12224_12288 :=
  screenA106600Block12224_12256.append screenA106600Block12256_12288

def screenA106600Rows12160_12288 : List CellEndpoint := screenA106600Rows12160_12224++screenA106600Rows12224_12288
theorem screenA106600Block12160_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12160 screenA106600Boundary12288 screenA106600Rows12160_12288 :=
  screenA106600Block12160_12224.append screenA106600Block12224_12288

def screenA106600Rows12032_12288 : List CellEndpoint := screenA106600Rows12032_12160++screenA106600Rows12160_12288
theorem screenA106600Block12032_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12032 screenA106600Boundary12288 screenA106600Rows12032_12288 :=
  screenA106600Block12032_12160.append screenA106600Block12160_12288

def screenA106600Rows11776_12288 : List CellEndpoint := screenA106600Rows11776_12032++screenA106600Rows12032_12288
theorem screenA106600Block11776_12288 : GridCertificateBlock screenA106600Parameters screenA106600Boundary11776 screenA106600Boundary12288 screenA106600Rows11776_12288 :=
  screenA106600Block11776_12032.append screenA106600Block12032_12288

end V8.RealModel.ScreenGrid
