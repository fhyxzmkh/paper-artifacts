import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows15872_15904 : List CellEndpoint := [
  ⟨3157458,3476766⟩,
  ⟨3157419,3476732⟩,
  ⟨3157380,3476698⟩,
  ⟨3157341,3476664⟩,
  ⟨3157302,3476630⟩,
  ⟨3157263,3476597⟩,
  ⟨3157224,3476563⟩,
  ⟨3157185,3476529⟩,
  ⟨3157146,3476495⟩,
  ⟨3157107,3476462⟩,
  ⟨3157068,3476428⟩,
  ⟨3157029,3476394⟩,
  ⟨3156990,3476360⟩,
  ⟨3156951,3476327⟩,
  ⟨3156912,3476293⟩,
  ⟨3156873,3476259⟩,
  ⟨3156834,3476225⟩,
  ⟨3156795,3476192⟩,
  ⟨3156756,3476158⟩,
  ⟨3156717,3476124⟩,
  ⟨3156678,3476090⟩,
  ⟨3156639,3476056⟩,
  ⟨3156600,3476023⟩,
  ⟨3156561,3475989⟩,
  ⟨3156522,3475955⟩,
  ⟨3156483,3475922⟩,
  ⟨3156444,3475888⟩,
  ⟨3156406,3475854⟩,
  ⟨3156367,3475820⟩,
  ⟨3156328,3475787⟩,
  ⟨3156289,3475753⟩,
  ⟨3156250,3475719⟩
]

theorem screenA175400Block15872_15904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15872 screenA175400Boundary15904 screenA175400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15872 screenA175400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15904_15936 : List CellEndpoint := [
  ⟨3156211,3475685⟩,
  ⟨3156172,3475652⟩,
  ⟨3156133,3475618⟩,
  ⟨3156094,3475584⟩,
  ⟨3156055,3475550⟩,
  ⟨3156016,3475517⟩,
  ⟨3155977,3475483⟩,
  ⟨3155938,3475449⟩,
  ⟨3155899,3475416⟩,
  ⟨3155861,3475382⟩,
  ⟨3155822,3475348⟩,
  ⟨3155783,3475314⟩,
  ⟨3155744,3475281⟩,
  ⟨3155705,3475247⟩,
  ⟨3155666,3475213⟩,
  ⟨3155627,3475180⟩,
  ⟨3155588,3475146⟩,
  ⟨3155549,3475112⟩,
  ⟨3155510,3475079⟩,
  ⟨3155471,3475045⟩,
  ⟨3155433,3475011⟩,
  ⟨3155394,3474977⟩,
  ⟨3155355,3474944⟩,
  ⟨3155316,3474910⟩,
  ⟨3155277,3474876⟩,
  ⟨3155238,3474843⟩,
  ⟨3155199,3474809⟩,
  ⟨3155160,3474775⟩,
  ⟨3155121,3474742⟩,
  ⟨3155083,3474708⟩,
  ⟨3155044,3474674⟩,
  ⟨3155005,3474641⟩
]

theorem screenA175400Block15904_15936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15904 screenA175400Boundary15936 screenA175400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15904 screenA175400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15936_15968 : List CellEndpoint := [
  ⟨3154966,3474607⟩,
  ⟨3154927,3474573⟩,
  ⟨3154888,3474540⟩,
  ⟨3154849,3474506⟩,
  ⟨3154811,3474472⟩,
  ⟨3154772,3474439⟩,
  ⟨3154733,3474405⟩,
  ⟨3154694,3474371⟩,
  ⟨3154655,3474338⟩,
  ⟨3154616,3474304⟩,
  ⟨3154577,3474270⟩,
  ⟨3154538,3474237⟩,
  ⟨3154500,3474203⟩,
  ⟨3154461,3474169⟩,
  ⟨3154422,3474136⟩,
  ⟨3154383,3474102⟩,
  ⟨3154344,3474069⟩,
  ⟨3154305,3474035⟩,
  ⟨3154267,3474001⟩,
  ⟨3154228,3473968⟩,
  ⟨3154189,3473934⟩,
  ⟨3154150,3473900⟩,
  ⟨3154111,3473867⟩,
  ⟨3154072,3473833⟩,
  ⟨3154034,3473799⟩,
  ⟨3153995,3473766⟩,
  ⟨3153956,3473732⟩,
  ⟨3153917,3473699⟩,
  ⟨3153878,3473665⟩,
  ⟨3153839,3473631⟩,
  ⟨3153801,3473598⟩,
  ⟨3153762,3473564⟩
]

theorem screenA175400Block15936_15968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15936 screenA175400Boundary15968 screenA175400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15936 screenA175400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15968_16000 : List CellEndpoint := [
  ⟨3153723,3473531⟩,
  ⟨3153684,3473497⟩,
  ⟨3153645,3473463⟩,
  ⟨3153607,3473430⟩,
  ⟨3153568,3473396⟩,
  ⟨3153529,3473362⟩,
  ⟨3153490,3473329⟩,
  ⟨3153451,3473295⟩,
  ⟨3153412,3473262⟩,
  ⟨3153374,3473228⟩,
  ⟨3153335,3473194⟩,
  ⟨3153296,3473161⟩,
  ⟨3153257,3473127⟩,
  ⟨3153219,3473094⟩,
  ⟨3153180,3473060⟩,
  ⟨3153141,3473027⟩,
  ⟨3153102,3472993⟩,
  ⟨3153063,3472959⟩,
  ⟨3153025,3472926⟩,
  ⟨3152986,3472892⟩,
  ⟨3152947,3472859⟩,
  ⟨3152908,3472825⟩,
  ⟨3152869,3472792⟩,
  ⟨3152831,3472758⟩,
  ⟨3152792,3472724⟩,
  ⟨3152753,3472691⟩,
  ⟨3152714,3472657⟩,
  ⟨3152676,3472624⟩,
  ⟨3152637,3472590⟩,
  ⟨3152598,3472557⟩,
  ⟨3152559,3472523⟩,
  ⟨3152521,3472489⟩
]

theorem screenA175400Block15968_16000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15968 screenA175400Boundary16000 screenA175400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 15968 screenA175400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16000_16032 : List CellEndpoint := [
  ⟨3152482,3472456⟩,
  ⟨3152443,3472422⟩,
  ⟨3152404,3472389⟩,
  ⟨3152366,3472355⟩,
  ⟨3152327,3472322⟩,
  ⟨3152288,3472288⟩,
  ⟨3152249,3472255⟩,
  ⟨3152211,3472221⟩,
  ⟨3152172,3472188⟩,
  ⟨3152133,3472154⟩,
  ⟨3152094,3472120⟩,
  ⟨3152056,3472087⟩,
  ⟨3152017,3472053⟩,
  ⟨3151978,3472020⟩,
  ⟨3151939,3471986⟩,
  ⟨3151901,3471953⟩,
  ⟨3151862,3471919⟩,
  ⟨3151823,3471886⟩,
  ⟨3151784,3471852⟩,
  ⟨3151746,3471819⟩,
  ⟨3151707,3471785⟩,
  ⟨3151668,3471752⟩,
  ⟨3151630,3471718⟩,
  ⟨3151591,3471685⟩,
  ⟨3151552,3471651⟩,
  ⟨3151513,3471618⟩,
  ⟨3151475,3471584⟩,
  ⟨3151436,3471551⟩,
  ⟨3151397,3471517⟩,
  ⟨3151358,3471484⟩,
  ⟨3151320,3471450⟩,
  ⟨3151281,3471417⟩
]

theorem screenA175400Block16000_16032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16000 screenA175400Boundary16032 screenA175400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16000 screenA175400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16032_16064 : List CellEndpoint := [
  ⟨3151242,3471383⟩,
  ⟨3151204,3471350⟩,
  ⟨3151165,3471316⟩,
  ⟨3151126,3471283⟩,
  ⟨3151088,3471249⟩,
  ⟨3151049,3471216⟩,
  ⟨3151010,3471182⟩,
  ⟨3150971,3471149⟩,
  ⟨3150933,3471115⟩,
  ⟨3150894,3471082⟩,
  ⟨3150855,3471048⟩,
  ⟨3150817,3471015⟩,
  ⟨3150778,3470981⟩,
  ⟨3150739,3470948⟩,
  ⟨3150701,3470914⟩,
  ⟨3150662,3470881⟩,
  ⟨3150623,3470847⟩,
  ⟨3150585,3470814⟩,
  ⟨3150546,3470780⟩,
  ⟨3150507,3470747⟩,
  ⟨3150469,3470714⟩,
  ⟨3150430,3470680⟩,
  ⟨3150391,3470647⟩,
  ⟨3150353,3470613⟩,
  ⟨3150314,3470580⟩,
  ⟨3150275,3470546⟩,
  ⟨3150237,3470513⟩,
  ⟨3150198,3470479⟩,
  ⟨3150159,3470446⟩,
  ⟨3150121,3470413⟩,
  ⟨3150082,3470379⟩,
  ⟨3150043,3470346⟩
]

theorem screenA175400Block16032_16064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16032 screenA175400Boundary16064 screenA175400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16032 screenA175400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16064_16096 : List CellEndpoint := [
  ⟨3150005,3470312⟩,
  ⟨3149966,3470279⟩,
  ⟨3149927,3470245⟩,
  ⟨3149889,3470212⟩,
  ⟨3149850,3470178⟩,
  ⟨3149811,3470145⟩,
  ⟨3149773,3470112⟩,
  ⟨3149734,3470078⟩,
  ⟨3149695,3470045⟩,
  ⟨3149657,3470011⟩,
  ⟨3149618,3469978⟩,
  ⟨3149580,3469944⟩,
  ⟨3149541,3469911⟩,
  ⟨3149502,3469878⟩,
  ⟨3149464,3469844⟩,
  ⟨3149425,3469811⟩,
  ⟨3149386,3469777⟩,
  ⟨3149348,3469744⟩,
  ⟨3149309,3469711⟩,
  ⟨3149270,3469677⟩,
  ⟨3149232,3469644⟩,
  ⟨3149193,3469610⟩,
  ⟨3149155,3469577⟩,
  ⟨3149116,3469544⟩,
  ⟨3149077,3469510⟩,
  ⟨3149039,3469477⟩,
  ⟨3149000,3469443⟩,
  ⟨3148962,3469410⟩,
  ⟨3148923,3469377⟩,
  ⟨3148884,3469343⟩,
  ⟨3148846,3469310⟩,
  ⟨3148807,3469276⟩
]

theorem screenA175400Block16064_16096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16064 screenA175400Boundary16096 screenA175400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16064 screenA175400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16096_16128 : List CellEndpoint := [
  ⟨3148769,3469243⟩,
  ⟨3148730,3469210⟩,
  ⟨3148691,3469176⟩,
  ⟨3148653,3469143⟩,
  ⟨3148614,3469110⟩,
  ⟨3148576,3469076⟩,
  ⟨3148537,3469043⟩,
  ⟨3148498,3469009⟩,
  ⟨3148460,3468976⟩,
  ⟨3148421,3468943⟩,
  ⟨3148383,3468909⟩,
  ⟨3148344,3468876⟩,
  ⟨3148306,3468843⟩,
  ⟨3148267,3468809⟩,
  ⟨3148228,3468776⟩,
  ⟨3148190,3468743⟩,
  ⟨3148151,3468709⟩,
  ⟨3148113,3468676⟩,
  ⟨3148074,3468643⟩,
  ⟨3148036,3468609⟩,
  ⟨3147997,3468576⟩,
  ⟨3147958,3468543⟩,
  ⟨3147920,3468509⟩,
  ⟨3147881,3468476⟩,
  ⟨3147843,3468442⟩,
  ⟨3147804,3468409⟩,
  ⟨3147766,3468376⟩,
  ⟨3147727,3468342⟩,
  ⟨3147689,3468309⟩,
  ⟨3147650,3468276⟩,
  ⟨3147612,3468242⟩,
  ⟨3147573,3468209⟩
]

theorem screenA175400Block16096_16128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16096 screenA175400Boundary16128 screenA175400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16096 screenA175400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16128_16160 : List CellEndpoint := [
  ⟨3147534,3468176⟩,
  ⟨3147496,3468143⟩,
  ⟨3147457,3468109⟩,
  ⟨3147419,3468076⟩,
  ⟨3147380,3468043⟩,
  ⟨3147342,3468009⟩,
  ⟨3147303,3467976⟩,
  ⟨3147265,3467943⟩,
  ⟨3147226,3467909⟩,
  ⟨3147188,3467876⟩,
  ⟨3147149,3467843⟩,
  ⟨3147111,3467809⟩,
  ⟨3147072,3467776⟩,
  ⟨3147034,3467743⟩,
  ⟨3146995,3467709⟩,
  ⟨3146957,3467676⟩,
  ⟨3146918,3467643⟩,
  ⟨3146880,3467610⟩,
  ⟨3146841,3467576⟩,
  ⟨3146803,3467543⟩,
  ⟨3146764,3467510⟩,
  ⟨3146726,3467476⟩,
  ⟨3146687,3467443⟩,
  ⟨3146649,3467410⟩,
  ⟨3146610,3467377⟩,
  ⟨3146572,3467343⟩,
  ⟨3146533,3467310⟩,
  ⟨3146495,3467277⟩,
  ⟨3146456,3467243⟩,
  ⟨3146418,3467210⟩,
  ⟨3146379,3467177⟩,
  ⟨3146341,3467144⟩
]

theorem screenA175400Block16128_16160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16128 screenA175400Boundary16160 screenA175400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16128 screenA175400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16160_16192 : List CellEndpoint := [
  ⟨3146302,3467110⟩,
  ⟨3146264,3467077⟩,
  ⟨3146225,3467044⟩,
  ⟨3146187,3467011⟩,
  ⟨3146148,3466977⟩,
  ⟨3146110,3466944⟩,
  ⟨3146071,3466911⟩,
  ⟨3146033,3466878⟩,
  ⟨3145994,3466844⟩,
  ⟨3145956,3466811⟩,
  ⟨3145917,3466778⟩,
  ⟨3145879,3466745⟩,
  ⟨3145841,3466711⟩,
  ⟨3145802,3466678⟩,
  ⟨3145764,3466645⟩,
  ⟨3145725,3466612⟩,
  ⟨3145687,3466578⟩,
  ⟨3145648,3466545⟩,
  ⟨3145610,3466512⟩,
  ⟨3145571,3466479⟩,
  ⟨3145533,3466445⟩,
  ⟨3145494,3466412⟩,
  ⟨3145456,3466379⟩,
  ⟨3145418,3466346⟩,
  ⟨3145379,3466313⟩,
  ⟨3145341,3466279⟩,
  ⟨3145302,3466246⟩,
  ⟨3145264,3466213⟩,
  ⟨3145225,3466180⟩,
  ⟨3145187,3466146⟩,
  ⟨3145148,3466113⟩,
  ⟨3145110,3466080⟩
]

theorem screenA175400Block16160_16192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16160 screenA175400Boundary16192 screenA175400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16160 screenA175400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16192_16224 : List CellEndpoint := [
  ⟨3145072,3466047⟩,
  ⟨3145033,3466014⟩,
  ⟨3144995,3465980⟩,
  ⟨3144956,3465947⟩,
  ⟨3144918,3465914⟩,
  ⟨3144879,3465881⟩,
  ⟨3144841,3465848⟩,
  ⟨3144803,3465814⟩,
  ⟨3144764,3465781⟩,
  ⟨3144726,3465748⟩,
  ⟨3144687,3465715⟩,
  ⟨3144649,3465682⟩,
  ⟨3144611,3465648⟩,
  ⟨3144572,3465615⟩,
  ⟨3144534,3465582⟩,
  ⟨3144495,3465549⟩,
  ⟨3144457,3465516⟩,
  ⟨3144418,3465483⟩,
  ⟨3144380,3465449⟩,
  ⟨3144342,3465416⟩,
  ⟨3144303,3465383⟩,
  ⟨3144265,3465350⟩,
  ⟨3144226,3465317⟩,
  ⟨3144188,3465283⟩,
  ⟨3144150,3465250⟩,
  ⟨3144111,3465217⟩,
  ⟨3144073,3465184⟩,
  ⟨3144035,3465151⟩,
  ⟨3143996,3465118⟩,
  ⟨3143958,3465084⟩,
  ⟨3143919,3465051⟩,
  ⟨3143881,3465018⟩
]

theorem screenA175400Block16192_16224 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16192 screenA175400Boundary16224 screenA175400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16192 screenA175400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16224_16256 : List CellEndpoint := [
  ⟨3143843,3464985⟩,
  ⟨3143804,3464952⟩,
  ⟨3143766,3464919⟩,
  ⟨3143727,3464886⟩,
  ⟨3143689,3464852⟩,
  ⟨3143651,3464819⟩,
  ⟨3143612,3464786⟩,
  ⟨3143574,3464753⟩,
  ⟨3143536,3464720⟩,
  ⟨3143497,3464687⟩,
  ⟨3143459,3464654⟩,
  ⟨3143421,3464620⟩,
  ⟨3143382,3464587⟩,
  ⟨3143344,3464554⟩,
  ⟨3143305,3464521⟩,
  ⟨3143267,3464488⟩,
  ⟨3143229,3464455⟩,
  ⟨3143190,3464422⟩,
  ⟨3143152,3464389⟩,
  ⟨3143114,3464355⟩,
  ⟨3143075,3464322⟩,
  ⟨3143037,3464289⟩,
  ⟨3142999,3464256⟩,
  ⟨3142960,3464223⟩,
  ⟨3142922,3464190⟩,
  ⟨3142884,3464157⟩,
  ⟨3142845,3464124⟩,
  ⟨3142807,3464091⟩,
  ⟨3142769,3464057⟩,
  ⟨3142730,3464024⟩,
  ⟨3142692,3463991⟩,
  ⟨3142654,3463958⟩
]

theorem screenA175400Block16224_16256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16224 screenA175400Boundary16256 screenA175400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16224 screenA175400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16256_16288 : List CellEndpoint := [
  ⟨3142615,3463925⟩,
  ⟨3142577,3463892⟩,
  ⟨3142539,3463859⟩,
  ⟨3142500,3463826⟩,
  ⟨3142462,3463793⟩,
  ⟨3142424,3463760⟩,
  ⟨3142386,3463726⟩,
  ⟨3142347,3463693⟩,
  ⟨3142309,3463660⟩,
  ⟨3142271,3463627⟩,
  ⟨3142232,3463594⟩,
  ⟨3142194,3463561⟩,
  ⟨3142156,3463528⟩,
  ⟨3142117,3463495⟩,
  ⟨3142079,3463462⟩,
  ⟨3142041,3463429⟩,
  ⟨3142002,3463396⟩,
  ⟨3141964,3463363⟩,
  ⟨3141926,3463330⟩,
  ⟨3141888,3463297⟩,
  ⟨3141849,3463263⟩,
  ⟨3141811,3463230⟩,
  ⟨3141773,3463197⟩,
  ⟨3141734,3463164⟩,
  ⟨3141696,3463131⟩,
  ⟨3141658,3463098⟩,
  ⟨3141620,3463065⟩,
  ⟨3141581,3463032⟩,
  ⟨3141543,3462999⟩,
  ⟨3141505,3462966⟩,
  ⟨3141467,3462933⟩,
  ⟨3141428,3462900⟩
]

theorem screenA175400Block16256_16288 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16256 screenA175400Boundary16288 screenA175400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16256 screenA175400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16288_16320 : List CellEndpoint := [
  ⟨3141390,3462867⟩,
  ⟨3141352,3462834⟩,
  ⟨3141313,3462801⟩,
  ⟨3141275,3462768⟩,
  ⟨3141237,3462735⟩,
  ⟨3141199,3462702⟩,
  ⟨3141160,3462669⟩,
  ⟨3141122,3462636⟩,
  ⟨3141084,3462603⟩,
  ⟨3141046,3462570⟩,
  ⟨3141007,3462537⟩,
  ⟨3140969,3462504⟩,
  ⟨3140931,3462471⟩,
  ⟨3140893,3462437⟩,
  ⟨3140854,3462404⟩,
  ⟨3140816,3462371⟩,
  ⟨3140778,3462338⟩,
  ⟨3140740,3462305⟩,
  ⟨3140701,3462272⟩,
  ⟨3140663,3462239⟩,
  ⟨3140625,3462206⟩,
  ⟨3140587,3462173⟩,
  ⟨3140549,3462140⟩,
  ⟨3140510,3462107⟩,
  ⟨3140472,3462074⟩,
  ⟨3140434,3462041⟩,
  ⟨3140396,3462008⟩,
  ⟨3140357,3461975⟩,
  ⟨3140319,3461942⟩,
  ⟨3140281,3461909⟩,
  ⟨3140243,3461876⟩,
  ⟨3140205,3461843⟩
]

theorem screenA175400Block16288_16320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16288 screenA175400Boundary16320 screenA175400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16288 screenA175400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16320_16352 : List CellEndpoint := [
  ⟨3140166,3461810⟩,
  ⟨3140128,3461777⟩,
  ⟨3140090,3461745⟩,
  ⟨3140052,3461712⟩,
  ⟨3140013,3461679⟩,
  ⟨3139975,3461646⟩,
  ⟨3139937,3461613⟩,
  ⟨3139899,3461580⟩,
  ⟨3139861,3461547⟩,
  ⟨3139822,3461514⟩,
  ⟨3139784,3461481⟩,
  ⟨3139746,3461448⟩,
  ⟨3139708,3461415⟩,
  ⟨3139670,3461382⟩,
  ⟨3139631,3461349⟩,
  ⟨3139593,3461316⟩,
  ⟨3139555,3461283⟩,
  ⟨3139517,3461250⟩,
  ⟨3139479,3461217⟩,
  ⟨3139441,3461184⟩,
  ⟨3139402,3461151⟩,
  ⟨3139364,3461118⟩,
  ⟨3139326,3461085⟩,
  ⟨3139288,3461052⟩,
  ⟨3139250,3461019⟩,
  ⟨3139212,3460986⟩,
  ⟨3139173,3460953⟩,
  ⟨3139135,3460921⟩,
  ⟨3139097,3460888⟩,
  ⟨3139059,3460855⟩,
  ⟨3139021,3460822⟩,
  ⟨3138983,3460789⟩
]

theorem screenA175400Block16320_16352 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16320 screenA175400Boundary16352 screenA175400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16320 screenA175400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows16352_16384 : List CellEndpoint := [
  ⟨3138944,3460756⟩,
  ⟨3138906,3460723⟩,
  ⟨3138868,3460690⟩,
  ⟨3138830,3460657⟩,
  ⟨3138792,3460624⟩,
  ⟨3138754,3460591⟩,
  ⟨3138715,3460558⟩,
  ⟨3138677,3460525⟩,
  ⟨3138639,3460493⟩,
  ⟨3138601,3460460⟩,
  ⟨3138563,3460427⟩,
  ⟨3138525,3460394⟩,
  ⟨3138487,3460361⟩,
  ⟨3138448,3460328⟩,
  ⟨3138410,3460295⟩,
  ⟨3138372,3460262⟩,
  ⟨3138334,3460229⟩,
  ⟨3138296,3460196⟩,
  ⟨3138258,3460163⟩,
  ⟨3138220,3460131⟩,
  ⟨3138182,3460098⟩,
  ⟨3138143,3460065⟩,
  ⟨3138105,3460032⟩,
  ⟨3138067,3459999⟩,
  ⟨3138029,3459966⟩,
  ⟨3137991,3459933⟩,
  ⟨3137953,3459900⟩,
  ⟨3137915,3459867⟩,
  ⟨3137877,3459835⟩,
  ⟨3137838,3459802⟩,
  ⟨3137800,3459769⟩,
  ⟨3137762,3459736⟩
]

theorem screenA175400Block16352_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16352 screenA175400Boundary16384 screenA175400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 16352 screenA175400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows15872_15936 : List CellEndpoint := screenA175400Rows15872_15904++screenA175400Rows15904_15936
theorem screenA175400Block15872_15936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15872 screenA175400Boundary15936 screenA175400Rows15872_15936 :=
  screenA175400Block15872_15904.append screenA175400Block15904_15936

def screenA175400Rows15936_16000 : List CellEndpoint := screenA175400Rows15936_15968++screenA175400Rows15968_16000
theorem screenA175400Block15936_16000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15936 screenA175400Boundary16000 screenA175400Rows15936_16000 :=
  screenA175400Block15936_15968.append screenA175400Block15968_16000

def screenA175400Rows15872_16000 : List CellEndpoint := screenA175400Rows15872_15936++screenA175400Rows15936_16000
theorem screenA175400Block15872_16000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15872 screenA175400Boundary16000 screenA175400Rows15872_16000 :=
  screenA175400Block15872_15936.append screenA175400Block15936_16000

def screenA175400Rows16000_16064 : List CellEndpoint := screenA175400Rows16000_16032++screenA175400Rows16032_16064
theorem screenA175400Block16000_16064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16000 screenA175400Boundary16064 screenA175400Rows16000_16064 :=
  screenA175400Block16000_16032.append screenA175400Block16032_16064

def screenA175400Rows16064_16128 : List CellEndpoint := screenA175400Rows16064_16096++screenA175400Rows16096_16128
theorem screenA175400Block16064_16128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16064 screenA175400Boundary16128 screenA175400Rows16064_16128 :=
  screenA175400Block16064_16096.append screenA175400Block16096_16128

def screenA175400Rows16000_16128 : List CellEndpoint := screenA175400Rows16000_16064++screenA175400Rows16064_16128
theorem screenA175400Block16000_16128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16000 screenA175400Boundary16128 screenA175400Rows16000_16128 :=
  screenA175400Block16000_16064.append screenA175400Block16064_16128

def screenA175400Rows15872_16128 : List CellEndpoint := screenA175400Rows15872_16000++screenA175400Rows16000_16128
theorem screenA175400Block15872_16128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15872 screenA175400Boundary16128 screenA175400Rows15872_16128 :=
  screenA175400Block15872_16000.append screenA175400Block16000_16128

def screenA175400Rows16128_16192 : List CellEndpoint := screenA175400Rows16128_16160++screenA175400Rows16160_16192
theorem screenA175400Block16128_16192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16128 screenA175400Boundary16192 screenA175400Rows16128_16192 :=
  screenA175400Block16128_16160.append screenA175400Block16160_16192

def screenA175400Rows16192_16256 : List CellEndpoint := screenA175400Rows16192_16224++screenA175400Rows16224_16256
theorem screenA175400Block16192_16256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16192 screenA175400Boundary16256 screenA175400Rows16192_16256 :=
  screenA175400Block16192_16224.append screenA175400Block16224_16256

def screenA175400Rows16128_16256 : List CellEndpoint := screenA175400Rows16128_16192++screenA175400Rows16192_16256
theorem screenA175400Block16128_16256 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16128 screenA175400Boundary16256 screenA175400Rows16128_16256 :=
  screenA175400Block16128_16192.append screenA175400Block16192_16256

def screenA175400Rows16256_16320 : List CellEndpoint := screenA175400Rows16256_16288++screenA175400Rows16288_16320
theorem screenA175400Block16256_16320 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16256 screenA175400Boundary16320 screenA175400Rows16256_16320 :=
  screenA175400Block16256_16288.append screenA175400Block16288_16320

def screenA175400Rows16320_16384 : List CellEndpoint := screenA175400Rows16320_16352++screenA175400Rows16352_16384
theorem screenA175400Block16320_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16320 screenA175400Boundary16384 screenA175400Rows16320_16384 :=
  screenA175400Block16320_16352.append screenA175400Block16352_16384

def screenA175400Rows16256_16384 : List CellEndpoint := screenA175400Rows16256_16320++screenA175400Rows16320_16384
theorem screenA175400Block16256_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16256 screenA175400Boundary16384 screenA175400Rows16256_16384 :=
  screenA175400Block16256_16320.append screenA175400Block16320_16384

def screenA175400Rows16128_16384 : List CellEndpoint := screenA175400Rows16128_16256++screenA175400Rows16256_16384
theorem screenA175400Block16128_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary16128 screenA175400Boundary16384 screenA175400Rows16128_16384 :=
  screenA175400Block16128_16256.append screenA175400Block16256_16384

def screenA175400Rows15872_16384 : List CellEndpoint := screenA175400Rows15872_16128++screenA175400Rows16128_16384
theorem screenA175400Block15872_16384 : GridCertificateBlock screenA175400Parameters screenA175400Boundary15872 screenA175400Boundary16384 screenA175400Rows15872_16384 :=
  screenA175400Block15872_16128.append screenA175400Block16128_16384

end V8.RealModel.ScreenGrid
