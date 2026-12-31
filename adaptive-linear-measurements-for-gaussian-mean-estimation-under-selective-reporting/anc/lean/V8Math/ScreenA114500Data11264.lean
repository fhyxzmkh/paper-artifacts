import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows11264_11296 : List CellEndpoint := [
  ⟨3231839,3538148⟩,
  ⟨3231786,3538101⟩,
  ⟨3231734,3538054⟩,
  ⟨3231682,3538007⟩,
  ⟨3231629,3537960⟩,
  ⟨3231577,3537914⟩,
  ⟨3231524,3537867⟩,
  ⟨3231472,3537820⟩,
  ⟨3231420,3537773⟩,
  ⟨3231367,3537726⟩,
  ⟨3231315,3537679⟩,
  ⟨3231263,3537632⟩,
  ⟨3231210,3537586⟩,
  ⟨3231158,3537539⟩,
  ⟨3231106,3537492⟩,
  ⟨3231054,3537445⟩,
  ⟨3231001,3537398⟩,
  ⟨3230949,3537351⟩,
  ⟨3230897,3537305⟩,
  ⟨3230844,3537258⟩,
  ⟨3230792,3537211⟩,
  ⟨3230740,3537164⟩,
  ⟨3230687,3537117⟩,
  ⟨3230635,3537071⟩,
  ⟨3230583,3537024⟩,
  ⟨3230531,3536977⟩,
  ⟨3230478,3536930⟩,
  ⟨3230426,3536883⟩,
  ⟨3230374,3536837⟩,
  ⟨3230321,3536790⟩,
  ⟨3230269,3536743⟩,
  ⟨3230217,3536696⟩
]

theorem screenA114500Block11264_11296 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary11296 screenA114500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11264 screenA114500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11296_11328 : List CellEndpoint := [
  ⟨3230165,3536650⟩,
  ⟨3230112,3536603⟩,
  ⟨3230060,3536556⟩,
  ⟨3230008,3536509⟩,
  ⟨3229956,3536463⟩,
  ⟨3229903,3536416⟩,
  ⟨3229851,3536369⟩,
  ⟨3229799,3536322⟩,
  ⟨3229747,3536276⟩,
  ⟨3229695,3536229⟩,
  ⟨3229642,3536182⟩,
  ⟨3229590,3536135⟩,
  ⟨3229538,3536089⟩,
  ⟨3229486,3536042⟩,
  ⟨3229433,3535995⟩,
  ⟨3229381,3535949⟩,
  ⟨3229329,3535902⟩,
  ⟨3229277,3535855⟩,
  ⟨3229225,3535808⟩,
  ⟨3229173,3535762⟩,
  ⟨3229120,3535715⟩,
  ⟨3229068,3535668⟩,
  ⟨3229016,3535622⟩,
  ⟨3228964,3535575⟩,
  ⟨3228912,3535528⟩,
  ⟨3228859,3535482⟩,
  ⟨3228807,3535435⟩,
  ⟨3228755,3535388⟩,
  ⟨3228703,3535342⟩,
  ⟨3228651,3535295⟩,
  ⟨3228599,3535248⟩,
  ⟨3228546,3535202⟩
]

theorem screenA114500Block11296_11328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11296 screenA114500Boundary11328 screenA114500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11296 screenA114500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11328_11360 : List CellEndpoint := [
  ⟨3228494,3535155⟩,
  ⟨3228442,3535108⟩,
  ⟨3228390,3535062⟩,
  ⟨3228338,3535015⟩,
  ⟨3228286,3534968⟩,
  ⟨3228234,3534922⟩,
  ⟨3228182,3534875⟩,
  ⟨3228129,3534828⟩,
  ⟨3228077,3534782⟩,
  ⟨3228025,3534735⟩,
  ⟨3227973,3534689⟩,
  ⟨3227921,3534642⟩,
  ⟨3227869,3534595⟩,
  ⟨3227817,3534549⟩,
  ⟨3227765,3534502⟩,
  ⟨3227713,3534456⟩,
  ⟨3227661,3534409⟩,
  ⟨3227608,3534362⟩,
  ⟨3227556,3534316⟩,
  ⟨3227504,3534269⟩,
  ⟨3227452,3534223⟩,
  ⟨3227400,3534176⟩,
  ⟨3227348,3534129⟩,
  ⟨3227296,3534083⟩,
  ⟨3227244,3534036⟩,
  ⟨3227192,3533990⟩,
  ⟨3227140,3533943⟩,
  ⟨3227088,3533897⟩,
  ⟨3227036,3533850⟩,
  ⟨3226984,3533804⟩,
  ⟨3226932,3533757⟩,
  ⟨3226880,3533710⟩
]

theorem screenA114500Block11328_11360 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11328 screenA114500Boundary11360 screenA114500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11328 screenA114500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11360_11392 : List CellEndpoint := [
  ⟨3226828,3533664⟩,
  ⟨3226776,3533617⟩,
  ⟨3226724,3533571⟩,
  ⟨3226672,3533524⟩,
  ⟨3226620,3533478⟩,
  ⟨3226568,3533431⟩,
  ⟨3226516,3533385⟩,
  ⟨3226464,3533338⟩,
  ⟨3226412,3533292⟩,
  ⟨3226360,3533245⟩,
  ⟨3226308,3533199⟩,
  ⟨3226256,3533152⟩,
  ⟨3226204,3533106⟩,
  ⟨3226152,3533059⟩,
  ⟨3226100,3533013⟩,
  ⟨3226048,3532966⟩,
  ⟨3225996,3532920⟩,
  ⟨3225944,3532873⟩,
  ⟨3225892,3532827⟩,
  ⟨3225840,3532780⟩,
  ⟨3225788,3532734⟩,
  ⟨3225736,3532687⟩,
  ⟨3225684,3532641⟩,
  ⟨3225632,3532595⟩,
  ⟨3225580,3532548⟩,
  ⟨3225528,3532502⟩,
  ⟨3225476,3532455⟩,
  ⟨3225424,3532409⟩,
  ⟨3225372,3532362⟩,
  ⟨3225320,3532316⟩,
  ⟨3225268,3532269⟩,
  ⟨3225216,3532223⟩
]

theorem screenA114500Block11360_11392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11360 screenA114500Boundary11392 screenA114500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11360 screenA114500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11392_11424 : List CellEndpoint := [
  ⟨3225165,3532177⟩,
  ⟨3225113,3532130⟩,
  ⟨3225061,3532084⟩,
  ⟨3225009,3532037⟩,
  ⟨3224957,3531991⟩,
  ⟨3224905,3531944⟩,
  ⟨3224853,3531898⟩,
  ⟨3224801,3531852⟩,
  ⟨3224749,3531805⟩,
  ⟨3224697,3531759⟩,
  ⟨3224646,3531713⟩,
  ⟨3224594,3531666⟩,
  ⟨3224542,3531620⟩,
  ⟨3224490,3531573⟩,
  ⟨3224438,3531527⟩,
  ⟨3224386,3531481⟩,
  ⟨3224334,3531434⟩,
  ⟨3224282,3531388⟩,
  ⟨3224231,3531342⟩,
  ⟨3224179,3531295⟩,
  ⟨3224127,3531249⟩,
  ⟨3224075,3531202⟩,
  ⟨3224023,3531156⟩,
  ⟨3223971,3531110⟩,
  ⟨3223919,3531063⟩,
  ⟨3223868,3531017⟩,
  ⟨3223816,3530971⟩,
  ⟨3223764,3530924⟩,
  ⟨3223712,3530878⟩,
  ⟨3223660,3530832⟩,
  ⟨3223609,3530785⟩,
  ⟨3223557,3530739⟩
]

theorem screenA114500Block11392_11424 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11392 screenA114500Boundary11424 screenA114500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11392 screenA114500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11424_11456 : List CellEndpoint := [
  ⟨3223505,3530693⟩,
  ⟨3223453,3530647⟩,
  ⟨3223401,3530600⟩,
  ⟨3223350,3530554⟩,
  ⟨3223298,3530508⟩,
  ⟨3223246,3530461⟩,
  ⟨3223194,3530415⟩,
  ⟨3223142,3530369⟩,
  ⟨3223091,3530322⟩,
  ⟨3223039,3530276⟩,
  ⟨3222987,3530230⟩,
  ⟨3222935,3530184⟩,
  ⟨3222883,3530137⟩,
  ⟨3222832,3530091⟩,
  ⟨3222780,3530045⟩,
  ⟨3222728,3529999⟩,
  ⟨3222676,3529952⟩,
  ⟨3222625,3529906⟩,
  ⟨3222573,3529860⟩,
  ⟨3222521,3529814⟩,
  ⟨3222469,3529767⟩,
  ⟨3222418,3529721⟩,
  ⟨3222366,3529675⟩,
  ⟨3222314,3529629⟩,
  ⟨3222262,3529582⟩,
  ⟨3222211,3529536⟩,
  ⟨3222159,3529490⟩,
  ⟨3222107,3529444⟩,
  ⟨3222056,3529397⟩,
  ⟨3222004,3529351⟩,
  ⟨3221952,3529305⟩,
  ⟨3221900,3529259⟩
]

theorem screenA114500Block11424_11456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11424 screenA114500Boundary11456 screenA114500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11424 screenA114500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11456_11488 : List CellEndpoint := [
  ⟨3221849,3529213⟩,
  ⟨3221797,3529166⟩,
  ⟨3221745,3529120⟩,
  ⟨3221694,3529074⟩,
  ⟨3221642,3529028⟩,
  ⟨3221590,3528982⟩,
  ⟨3221539,3528936⟩,
  ⟨3221487,3528889⟩,
  ⟨3221435,3528843⟩,
  ⟨3221384,3528797⟩,
  ⟨3221332,3528751⟩,
  ⟨3221280,3528705⟩,
  ⟨3221229,3528659⟩,
  ⟨3221177,3528612⟩,
  ⟨3221125,3528566⟩,
  ⟨3221074,3528520⟩,
  ⟨3221022,3528474⟩,
  ⟨3220970,3528428⟩,
  ⟨3220919,3528382⟩,
  ⟨3220867,3528336⟩,
  ⟨3220815,3528289⟩,
  ⟨3220764,3528243⟩,
  ⟨3220712,3528197⟩,
  ⟨3220660,3528151⟩,
  ⟨3220609,3528105⟩,
  ⟨3220557,3528059⟩,
  ⟨3220506,3528013⟩,
  ⟨3220454,3527967⟩,
  ⟨3220402,3527920⟩,
  ⟨3220351,3527874⟩,
  ⟨3220299,3527828⟩,
  ⟨3220248,3527782⟩
]

theorem screenA114500Block11456_11488 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11456 screenA114500Boundary11488 screenA114500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11456 screenA114500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11488_11520 : List CellEndpoint := [
  ⟨3220196,3527736⟩,
  ⟨3220144,3527690⟩,
  ⟨3220093,3527644⟩,
  ⟨3220041,3527598⟩,
  ⟨3219990,3527552⟩,
  ⟨3219938,3527506⟩,
  ⟨3219887,3527460⟩,
  ⟨3219835,3527414⟩,
  ⟨3219783,3527368⟩,
  ⟨3219732,3527321⟩,
  ⟨3219680,3527275⟩,
  ⟨3219629,3527229⟩,
  ⟨3219577,3527183⟩,
  ⟨3219526,3527137⟩,
  ⟨3219474,3527091⟩,
  ⟨3219423,3527045⟩,
  ⟨3219371,3526999⟩,
  ⟨3219319,3526953⟩,
  ⟨3219268,3526907⟩,
  ⟨3219216,3526861⟩,
  ⟨3219165,3526815⟩,
  ⟨3219113,3526769⟩,
  ⟨3219062,3526723⟩,
  ⟨3219010,3526677⟩,
  ⟨3218959,3526631⟩,
  ⟨3218907,3526585⟩,
  ⟨3218856,3526539⟩,
  ⟨3218804,3526493⟩,
  ⟨3218753,3526447⟩,
  ⟨3218701,3526401⟩,
  ⟨3218650,3526355⟩,
  ⟨3218598,3526309⟩
]

theorem screenA114500Block11488_11520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11488 screenA114500Boundary11520 screenA114500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11488 screenA114500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11520_11552 : List CellEndpoint := [
  ⟨3218547,3526263⟩,
  ⟨3218495,3526217⟩,
  ⟨3218444,3526171⟩,
  ⟨3218392,3526125⟩,
  ⟨3218341,3526079⟩,
  ⟨3218290,3526033⟩,
  ⟨3218238,3525987⟩,
  ⟨3218187,3525941⟩,
  ⟨3218135,3525895⟩,
  ⟨3218084,3525849⟩,
  ⟨3218032,3525804⟩,
  ⟨3217981,3525758⟩,
  ⟨3217929,3525712⟩,
  ⟨3217878,3525666⟩,
  ⟨3217826,3525620⟩,
  ⟨3217775,3525574⟩,
  ⟨3217724,3525528⟩,
  ⟨3217672,3525482⟩,
  ⟨3217621,3525436⟩,
  ⟨3217569,3525390⟩,
  ⟨3217518,3525344⟩,
  ⟨3217466,3525298⟩,
  ⟨3217415,3525253⟩,
  ⟨3217364,3525207⟩,
  ⟨3217312,3525161⟩,
  ⟨3217261,3525115⟩,
  ⟨3217209,3525069⟩,
  ⟨3217158,3525023⟩,
  ⟨3217107,3524977⟩,
  ⟨3217055,3524931⟩,
  ⟨3217004,3524885⟩,
  ⟨3216952,3524840⟩
]

theorem screenA114500Block11520_11552 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11520 screenA114500Boundary11552 screenA114500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11520 screenA114500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11552_11584 : List CellEndpoint := [
  ⟨3216901,3524794⟩,
  ⟨3216850,3524748⟩,
  ⟨3216798,3524702⟩,
  ⟨3216747,3524656⟩,
  ⟨3216696,3524610⟩,
  ⟨3216644,3524564⟩,
  ⟨3216593,3524519⟩,
  ⟨3216542,3524473⟩,
  ⟨3216490,3524427⟩,
  ⟨3216439,3524381⟩,
  ⟨3216387,3524335⟩,
  ⟨3216336,3524289⟩,
  ⟨3216285,3524244⟩,
  ⟨3216233,3524198⟩,
  ⟨3216182,3524152⟩,
  ⟨3216131,3524106⟩,
  ⟨3216079,3524060⟩,
  ⟨3216028,3524014⟩,
  ⟨3215977,3523969⟩,
  ⟨3215925,3523923⟩,
  ⟨3215874,3523877⟩,
  ⟨3215823,3523831⟩,
  ⟨3215772,3523785⟩,
  ⟨3215720,3523740⟩,
  ⟨3215669,3523694⟩,
  ⟨3215618,3523648⟩,
  ⟨3215566,3523602⟩,
  ⟨3215515,3523557⟩,
  ⟨3215464,3523511⟩,
  ⟨3215412,3523465⟩,
  ⟨3215361,3523419⟩,
  ⟨3215310,3523374⟩
]

theorem screenA114500Block11552_11584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11552 screenA114500Boundary11584 screenA114500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11552 screenA114500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11584_11616 : List CellEndpoint := [
  ⟨3215259,3523328⟩,
  ⟨3215207,3523282⟩,
  ⟨3215156,3523236⟩,
  ⟨3215105,3523191⟩,
  ⟨3215054,3523145⟩,
  ⟨3215002,3523099⟩,
  ⟨3214951,3523053⟩,
  ⟨3214900,3523008⟩,
  ⟨3214849,3522962⟩,
  ⟨3214797,3522916⟩,
  ⟨3214746,3522870⟩,
  ⟨3214695,3522825⟩,
  ⟨3214644,3522779⟩,
  ⟨3214592,3522733⟩,
  ⟨3214541,3522688⟩,
  ⟨3214490,3522642⟩,
  ⟨3214439,3522596⟩,
  ⟨3214388,3522550⟩,
  ⟨3214336,3522505⟩,
  ⟨3214285,3522459⟩,
  ⟨3214234,3522413⟩,
  ⟨3214183,3522368⟩,
  ⟨3214132,3522322⟩,
  ⟨3214080,3522276⟩,
  ⟨3214029,3522231⟩,
  ⟨3213978,3522185⟩,
  ⟨3213927,3522139⟩,
  ⟨3213876,3522094⟩,
  ⟨3213824,3522048⟩,
  ⟨3213773,3522002⟩,
  ⟨3213722,3521957⟩,
  ⟨3213671,3521911⟩
]

theorem screenA114500Block11584_11616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11584 screenA114500Boundary11616 screenA114500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11584 screenA114500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11616_11648 : List CellEndpoint := [
  ⟨3213620,3521865⟩,
  ⟨3213569,3521820⟩,
  ⟨3213517,3521774⟩,
  ⟨3213466,3521728⟩,
  ⟨3213415,3521683⟩,
  ⟨3213364,3521637⟩,
  ⟨3213313,3521592⟩,
  ⟨3213262,3521546⟩,
  ⟨3213211,3521500⟩,
  ⟨3213159,3521455⟩,
  ⟨3213108,3521409⟩,
  ⟨3213057,3521363⟩,
  ⟨3213006,3521318⟩,
  ⟨3212955,3521272⟩,
  ⟨3212904,3521227⟩,
  ⟨3212853,3521181⟩,
  ⟨3212802,3521135⟩,
  ⟨3212750,3521090⟩,
  ⟨3212699,3521044⟩,
  ⟨3212648,3520999⟩,
  ⟨3212597,3520953⟩,
  ⟨3212546,3520908⟩,
  ⟨3212495,3520862⟩,
  ⟨3212444,3520816⟩,
  ⟨3212393,3520771⟩,
  ⟨3212342,3520725⟩,
  ⟨3212291,3520680⟩,
  ⟨3212240,3520634⟩,
  ⟨3212189,3520589⟩,
  ⟨3212138,3520543⟩,
  ⟨3212086,3520498⟩,
  ⟨3212035,3520452⟩
]

theorem screenA114500Block11616_11648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11616 screenA114500Boundary11648 screenA114500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11616 screenA114500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11648_11680 : List CellEndpoint := [
  ⟨3211984,3520406⟩,
  ⟨3211933,3520361⟩,
  ⟨3211882,3520315⟩,
  ⟨3211831,3520270⟩,
  ⟨3211780,3520224⟩,
  ⟨3211729,3520179⟩,
  ⟨3211678,3520133⟩,
  ⟨3211627,3520088⟩,
  ⟨3211576,3520042⟩,
  ⟨3211525,3519997⟩,
  ⟨3211474,3519951⟩,
  ⟨3211423,3519906⟩,
  ⟨3211372,3519860⟩,
  ⟨3211321,3519815⟩,
  ⟨3211270,3519769⟩,
  ⟨3211219,3519724⟩,
  ⟨3211168,3519678⟩,
  ⟨3211117,3519633⟩,
  ⟨3211066,3519587⟩,
  ⟨3211015,3519542⟩,
  ⟨3210964,3519496⟩,
  ⟨3210913,3519451⟩,
  ⟨3210862,3519405⟩,
  ⟨3210811,3519360⟩,
  ⟨3210760,3519315⟩,
  ⟨3210709,3519269⟩,
  ⟨3210658,3519224⟩,
  ⟨3210607,3519178⟩,
  ⟨3210556,3519133⟩,
  ⟨3210505,3519087⟩,
  ⟨3210454,3519042⟩,
  ⟨3210403,3518996⟩
]

theorem screenA114500Block11648_11680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11648 screenA114500Boundary11680 screenA114500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11648 screenA114500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11680_11712 : List CellEndpoint := [
  ⟨3210352,3518951⟩,
  ⟨3210301,3518906⟩,
  ⟨3210250,3518860⟩,
  ⟨3210199,3518815⟩,
  ⟨3210148,3518769⟩,
  ⟨3210097,3518724⟩,
  ⟨3210046,3518678⟩,
  ⟨3209995,3518633⟩,
  ⟨3209944,3518588⟩,
  ⟨3209894,3518542⟩,
  ⟨3209843,3518497⟩,
  ⟨3209792,3518451⟩,
  ⟨3209741,3518406⟩,
  ⟨3209690,3518361⟩,
  ⟨3209639,3518315⟩,
  ⟨3209588,3518270⟩,
  ⟨3209537,3518225⟩,
  ⟨3209486,3518179⟩,
  ⟨3209435,3518134⟩,
  ⟨3209384,3518088⟩,
  ⟨3209334,3518043⟩,
  ⟨3209283,3517998⟩,
  ⟨3209232,3517952⟩,
  ⟨3209181,3517907⟩,
  ⟨3209130,3517862⟩,
  ⟨3209079,3517816⟩,
  ⟨3209028,3517771⟩,
  ⟨3208977,3517726⟩,
  ⟨3208926,3517680⟩,
  ⟨3208876,3517635⟩,
  ⟨3208825,3517590⟩,
  ⟨3208774,3517544⟩
]

theorem screenA114500Block11680_11712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11680 screenA114500Boundary11712 screenA114500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11680 screenA114500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11712_11744 : List CellEndpoint := [
  ⟨3208723,3517499⟩,
  ⟨3208672,3517454⟩,
  ⟨3208621,3517408⟩,
  ⟨3208571,3517363⟩,
  ⟨3208520,3517318⟩,
  ⟨3208469,3517272⟩,
  ⟨3208418,3517227⟩,
  ⟨3208367,3517182⟩,
  ⟨3208316,3517137⟩,
  ⟨3208266,3517091⟩,
  ⟨3208215,3517046⟩,
  ⟨3208164,3517001⟩,
  ⟨3208113,3516955⟩,
  ⟨3208062,3516910⟩,
  ⟨3208011,3516865⟩,
  ⟨3207961,3516820⟩,
  ⟨3207910,3516774⟩,
  ⟨3207859,3516729⟩,
  ⟨3207808,3516684⟩,
  ⟨3207758,3516638⟩,
  ⟨3207707,3516593⟩,
  ⟨3207656,3516548⟩,
  ⟨3207605,3516503⟩,
  ⟨3207554,3516457⟩,
  ⟨3207504,3516412⟩,
  ⟨3207453,3516367⟩,
  ⟨3207402,3516322⟩,
  ⟨3207351,3516277⟩,
  ⟨3207301,3516231⟩,
  ⟨3207250,3516186⟩,
  ⟨3207199,3516141⟩,
  ⟨3207148,3516096⟩
]

theorem screenA114500Block11712_11744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11712 screenA114500Boundary11744 screenA114500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11712 screenA114500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11744_11776 : List CellEndpoint := [
  ⟨3207098,3516050⟩,
  ⟨3207047,3516005⟩,
  ⟨3206996,3515960⟩,
  ⟨3206945,3515915⟩,
  ⟨3206895,3515870⟩,
  ⟨3206844,3515824⟩,
  ⟨3206793,3515779⟩,
  ⟨3206743,3515734⟩,
  ⟨3206692,3515689⟩,
  ⟨3206641,3515644⟩,
  ⟨3206590,3515598⟩,
  ⟨3206540,3515553⟩,
  ⟨3206489,3515508⟩,
  ⟨3206438,3515463⟩,
  ⟨3206388,3515418⟩,
  ⟨3206337,3515373⟩,
  ⟨3206286,3515327⟩,
  ⟨3206236,3515282⟩,
  ⟨3206185,3515237⟩,
  ⟨3206134,3515192⟩,
  ⟨3206083,3515147⟩,
  ⟨3206033,3515102⟩,
  ⟨3205982,3515057⟩,
  ⟨3205931,3515011⟩,
  ⟨3205881,3514966⟩,
  ⟨3205830,3514921⟩,
  ⟨3205779,3514876⟩,
  ⟨3205729,3514831⟩,
  ⟨3205678,3514786⟩,
  ⟨3205627,3514741⟩,
  ⟨3205577,3514696⟩,
  ⟨3205526,3514650⟩
]

theorem screenA114500Block11744_11776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11744 screenA114500Boundary11776 screenA114500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11744 screenA114500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11264_11328 : List CellEndpoint := screenA114500Rows11264_11296++screenA114500Rows11296_11328
theorem screenA114500Block11264_11328 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary11328 screenA114500Rows11264_11328 :=
  screenA114500Block11264_11296.append screenA114500Block11296_11328

def screenA114500Rows11328_11392 : List CellEndpoint := screenA114500Rows11328_11360++screenA114500Rows11360_11392
theorem screenA114500Block11328_11392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11328 screenA114500Boundary11392 screenA114500Rows11328_11392 :=
  screenA114500Block11328_11360.append screenA114500Block11360_11392

def screenA114500Rows11264_11392 : List CellEndpoint := screenA114500Rows11264_11328++screenA114500Rows11328_11392
theorem screenA114500Block11264_11392 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary11392 screenA114500Rows11264_11392 :=
  screenA114500Block11264_11328.append screenA114500Block11328_11392

def screenA114500Rows11392_11456 : List CellEndpoint := screenA114500Rows11392_11424++screenA114500Rows11424_11456
theorem screenA114500Block11392_11456 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11392 screenA114500Boundary11456 screenA114500Rows11392_11456 :=
  screenA114500Block11392_11424.append screenA114500Block11424_11456

def screenA114500Rows11456_11520 : List CellEndpoint := screenA114500Rows11456_11488++screenA114500Rows11488_11520
theorem screenA114500Block11456_11520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11456 screenA114500Boundary11520 screenA114500Rows11456_11520 :=
  screenA114500Block11456_11488.append screenA114500Block11488_11520

def screenA114500Rows11392_11520 : List CellEndpoint := screenA114500Rows11392_11456++screenA114500Rows11456_11520
theorem screenA114500Block11392_11520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11392 screenA114500Boundary11520 screenA114500Rows11392_11520 :=
  screenA114500Block11392_11456.append screenA114500Block11456_11520

def screenA114500Rows11264_11520 : List CellEndpoint := screenA114500Rows11264_11392++screenA114500Rows11392_11520
theorem screenA114500Block11264_11520 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary11520 screenA114500Rows11264_11520 :=
  screenA114500Block11264_11392.append screenA114500Block11392_11520

def screenA114500Rows11520_11584 : List CellEndpoint := screenA114500Rows11520_11552++screenA114500Rows11552_11584
theorem screenA114500Block11520_11584 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11520 screenA114500Boundary11584 screenA114500Rows11520_11584 :=
  screenA114500Block11520_11552.append screenA114500Block11552_11584

def screenA114500Rows11584_11648 : List CellEndpoint := screenA114500Rows11584_11616++screenA114500Rows11616_11648
theorem screenA114500Block11584_11648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11584 screenA114500Boundary11648 screenA114500Rows11584_11648 :=
  screenA114500Block11584_11616.append screenA114500Block11616_11648

def screenA114500Rows11520_11648 : List CellEndpoint := screenA114500Rows11520_11584++screenA114500Rows11584_11648
theorem screenA114500Block11520_11648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11520 screenA114500Boundary11648 screenA114500Rows11520_11648 :=
  screenA114500Block11520_11584.append screenA114500Block11584_11648

def screenA114500Rows11648_11712 : List CellEndpoint := screenA114500Rows11648_11680++screenA114500Rows11680_11712
theorem screenA114500Block11648_11712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11648 screenA114500Boundary11712 screenA114500Rows11648_11712 :=
  screenA114500Block11648_11680.append screenA114500Block11680_11712

def screenA114500Rows11712_11776 : List CellEndpoint := screenA114500Rows11712_11744++screenA114500Rows11744_11776
theorem screenA114500Block11712_11776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11712 screenA114500Boundary11776 screenA114500Rows11712_11776 :=
  screenA114500Block11712_11744.append screenA114500Block11744_11776

def screenA114500Rows11648_11776 : List CellEndpoint := screenA114500Rows11648_11712++screenA114500Rows11712_11776
theorem screenA114500Block11648_11776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11648 screenA114500Boundary11776 screenA114500Rows11648_11776 :=
  screenA114500Block11648_11712.append screenA114500Block11712_11776

def screenA114500Rows11520_11776 : List CellEndpoint := screenA114500Rows11520_11648++screenA114500Rows11648_11776
theorem screenA114500Block11520_11776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11520 screenA114500Boundary11776 screenA114500Rows11520_11776 :=
  screenA114500Block11520_11648.append screenA114500Block11648_11776

def screenA114500Rows11264_11776 : List CellEndpoint := screenA114500Rows11264_11520++screenA114500Rows11520_11776
theorem screenA114500Block11264_11776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11264 screenA114500Boundary11776 screenA114500Rows11264_11776 :=
  screenA114500Block11264_11520.append screenA114500Block11520_11776

end V8.RealModel.ScreenGrid
