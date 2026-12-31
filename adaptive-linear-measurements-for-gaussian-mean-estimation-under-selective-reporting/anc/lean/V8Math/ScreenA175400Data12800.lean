import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows12800_12832 : List CellEndpoint := [
  ⟨3286818,3590487⟩,
  ⟨3286772,3590446⟩,
  ⟨3286726,3590406⟩,
  ⟨3286681,3590365⟩,
  ⟨3286635,3590324⟩,
  ⟨3286589,3590283⟩,
  ⟨3286544,3590243⟩,
  ⟨3286498,3590202⟩,
  ⟨3286452,3590161⟩,
  ⟨3286407,3590121⟩,
  ⟨3286361,3590080⟩,
  ⟨3286315,3590039⟩,
  ⟨3286270,3589999⟩,
  ⟨3286224,3589958⟩,
  ⟨3286178,3589917⟩,
  ⟨3286133,3589877⟩,
  ⟨3286087,3589836⟩,
  ⟨3286041,3589795⟩,
  ⟨3285996,3589754⟩,
  ⟨3285950,3589714⟩,
  ⟨3285904,3589673⟩,
  ⟨3285859,3589632⟩,
  ⟨3285813,3589592⟩,
  ⟨3285767,3589551⟩,
  ⟨3285722,3589511⟩,
  ⟨3285676,3589470⟩,
  ⟨3285631,3589429⟩,
  ⟨3285585,3589389⟩,
  ⟨3285539,3589348⟩,
  ⟨3285494,3589307⟩,
  ⟨3285448,3589267⟩,
  ⟨3285402,3589226⟩
]

theorem screenA175400Block12800_12832 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12800 screenA175400Boundary12832 screenA175400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12800 screenA175400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12832_12864 : List CellEndpoint := [
  ⟨3285357,3589185⟩,
  ⟨3285311,3589145⟩,
  ⟨3285266,3589104⟩,
  ⟨3285220,3589063⟩,
  ⟨3285174,3589023⟩,
  ⟨3285129,3588982⟩,
  ⟨3285083,3588942⟩,
  ⟨3285038,3588901⟩,
  ⟨3284992,3588860⟩,
  ⟨3284946,3588820⟩,
  ⟨3284901,3588779⟩,
  ⟨3284855,3588739⟩,
  ⟨3284810,3588698⟩,
  ⟨3284764,3588657⟩,
  ⟨3284719,3588617⟩,
  ⟨3284673,3588576⟩,
  ⟨3284627,3588536⟩,
  ⟨3284582,3588495⟩,
  ⟨3284536,3588454⟩,
  ⟨3284491,3588414⟩,
  ⟨3284445,3588373⟩,
  ⟨3284400,3588333⟩,
  ⟨3284354,3588292⟩,
  ⟨3284308,3588251⟩,
  ⟨3284263,3588211⟩,
  ⟨3284217,3588170⟩,
  ⟨3284172,3588130⟩,
  ⟨3284126,3588089⟩,
  ⟨3284081,3588049⟩,
  ⟨3284035,3588008⟩,
  ⟨3283990,3587968⟩,
  ⟨3283944,3587927⟩
]

theorem screenA175400Block12832_12864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12832 screenA175400Boundary12864 screenA175400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12832 screenA175400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12864_12896 : List CellEndpoint := [
  ⟨3283899,3587886⟩,
  ⟨3283853,3587846⟩,
  ⟨3283807,3587805⟩,
  ⟨3283762,3587765⟩,
  ⟨3283716,3587724⟩,
  ⟨3283671,3587684⟩,
  ⟨3283625,3587643⟩,
  ⟨3283580,3587603⟩,
  ⟨3283534,3587562⟩,
  ⟨3283489,3587522⟩,
  ⟨3283443,3587481⟩,
  ⟨3283398,3587441⟩,
  ⟨3283352,3587400⟩,
  ⟨3283307,3587360⟩,
  ⟨3283261,3587319⟩,
  ⟨3283216,3587279⟩,
  ⟨3283170,3587238⟩,
  ⟨3283125,3587198⟩,
  ⟨3283079,3587157⟩,
  ⟨3283034,3587117⟩,
  ⟨3282988,3587076⟩,
  ⟨3282943,3587036⟩,
  ⟨3282897,3586995⟩,
  ⟨3282852,3586955⟩,
  ⟨3282807,3586914⟩,
  ⟨3282761,3586874⟩,
  ⟨3282716,3586833⟩,
  ⟨3282670,3586793⟩,
  ⟨3282625,3586752⟩,
  ⟨3282579,3586712⟩,
  ⟨3282534,3586671⟩,
  ⟨3282488,3586631⟩
]

theorem screenA175400Block12864_12896 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12864 screenA175400Boundary12896 screenA175400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12864 screenA175400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12896_12928 : List CellEndpoint := [
  ⟨3282443,3586590⟩,
  ⟨3282397,3586550⟩,
  ⟨3282352,3586509⟩,
  ⟨3282306,3586469⟩,
  ⟨3282261,3586428⟩,
  ⟨3282216,3586388⟩,
  ⟨3282170,3586348⟩,
  ⟨3282125,3586307⟩,
  ⟨3282079,3586267⟩,
  ⟨3282034,3586226⟩,
  ⟨3281988,3586186⟩,
  ⟨3281943,3586145⟩,
  ⟨3281898,3586105⟩,
  ⟨3281852,3586065⟩,
  ⟨3281807,3586024⟩,
  ⟨3281761,3585984⟩,
  ⟨3281716,3585943⟩,
  ⟨3281671,3585903⟩,
  ⟨3281625,3585862⟩,
  ⟨3281580,3585822⟩,
  ⟨3281534,3585782⟩,
  ⟨3281489,3585741⟩,
  ⟨3281444,3585701⟩,
  ⟨3281398,3585660⟩,
  ⟨3281353,3585620⟩,
  ⟨3281308,3585580⟩,
  ⟨3281262,3585539⟩,
  ⟨3281217,3585499⟩,
  ⟨3281171,3585459⟩,
  ⟨3281126,3585418⟩,
  ⟨3281081,3585378⟩,
  ⟨3281035,3585337⟩
]

theorem screenA175400Block12896_12928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12896 screenA175400Boundary12928 screenA175400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12896 screenA175400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12928_12960 : List CellEndpoint := [
  ⟨3280990,3585297⟩,
  ⟨3280945,3585257⟩,
  ⟨3280899,3585216⟩,
  ⟨3280854,3585176⟩,
  ⟨3280809,3585136⟩,
  ⟨3280763,3585095⟩,
  ⟨3280718,3585055⟩,
  ⟨3280673,3585014⟩,
  ⟨3280627,3584974⟩,
  ⟨3280582,3584934⟩,
  ⟨3280537,3584893⟩,
  ⟨3280491,3584853⟩,
  ⟨3280446,3584813⟩,
  ⟨3280401,3584772⟩,
  ⟨3280355,3584732⟩,
  ⟨3280310,3584692⟩,
  ⟨3280265,3584651⟩,
  ⟨3280219,3584611⟩,
  ⟨3280174,3584571⟩,
  ⟨3280129,3584530⟩,
  ⟨3280083,3584490⟩,
  ⟨3280038,3584450⟩,
  ⟨3279993,3584409⟩,
  ⟨3279947,3584369⟩,
  ⟨3279902,3584329⟩,
  ⟨3279857,3584289⟩,
  ⟨3279812,3584248⟩,
  ⟨3279766,3584208⟩,
  ⟨3279721,3584168⟩,
  ⟨3279676,3584127⟩,
  ⟨3279630,3584087⟩,
  ⟨3279585,3584047⟩
]

theorem screenA175400Block12928_12960 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12928 screenA175400Boundary12960 screenA175400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12928 screenA175400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12960_12992 : List CellEndpoint := [
  ⟨3279540,3584006⟩,
  ⟨3279495,3583966⟩,
  ⟨3279449,3583926⟩,
  ⟨3279404,3583886⟩,
  ⟨3279359,3583845⟩,
  ⟨3279314,3583805⟩,
  ⟨3279268,3583765⟩,
  ⟨3279223,3583725⟩,
  ⟨3279178,3583684⟩,
  ⟨3279133,3583644⟩,
  ⟨3279087,3583604⟩,
  ⟨3279042,3583564⟩,
  ⟨3278997,3583523⟩,
  ⟨3278952,3583483⟩,
  ⟨3278906,3583443⟩,
  ⟨3278861,3583403⟩,
  ⟨3278816,3583362⟩,
  ⟨3278771,3583322⟩,
  ⟨3278725,3583282⟩,
  ⟨3278680,3583242⟩,
  ⟨3278635,3583201⟩,
  ⟨3278590,3583161⟩,
  ⟨3278545,3583121⟩,
  ⟨3278499,3583081⟩,
  ⟨3278454,3583040⟩,
  ⟨3278409,3583000⟩,
  ⟨3278364,3582960⟩,
  ⟨3278319,3582920⟩,
  ⟨3278273,3582880⟩,
  ⟨3278228,3582839⟩,
  ⟨3278183,3582799⟩,
  ⟨3278138,3582759⟩
]

theorem screenA175400Block12960_12992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12960 screenA175400Boundary12992 screenA175400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12960 screenA175400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12992_13024 : List CellEndpoint := [
  ⟨3278093,3582719⟩,
  ⟨3278047,3582679⟩,
  ⟨3278002,3582638⟩,
  ⟨3277957,3582598⟩,
  ⟨3277912,3582558⟩,
  ⟨3277867,3582518⟩,
  ⟨3277821,3582478⟩,
  ⟨3277776,3582437⟩,
  ⟨3277731,3582397⟩,
  ⟨3277686,3582357⟩,
  ⟨3277641,3582317⟩,
  ⟨3277596,3582277⟩,
  ⟨3277550,3582237⟩,
  ⟨3277505,3582196⟩,
  ⟨3277460,3582156⟩,
  ⟨3277415,3582116⟩,
  ⟨3277370,3582076⟩,
  ⟨3277325,3582036⟩,
  ⟨3277279,3581996⟩,
  ⟨3277234,3581955⟩,
  ⟨3277189,3581915⟩,
  ⟨3277144,3581875⟩,
  ⟨3277099,3581835⟩,
  ⟨3277054,3581795⟩,
  ⟨3277009,3581755⟩,
  ⟨3276964,3581715⟩,
  ⟨3276918,3581674⟩,
  ⟨3276873,3581634⟩,
  ⟨3276828,3581594⟩,
  ⟨3276783,3581554⟩,
  ⟨3276738,3581514⟩,
  ⟨3276693,3581474⟩
]

theorem screenA175400Block12992_13024 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12992 screenA175400Boundary13024 screenA175400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 12992 screenA175400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13024_13056 : List CellEndpoint := [
  ⟨3276648,3581434⟩,
  ⟨3276603,3581394⟩,
  ⟨3276557,3581354⟩,
  ⟨3276512,3581313⟩,
  ⟨3276467,3581273⟩,
  ⟨3276422,3581233⟩,
  ⟨3276377,3581193⟩,
  ⟨3276332,3581153⟩,
  ⟨3276287,3581113⟩,
  ⟨3276242,3581073⟩,
  ⟨3276197,3581033⟩,
  ⟨3276152,3580993⟩,
  ⟨3276107,3580953⟩,
  ⟨3276062,3580913⟩,
  ⟨3276016,3580872⟩,
  ⟨3275971,3580832⟩,
  ⟨3275926,3580792⟩,
  ⟨3275881,3580752⟩,
  ⟨3275836,3580712⟩,
  ⟨3275791,3580672⟩,
  ⟨3275746,3580632⟩,
  ⟨3275701,3580592⟩,
  ⟨3275656,3580552⟩,
  ⟨3275611,3580512⟩,
  ⟨3275566,3580472⟩,
  ⟨3275521,3580432⟩,
  ⟨3275476,3580392⟩,
  ⟨3275431,3580352⟩,
  ⟨3275386,3580312⟩,
  ⟨3275341,3580272⟩,
  ⟨3275296,3580232⟩,
  ⟨3275251,3580192⟩
]

theorem screenA175400Block13024_13056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13024 screenA175400Boundary13056 screenA175400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13024 screenA175400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13056_13088 : List CellEndpoint := [
  ⟨3275206,3580152⟩,
  ⟨3275161,3580111⟩,
  ⟨3275116,3580071⟩,
  ⟨3275070,3580031⟩,
  ⟨3275025,3579991⟩,
  ⟨3274980,3579951⟩,
  ⟨3274935,3579911⟩,
  ⟨3274890,3579871⟩,
  ⟨3274845,3579831⟩,
  ⟨3274800,3579791⟩,
  ⟨3274755,3579751⟩,
  ⟨3274710,3579711⟩,
  ⟨3274665,3579671⟩,
  ⟨3274620,3579631⟩,
  ⟨3274575,3579591⟩,
  ⟨3274530,3579551⟩,
  ⟨3274486,3579511⟩,
  ⟨3274441,3579471⟩,
  ⟨3274396,3579431⟩,
  ⟨3274351,3579391⟩,
  ⟨3274306,3579351⟩,
  ⟨3274261,3579312⟩,
  ⟨3274216,3579272⟩,
  ⟨3274171,3579232⟩,
  ⟨3274126,3579192⟩,
  ⟨3274081,3579152⟩,
  ⟨3274036,3579112⟩,
  ⟨3273991,3579072⟩,
  ⟨3273946,3579032⟩,
  ⟨3273901,3578992⟩,
  ⟨3273856,3578952⟩,
  ⟨3273811,3578912⟩
]

theorem screenA175400Block13056_13088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13056 screenA175400Boundary13088 screenA175400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13056 screenA175400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13088_13120 : List CellEndpoint := [
  ⟨3273766,3578872⟩,
  ⟨3273721,3578832⟩,
  ⟨3273676,3578792⟩,
  ⟨3273631,3578752⟩,
  ⟨3273586,3578712⟩,
  ⟨3273541,3578672⟩,
  ⟨3273497,3578632⟩,
  ⟨3273452,3578592⟩,
  ⟨3273407,3578553⟩,
  ⟨3273362,3578513⟩,
  ⟨3273317,3578473⟩,
  ⟨3273272,3578433⟩,
  ⟨3273227,3578393⟩,
  ⟨3273182,3578353⟩,
  ⟨3273137,3578313⟩,
  ⟨3273092,3578273⟩,
  ⟨3273047,3578233⟩,
  ⟨3273003,3578193⟩,
  ⟨3272958,3578153⟩,
  ⟨3272913,3578114⟩,
  ⟨3272868,3578074⟩,
  ⟨3272823,3578034⟩,
  ⟨3272778,3577994⟩,
  ⟨3272733,3577954⟩,
  ⟨3272688,3577914⟩,
  ⟨3272643,3577874⟩,
  ⟨3272599,3577834⟩,
  ⟨3272554,3577795⟩,
  ⟨3272509,3577755⟩,
  ⟨3272464,3577715⟩,
  ⟨3272419,3577675⟩,
  ⟨3272374,3577635⟩
]

theorem screenA175400Block13088_13120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13088 screenA175400Boundary13120 screenA175400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13088 screenA175400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13120_13152 : List CellEndpoint := [
  ⟨3272329,3577595⟩,
  ⟨3272285,3577555⟩,
  ⟨3272240,3577516⟩,
  ⟨3272195,3577476⟩,
  ⟨3272150,3577436⟩,
  ⟨3272105,3577396⟩,
  ⟨3272060,3577356⟩,
  ⟨3272015,3577316⟩,
  ⟨3271971,3577276⟩,
  ⟨3271926,3577237⟩,
  ⟨3271881,3577197⟩,
  ⟨3271836,3577157⟩,
  ⟨3271791,3577117⟩,
  ⟨3271746,3577077⟩,
  ⟨3271702,3577037⟩,
  ⟨3271657,3576998⟩,
  ⟨3271612,3576958⟩,
  ⟨3271567,3576918⟩,
  ⟨3271522,3576878⟩,
  ⟨3271478,3576838⟩,
  ⟨3271433,3576799⟩,
  ⟨3271388,3576759⟩,
  ⟨3271343,3576719⟩,
  ⟨3271298,3576679⟩,
  ⟨3271253,3576639⟩,
  ⟨3271209,3576600⟩,
  ⟨3271164,3576560⟩,
  ⟨3271119,3576520⟩,
  ⟨3271074,3576480⟩,
  ⟨3271030,3576440⟩,
  ⟨3270985,3576401⟩,
  ⟨3270940,3576361⟩
]

theorem screenA175400Block13120_13152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13120 screenA175400Boundary13152 screenA175400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13120 screenA175400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13152_13184 : List CellEndpoint := [
  ⟨3270895,3576321⟩,
  ⟨3270850,3576281⟩,
  ⟨3270806,3576242⟩,
  ⟨3270761,3576202⟩,
  ⟨3270716,3576162⟩,
  ⟨3270671,3576122⟩,
  ⟨3270627,3576083⟩,
  ⟨3270582,3576043⟩,
  ⟨3270537,3576003⟩,
  ⟨3270492,3575963⟩,
  ⟨3270448,3575924⟩,
  ⟨3270403,3575884⟩,
  ⟨3270358,3575844⟩,
  ⟨3270313,3575804⟩,
  ⟨3270269,3575765⟩,
  ⟨3270224,3575725⟩,
  ⟨3270179,3575685⟩,
  ⟨3270134,3575645⟩,
  ⟨3270090,3575606⟩,
  ⟨3270045,3575566⟩,
  ⟨3270000,3575526⟩,
  ⟨3269955,3575486⟩,
  ⟨3269911,3575447⟩,
  ⟨3269866,3575407⟩,
  ⟨3269821,3575367⟩,
  ⟨3269777,3575328⟩,
  ⟨3269732,3575288⟩,
  ⟨3269687,3575248⟩,
  ⟨3269642,3575209⟩,
  ⟨3269598,3575169⟩,
  ⟨3269553,3575129⟩,
  ⟨3269508,3575089⟩
]

theorem screenA175400Block13152_13184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13152 screenA175400Boundary13184 screenA175400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13152 screenA175400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13184_13216 : List CellEndpoint := [
  ⟨3269464,3575050⟩,
  ⟨3269419,3575010⟩,
  ⟨3269374,3574970⟩,
  ⟨3269330,3574931⟩,
  ⟨3269285,3574891⟩,
  ⟨3269240,3574851⟩,
  ⟨3269195,3574812⟩,
  ⟨3269151,3574772⟩,
  ⟨3269106,3574732⟩,
  ⟨3269061,3574693⟩,
  ⟨3269017,3574653⟩,
  ⟨3268972,3574613⟩,
  ⟨3268927,3574574⟩,
  ⟨3268883,3574534⟩,
  ⟨3268838,3574494⟩,
  ⟨3268793,3574455⟩,
  ⟨3268749,3574415⟩,
  ⟨3268704,3574375⟩,
  ⟨3268660,3574336⟩,
  ⟨3268615,3574296⟩,
  ⟨3268570,3574257⟩,
  ⟨3268526,3574217⟩,
  ⟨3268481,3574177⟩,
  ⟨3268436,3574138⟩,
  ⟨3268392,3574098⟩,
  ⟨3268347,3574058⟩,
  ⟨3268302,3574019⟩,
  ⟨3268258,3573979⟩,
  ⟨3268213,3573940⟩,
  ⟨3268169,3573900⟩,
  ⟨3268124,3573860⟩,
  ⟨3268079,3573821⟩
]

theorem screenA175400Block13184_13216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13184 screenA175400Boundary13216 screenA175400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13184 screenA175400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13216_13248 : List CellEndpoint := [
  ⟨3268035,3573781⟩,
  ⟨3267990,3573741⟩,
  ⟨3267946,3573702⟩,
  ⟨3267901,3573662⟩,
  ⟨3267856,3573623⟩,
  ⟨3267812,3573583⟩,
  ⟨3267767,3573543⟩,
  ⟨3267723,3573504⟩,
  ⟨3267678,3573464⟩,
  ⟨3267633,3573425⟩,
  ⟨3267589,3573385⟩,
  ⟨3267544,3573346⟩,
  ⟨3267500,3573306⟩,
  ⟨3267455,3573266⟩,
  ⟨3267410,3573227⟩,
  ⟨3267366,3573187⟩,
  ⟨3267321,3573148⟩,
  ⟨3267277,3573108⟩,
  ⟨3267232,3573069⟩,
  ⟨3267188,3573029⟩,
  ⟨3267143,3572989⟩,
  ⟨3267098,3572950⟩,
  ⟨3267054,3572910⟩,
  ⟨3267009,3572871⟩,
  ⟨3266965,3572831⟩,
  ⟨3266920,3572792⟩,
  ⟨3266876,3572752⟩,
  ⟨3266831,3572713⟩,
  ⟨3266787,3572673⟩,
  ⟨3266742,3572634⟩,
  ⟨3266698,3572594⟩,
  ⟨3266653,3572555⟩
]

theorem screenA175400Block13216_13248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13216 screenA175400Boundary13248 screenA175400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13216 screenA175400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13248_13280 : List CellEndpoint := [
  ⟨3266608,3572515⟩,
  ⟨3266564,3572476⟩,
  ⟨3266519,3572436⟩,
  ⟨3266475,3572396⟩,
  ⟨3266430,3572357⟩,
  ⟨3266386,3572317⟩,
  ⟨3266341,3572278⟩,
  ⟨3266297,3572238⟩,
  ⟨3266252,3572199⟩,
  ⟨3266208,3572159⟩,
  ⟨3266163,3572120⟩,
  ⟨3266119,3572080⟩,
  ⟨3266074,3572041⟩,
  ⟨3266030,3572001⟩,
  ⟨3265985,3571962⟩,
  ⟨3265941,3571923⟩,
  ⟨3265896,3571883⟩,
  ⟨3265852,3571844⟩,
  ⟨3265807,3571804⟩,
  ⟨3265763,3571765⟩,
  ⟨3265718,3571725⟩,
  ⟨3265674,3571686⟩,
  ⟨3265629,3571646⟩,
  ⟨3265585,3571607⟩,
  ⟨3265540,3571567⟩,
  ⟨3265496,3571528⟩,
  ⟨3265451,3571488⟩,
  ⟨3265407,3571449⟩,
  ⟨3265362,3571409⟩,
  ⟨3265318,3571370⟩,
  ⟨3265274,3571331⟩,
  ⟨3265229,3571291⟩
]

theorem screenA175400Block13248_13280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13248 screenA175400Boundary13280 screenA175400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13248 screenA175400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13280_13312 : List CellEndpoint := [
  ⟨3265185,3571252⟩,
  ⟨3265140,3571212⟩,
  ⟨3265096,3571173⟩,
  ⟨3265051,3571133⟩,
  ⟨3265007,3571094⟩,
  ⟨3264962,3571055⟩,
  ⟨3264918,3571015⟩,
  ⟨3264873,3570976⟩,
  ⟨3264829,3570936⟩,
  ⟨3264785,3570897⟩,
  ⟨3264740,3570857⟩,
  ⟨3264696,3570818⟩,
  ⟨3264651,3570779⟩,
  ⟨3264607,3570739⟩,
  ⟨3264562,3570700⟩,
  ⟨3264518,3570660⟩,
  ⟨3264474,3570621⟩,
  ⟨3264429,3570582⟩,
  ⟨3264385,3570542⟩,
  ⟨3264340,3570503⟩,
  ⟨3264296,3570463⟩,
  ⟨3264252,3570424⟩,
  ⟨3264207,3570385⟩,
  ⟨3264163,3570345⟩,
  ⟨3264118,3570306⟩,
  ⟨3264074,3570267⟩,
  ⟨3264030,3570227⟩,
  ⟨3263985,3570188⟩,
  ⟨3263941,3570148⟩,
  ⟨3263896,3570109⟩,
  ⟨3263852,3570070⟩,
  ⟨3263808,3570030⟩
]

theorem screenA175400Block13280_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13280 screenA175400Boundary13312 screenA175400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13280 screenA175400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows12800_12864 : List CellEndpoint := screenA175400Rows12800_12832++screenA175400Rows12832_12864
theorem screenA175400Block12800_12864 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12800 screenA175400Boundary12864 screenA175400Rows12800_12864 :=
  screenA175400Block12800_12832.append screenA175400Block12832_12864

def screenA175400Rows12864_12928 : List CellEndpoint := screenA175400Rows12864_12896++screenA175400Rows12896_12928
theorem screenA175400Block12864_12928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12864 screenA175400Boundary12928 screenA175400Rows12864_12928 :=
  screenA175400Block12864_12896.append screenA175400Block12896_12928

def screenA175400Rows12800_12928 : List CellEndpoint := screenA175400Rows12800_12864++screenA175400Rows12864_12928
theorem screenA175400Block12800_12928 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12800 screenA175400Boundary12928 screenA175400Rows12800_12928 :=
  screenA175400Block12800_12864.append screenA175400Block12864_12928

def screenA175400Rows12928_12992 : List CellEndpoint := screenA175400Rows12928_12960++screenA175400Rows12960_12992
theorem screenA175400Block12928_12992 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12928 screenA175400Boundary12992 screenA175400Rows12928_12992 :=
  screenA175400Block12928_12960.append screenA175400Block12960_12992

def screenA175400Rows12992_13056 : List CellEndpoint := screenA175400Rows12992_13024++screenA175400Rows13024_13056
theorem screenA175400Block12992_13056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12992 screenA175400Boundary13056 screenA175400Rows12992_13056 :=
  screenA175400Block12992_13024.append screenA175400Block13024_13056

def screenA175400Rows12928_13056 : List CellEndpoint := screenA175400Rows12928_12992++screenA175400Rows12992_13056
theorem screenA175400Block12928_13056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12928 screenA175400Boundary13056 screenA175400Rows12928_13056 :=
  screenA175400Block12928_12992.append screenA175400Block12992_13056

def screenA175400Rows12800_13056 : List CellEndpoint := screenA175400Rows12800_12928++screenA175400Rows12928_13056
theorem screenA175400Block12800_13056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12800 screenA175400Boundary13056 screenA175400Rows12800_13056 :=
  screenA175400Block12800_12928.append screenA175400Block12928_13056

def screenA175400Rows13056_13120 : List CellEndpoint := screenA175400Rows13056_13088++screenA175400Rows13088_13120
theorem screenA175400Block13056_13120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13056 screenA175400Boundary13120 screenA175400Rows13056_13120 :=
  screenA175400Block13056_13088.append screenA175400Block13088_13120

def screenA175400Rows13120_13184 : List CellEndpoint := screenA175400Rows13120_13152++screenA175400Rows13152_13184
theorem screenA175400Block13120_13184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13120 screenA175400Boundary13184 screenA175400Rows13120_13184 :=
  screenA175400Block13120_13152.append screenA175400Block13152_13184

def screenA175400Rows13056_13184 : List CellEndpoint := screenA175400Rows13056_13120++screenA175400Rows13120_13184
theorem screenA175400Block13056_13184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13056 screenA175400Boundary13184 screenA175400Rows13056_13184 :=
  screenA175400Block13056_13120.append screenA175400Block13120_13184

def screenA175400Rows13184_13248 : List CellEndpoint := screenA175400Rows13184_13216++screenA175400Rows13216_13248
theorem screenA175400Block13184_13248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13184 screenA175400Boundary13248 screenA175400Rows13184_13248 :=
  screenA175400Block13184_13216.append screenA175400Block13216_13248

def screenA175400Rows13248_13312 : List CellEndpoint := screenA175400Rows13248_13280++screenA175400Rows13280_13312
theorem screenA175400Block13248_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13248 screenA175400Boundary13312 screenA175400Rows13248_13312 :=
  screenA175400Block13248_13280.append screenA175400Block13280_13312

def screenA175400Rows13184_13312 : List CellEndpoint := screenA175400Rows13184_13248++screenA175400Rows13248_13312
theorem screenA175400Block13184_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13184 screenA175400Boundary13312 screenA175400Rows13184_13312 :=
  screenA175400Block13184_13248.append screenA175400Block13248_13312

def screenA175400Rows13056_13312 : List CellEndpoint := screenA175400Rows13056_13184++screenA175400Rows13184_13312
theorem screenA175400Block13056_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13056 screenA175400Boundary13312 screenA175400Rows13056_13312 :=
  screenA175400Block13056_13184.append screenA175400Block13184_13312

def screenA175400Rows12800_13312 : List CellEndpoint := screenA175400Rows12800_13056++screenA175400Rows13056_13312
theorem screenA175400Block12800_13312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary12800 screenA175400Boundary13312 screenA175400Rows12800_13312 :=
  screenA175400Block12800_13056.append screenA175400Block13056_13312

end V8.RealModel.ScreenGrid
