import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows15872_15904 : List CellEndpoint := [
  ⟨3195287,3512161⟩,
  ⟨3195248,3512128⟩,
  ⟨3195210,3512094⟩,
  ⟨3195171,3512061⟩,
  ⟨3195132,3512027⟩,
  ⟨3195094,3511994⟩,
  ⟨3195055,3511960⟩,
  ⟨3195016,3511927⟩,
  ⟨3194978,3511893⟩,
  ⟨3194939,3511860⟩,
  ⟨3194900,3511826⟩,
  ⟨3194862,3511793⟩,
  ⟨3194823,3511760⟩,
  ⟨3194784,3511726⟩,
  ⟨3194746,3511693⟩,
  ⟨3194707,3511659⟩,
  ⟨3194668,3511626⟩,
  ⟨3194630,3511592⟩,
  ⟨3194591,3511559⟩,
  ⟨3194552,3511525⟩,
  ⟨3194514,3511492⟩,
  ⟨3194475,3511458⟩,
  ⟨3194437,3511425⟩,
  ⟨3194398,3511392⟩,
  ⟨3194359,3511358⟩,
  ⟨3194321,3511325⟩,
  ⟨3194282,3511291⟩,
  ⟨3194243,3511258⟩,
  ⟨3194205,3511224⟩,
  ⟨3194166,3511191⟩,
  ⟨3194127,3511157⟩,
  ⟨3194089,3511124⟩
]

theorem screenA198400Block15872_15904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15872 screenA198400Boundary15904 screenA198400Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15872 screenA198400Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15904_15936 : List CellEndpoint := [
  ⟨3194050,3511091⟩,
  ⟨3194012,3511057⟩,
  ⟨3193973,3511024⟩,
  ⟨3193934,3510990⟩,
  ⟨3193896,3510957⟩,
  ⟨3193857,3510923⟩,
  ⟨3193819,3510890⟩,
  ⟨3193780,3510857⟩,
  ⟨3193741,3510823⟩,
  ⟨3193703,3510790⟩,
  ⟨3193664,3510756⟩,
  ⟨3193626,3510723⟩,
  ⟨3193587,3510690⟩,
  ⟨3193548,3510656⟩,
  ⟨3193510,3510623⟩,
  ⟨3193471,3510589⟩,
  ⟨3193433,3510556⟩,
  ⟨3193394,3510523⟩,
  ⟨3193355,3510489⟩,
  ⟨3193317,3510456⟩,
  ⟨3193278,3510422⟩,
  ⟨3193240,3510389⟩,
  ⟨3193201,3510356⟩,
  ⟨3193162,3510322⟩,
  ⟨3193124,3510289⟩,
  ⟨3193085,3510255⟩,
  ⟨3193047,3510222⟩,
  ⟨3193008,3510189⟩,
  ⟨3192970,3510155⟩,
  ⟨3192931,3510122⟩,
  ⟨3192892,3510089⟩,
  ⟨3192854,3510055⟩
]

theorem screenA198400Block15904_15936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15904 screenA198400Boundary15936 screenA198400Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15904 screenA198400Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15936_15968 : List CellEndpoint := [
  ⟨3192815,3510022⟩,
  ⟨3192777,3509988⟩,
  ⟨3192738,3509955⟩,
  ⟨3192700,3509922⟩,
  ⟨3192661,3509888⟩,
  ⟨3192623,3509855⟩,
  ⟨3192584,3509822⟩,
  ⟨3192545,3509788⟩,
  ⟨3192507,3509755⟩,
  ⟨3192468,3509722⟩,
  ⟨3192430,3509688⟩,
  ⟨3192391,3509655⟩,
  ⟨3192353,3509621⟩,
  ⟨3192314,3509588⟩,
  ⟨3192276,3509555⟩,
  ⟨3192237,3509521⟩,
  ⟨3192199,3509488⟩,
  ⟨3192160,3509455⟩,
  ⟨3192122,3509421⟩,
  ⟨3192083,3509388⟩,
  ⟨3192045,3509355⟩,
  ⟨3192006,3509321⟩,
  ⟨3191967,3509288⟩,
  ⟨3191929,3509255⟩,
  ⟨3191890,3509221⟩,
  ⟨3191852,3509188⟩,
  ⟨3191813,3509155⟩,
  ⟨3191775,3509121⟩,
  ⟨3191736,3509088⟩,
  ⟨3191698,3509055⟩,
  ⟨3191659,3509022⟩,
  ⟨3191621,3508988⟩
]

theorem screenA198400Block15936_15968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15936 screenA198400Boundary15968 screenA198400Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15936 screenA198400Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15968_16000 : List CellEndpoint := [
  ⟨3191582,3508955⟩,
  ⟨3191544,3508922⟩,
  ⟨3191505,3508888⟩,
  ⟨3191467,3508855⟩,
  ⟨3191428,3508822⟩,
  ⟨3191390,3508788⟩,
  ⟨3191351,3508755⟩,
  ⟨3191313,3508722⟩,
  ⟨3191274,3508688⟩,
  ⟨3191236,3508655⟩,
  ⟨3191197,3508622⟩,
  ⟨3191159,3508589⟩,
  ⟨3191120,3508555⟩,
  ⟨3191082,3508522⟩,
  ⟨3191044,3508489⟩,
  ⟨3191005,3508455⟩,
  ⟨3190967,3508422⟩,
  ⟨3190928,3508389⟩,
  ⟨3190890,3508356⟩,
  ⟨3190851,3508322⟩,
  ⟨3190813,3508289⟩,
  ⟨3190774,3508256⟩,
  ⟨3190736,3508222⟩,
  ⟨3190697,3508189⟩,
  ⟨3190659,3508156⟩,
  ⟨3190620,3508123⟩,
  ⟨3190582,3508089⟩,
  ⟨3190543,3508056⟩,
  ⟨3190505,3508023⟩,
  ⟨3190466,3507990⟩,
  ⟨3190428,3507956⟩,
  ⟨3190390,3507923⟩
]

theorem screenA198400Block15968_16000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15968 screenA198400Boundary16000 screenA198400Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 15968 screenA198400Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16000_16032 : List CellEndpoint := [
  ⟨3190351,3507890⟩,
  ⟨3190313,3507857⟩,
  ⟨3190274,3507823⟩,
  ⟨3190236,3507790⟩,
  ⟨3190197,3507757⟩,
  ⟨3190159,3507724⟩,
  ⟨3190120,3507690⟩,
  ⟨3190082,3507657⟩,
  ⟨3190044,3507624⟩,
  ⟨3190005,3507591⟩,
  ⟨3189967,3507557⟩,
  ⟨3189928,3507524⟩,
  ⟨3189890,3507491⟩,
  ⟨3189851,3507458⟩,
  ⟨3189813,3507424⟩,
  ⟨3189775,3507391⟩,
  ⟨3189736,3507358⟩,
  ⟨3189698,3507325⟩,
  ⟨3189659,3507292⟩,
  ⟨3189621,3507258⟩,
  ⟨3189582,3507225⟩,
  ⟨3189544,3507192⟩,
  ⟨3189506,3507159⟩,
  ⟨3189467,3507125⟩,
  ⟨3189429,3507092⟩,
  ⟨3189390,3507059⟩,
  ⟨3189352,3507026⟩,
  ⟨3189314,3506993⟩,
  ⟨3189275,3506959⟩,
  ⟨3189237,3506926⟩,
  ⟨3189198,3506893⟩,
  ⟨3189160,3506860⟩
]

theorem screenA198400Block16000_16032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16000 screenA198400Boundary16032 screenA198400Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16000 screenA198400Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16032_16064 : List CellEndpoint := [
  ⟨3189122,3506827⟩,
  ⟨3189083,3506793⟩,
  ⟨3189045,3506760⟩,
  ⟨3189006,3506727⟩,
  ⟨3188968,3506694⟩,
  ⟨3188930,3506661⟩,
  ⟨3188891,3506627⟩,
  ⟨3188853,3506594⟩,
  ⟨3188815,3506561⟩,
  ⟨3188776,3506528⟩,
  ⟨3188738,3506495⟩,
  ⟨3188699,3506461⟩,
  ⟨3188661,3506428⟩,
  ⟨3188623,3506395⟩,
  ⟨3188584,3506362⟩,
  ⟨3188546,3506329⟩,
  ⟨3188508,3506296⟩,
  ⟨3188469,3506262⟩,
  ⟨3188431,3506229⟩,
  ⟨3188393,3506196⟩,
  ⟨3188354,3506163⟩,
  ⟨3188316,3506130⟩,
  ⟨3188277,3506097⟩,
  ⟨3188239,3506063⟩,
  ⟨3188201,3506030⟩,
  ⟨3188162,3505997⟩,
  ⟨3188124,3505964⟩,
  ⟨3188086,3505931⟩,
  ⟨3188047,3505898⟩,
  ⟨3188009,3505865⟩,
  ⟨3187971,3505831⟩,
  ⟨3187932,3505798⟩
]

theorem screenA198400Block16032_16064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16032 screenA198400Boundary16064 screenA198400Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16032 screenA198400Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16064_16096 : List CellEndpoint := [
  ⟨3187894,3505765⟩,
  ⟨3187856,3505732⟩,
  ⟨3187817,3505699⟩,
  ⟨3187779,3505666⟩,
  ⟨3187741,3505633⟩,
  ⟨3187702,3505599⟩,
  ⟨3187664,3505566⟩,
  ⟨3187626,3505533⟩,
  ⟨3187587,3505500⟩,
  ⟨3187549,3505467⟩,
  ⟨3187511,3505434⟩,
  ⟨3187472,3505401⟩,
  ⟨3187434,3505368⟩,
  ⟨3187396,3505334⟩,
  ⟨3187357,3505301⟩,
  ⟨3187319,3505268⟩,
  ⟨3187281,3505235⟩,
  ⟨3187243,3505202⟩,
  ⟨3187204,3505169⟩,
  ⟨3187166,3505136⟩,
  ⟨3187128,3505103⟩,
  ⟨3187089,3505070⟩,
  ⟨3187051,3505037⟩,
  ⟨3187013,3505003⟩,
  ⟨3186974,3504970⟩,
  ⟨3186936,3504937⟩,
  ⟨3186898,3504904⟩,
  ⟨3186860,3504871⟩,
  ⟨3186821,3504838⟩,
  ⟨3186783,3504805⟩,
  ⟨3186745,3504772⟩,
  ⟨3186706,3504739⟩
]

theorem screenA198400Block16064_16096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16064 screenA198400Boundary16096 screenA198400Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16064 screenA198400Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16096_16128 : List CellEndpoint := [
  ⟨3186668,3504706⟩,
  ⟨3186630,3504673⟩,
  ⟨3186592,3504639⟩,
  ⟨3186553,3504606⟩,
  ⟨3186515,3504573⟩,
  ⟨3186477,3504540⟩,
  ⟨3186438,3504507⟩,
  ⟨3186400,3504474⟩,
  ⟨3186362,3504441⟩,
  ⟨3186324,3504408⟩,
  ⟨3186285,3504375⟩,
  ⟨3186247,3504342⟩,
  ⟨3186209,3504309⟩,
  ⟨3186171,3504276⟩,
  ⟨3186132,3504243⟩,
  ⟨3186094,3504210⟩,
  ⟨3186056,3504176⟩,
  ⟨3186018,3504143⟩,
  ⟨3185979,3504110⟩,
  ⟨3185941,3504077⟩,
  ⟨3185903,3504044⟩,
  ⟨3185865,3504011⟩,
  ⟨3185826,3503978⟩,
  ⟨3185788,3503945⟩,
  ⟨3185750,3503912⟩,
  ⟨3185712,3503879⟩,
  ⟨3185673,3503846⟩,
  ⟨3185635,3503813⟩,
  ⟨3185597,3503780⟩,
  ⟨3185559,3503747⟩,
  ⟨3185520,3503714⟩,
  ⟨3185482,3503681⟩
]

theorem screenA198400Block16096_16128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16096 screenA198400Boundary16128 screenA198400Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16096 screenA198400Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16128_16160 : List CellEndpoint := [
  ⟨3185444,3503648⟩,
  ⟨3185406,3503615⟩,
  ⟨3185367,3503582⟩,
  ⟨3185329,3503549⟩,
  ⟨3185291,3503516⟩,
  ⟨3185253,3503483⟩,
  ⟨3185215,3503450⟩,
  ⟨3185176,3503417⟩,
  ⟨3185138,3503384⟩,
  ⟨3185100,3503351⟩,
  ⟨3185062,3503318⟩,
  ⟨3185023,3503285⟩,
  ⟨3184985,3503252⟩,
  ⟨3184947,3503219⟩,
  ⟨3184909,3503186⟩,
  ⟨3184871,3503153⟩,
  ⟨3184832,3503120⟩,
  ⟨3184794,3503087⟩,
  ⟨3184756,3503054⟩,
  ⟨3184718,3503021⟩,
  ⟨3184680,3502988⟩,
  ⟨3184641,3502955⟩,
  ⟨3184603,3502922⟩,
  ⟨3184565,3502889⟩,
  ⟨3184527,3502856⟩,
  ⟨3184489,3502823⟩,
  ⟨3184451,3502790⟩,
  ⟨3184412,3502757⟩,
  ⟨3184374,3502724⟩,
  ⟨3184336,3502691⟩,
  ⟨3184298,3502658⟩,
  ⟨3184260,3502625⟩
]

theorem screenA198400Block16128_16160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16128 screenA198400Boundary16160 screenA198400Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16128 screenA198400Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16160_16192 : List CellEndpoint := [
  ⟨3184221,3502592⟩,
  ⟨3184183,3502559⟩,
  ⟨3184145,3502526⟩,
  ⟨3184107,3502493⟩,
  ⟨3184069,3502460⟩,
  ⟨3184031,3502427⟩,
  ⟨3183992,3502394⟩,
  ⟨3183954,3502361⟩,
  ⟨3183916,3502328⟩,
  ⟨3183878,3502295⟩,
  ⟨3183840,3502262⟩,
  ⟨3183802,3502229⟩,
  ⟨3183763,3502196⟩,
  ⟨3183725,3502163⟩,
  ⟨3183687,3502131⟩,
  ⟨3183649,3502098⟩,
  ⟨3183611,3502065⟩,
  ⟨3183573,3502032⟩,
  ⟨3183535,3501999⟩,
  ⟨3183496,3501966⟩,
  ⟨3183458,3501933⟩,
  ⟨3183420,3501900⟩,
  ⟨3183382,3501867⟩,
  ⟨3183344,3501834⟩,
  ⟨3183306,3501801⟩,
  ⟨3183268,3501768⟩,
  ⟨3183230,3501735⟩,
  ⟨3183191,3501702⟩,
  ⟨3183153,3501669⟩,
  ⟨3183115,3501637⟩,
  ⟨3183077,3501604⟩,
  ⟨3183039,3501571⟩
]

theorem screenA198400Block16160_16192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16160 screenA198400Boundary16192 screenA198400Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16160 screenA198400Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16192_16224 : List CellEndpoint := [
  ⟨3183001,3501538⟩,
  ⟨3182963,3501505⟩,
  ⟨3182925,3501472⟩,
  ⟨3182886,3501439⟩,
  ⟨3182848,3501406⟩,
  ⟨3182810,3501373⟩,
  ⟨3182772,3501340⟩,
  ⟨3182734,3501307⟩,
  ⟨3182696,3501275⟩,
  ⟨3182658,3501242⟩,
  ⟨3182620,3501209⟩,
  ⟨3182582,3501176⟩,
  ⟨3182544,3501143⟩,
  ⟨3182505,3501110⟩,
  ⟨3182467,3501077⟩,
  ⟨3182429,3501044⟩,
  ⟨3182391,3501011⟩,
  ⟨3182353,3500979⟩,
  ⟨3182315,3500946⟩,
  ⟨3182277,3500913⟩,
  ⟨3182239,3500880⟩,
  ⟨3182201,3500847⟩,
  ⟨3182163,3500814⟩,
  ⟨3182125,3500781⟩,
  ⟨3182087,3500748⟩,
  ⟨3182048,3500716⟩,
  ⟨3182010,3500683⟩,
  ⟨3181972,3500650⟩,
  ⟨3181934,3500617⟩,
  ⟨3181896,3500584⟩,
  ⟨3181858,3500551⟩,
  ⟨3181820,3500518⟩
]

theorem screenA198400Block16192_16224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16192 screenA198400Boundary16224 screenA198400Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16192 screenA198400Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16224_16256 : List CellEndpoint := [
  ⟨3181782,3500485⟩,
  ⟨3181744,3500453⟩,
  ⟨3181706,3500420⟩,
  ⟨3181668,3500387⟩,
  ⟨3181630,3500354⟩,
  ⟨3181592,3500321⟩,
  ⟨3181554,3500288⟩,
  ⟨3181516,3500256⟩,
  ⟨3181478,3500223⟩,
  ⟨3181440,3500190⟩,
  ⟨3181402,3500157⟩,
  ⟨3181363,3500124⟩,
  ⟨3181325,3500091⟩,
  ⟨3181287,3500058⟩,
  ⟨3181249,3500026⟩,
  ⟨3181211,3499993⟩,
  ⟨3181173,3499960⟩,
  ⟨3181135,3499927⟩,
  ⟨3181097,3499894⟩,
  ⟨3181059,3499861⟩,
  ⟨3181021,3499829⟩,
  ⟨3180983,3499796⟩,
  ⟨3180945,3499763⟩,
  ⟨3180907,3499730⟩,
  ⟨3180869,3499697⟩,
  ⟨3180831,3499665⟩,
  ⟨3180793,3499632⟩,
  ⟨3180755,3499599⟩,
  ⟨3180717,3499566⟩,
  ⟨3180679,3499533⟩,
  ⟨3180641,3499501⟩,
  ⟨3180603,3499468⟩
]

theorem screenA198400Block16224_16256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16224 screenA198400Boundary16256 screenA198400Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16224 screenA198400Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16256_16288 : List CellEndpoint := [
  ⟨3180565,3499435⟩,
  ⟨3180527,3499402⟩,
  ⟨3180489,3499369⟩,
  ⟨3180451,3499337⟩,
  ⟨3180413,3499304⟩,
  ⟨3180375,3499271⟩,
  ⟨3180337,3499238⟩,
  ⟨3180299,3499205⟩,
  ⟨3180261,3499173⟩,
  ⟨3180223,3499140⟩,
  ⟨3180185,3499107⟩,
  ⟨3180147,3499074⟩,
  ⟨3180109,3499041⟩,
  ⟨3180071,3499009⟩,
  ⟨3180033,3498976⟩,
  ⟨3179995,3498943⟩,
  ⟨3179957,3498910⟩,
  ⟨3179919,3498878⟩,
  ⟨3179881,3498845⟩,
  ⟨3179843,3498812⟩,
  ⟨3179805,3498779⟩,
  ⟨3179767,3498747⟩,
  ⟨3179729,3498714⟩,
  ⟨3179691,3498681⟩,
  ⟨3179653,3498648⟩,
  ⟨3179615,3498615⟩,
  ⟨3179577,3498583⟩,
  ⟨3179539,3498550⟩,
  ⟨3179501,3498517⟩,
  ⟨3179463,3498484⟩,
  ⟨3179425,3498452⟩,
  ⟨3179387,3498419⟩
]

theorem screenA198400Block16256_16288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16256 screenA198400Boundary16288 screenA198400Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16256 screenA198400Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16288_16320 : List CellEndpoint := [
  ⟨3179349,3498386⟩,
  ⟨3179311,3498353⟩,
  ⟨3179273,3498321⟩,
  ⟨3179235,3498288⟩,
  ⟨3179197,3498255⟩,
  ⟨3179159,3498222⟩,
  ⟨3179122,3498190⟩,
  ⟨3179084,3498157⟩,
  ⟨3179046,3498124⟩,
  ⟨3179008,3498092⟩,
  ⟨3178970,3498059⟩,
  ⟨3178932,3498026⟩,
  ⟨3178894,3497993⟩,
  ⟨3178856,3497961⟩,
  ⟨3178818,3497928⟩,
  ⟨3178780,3497895⟩,
  ⟨3178742,3497862⟩,
  ⟨3178704,3497830⟩,
  ⟨3178666,3497797⟩,
  ⟨3178628,3497764⟩,
  ⟨3178590,3497732⟩,
  ⟨3178553,3497699⟩,
  ⟨3178515,3497666⟩,
  ⟨3178477,3497634⟩,
  ⟨3178439,3497601⟩,
  ⟨3178401,3497568⟩,
  ⟨3178363,3497535⟩,
  ⟨3178325,3497503⟩,
  ⟨3178287,3497470⟩,
  ⟨3178249,3497437⟩,
  ⟨3178211,3497405⟩,
  ⟨3178173,3497372⟩
]

theorem screenA198400Block16288_16320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16288 screenA198400Boundary16320 screenA198400Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16288 screenA198400Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16320_16352 : List CellEndpoint := [
  ⟨3178136,3497339⟩,
  ⟨3178098,3497307⟩,
  ⟨3178060,3497274⟩,
  ⟨3178022,3497241⟩,
  ⟨3177984,3497209⟩,
  ⟨3177946,3497176⟩,
  ⟨3177908,3497143⟩,
  ⟨3177870,3497110⟩,
  ⟨3177832,3497078⟩,
  ⟨3177794,3497045⟩,
  ⟨3177757,3497012⟩,
  ⟨3177719,3496980⟩,
  ⟨3177681,3496947⟩,
  ⟨3177643,3496914⟩,
  ⟨3177605,3496882⟩,
  ⟨3177567,3496849⟩,
  ⟨3177529,3496816⟩,
  ⟨3177491,3496784⟩,
  ⟨3177454,3496751⟩,
  ⟨3177416,3496718⟩,
  ⟨3177378,3496686⟩,
  ⟨3177340,3496653⟩,
  ⟨3177302,3496620⟩,
  ⟨3177264,3496588⟩,
  ⟨3177226,3496555⟩,
  ⟨3177189,3496523⟩,
  ⟨3177151,3496490⟩,
  ⟨3177113,3496457⟩,
  ⟨3177075,3496425⟩,
  ⟨3177037,3496392⟩,
  ⟨3176999,3496359⟩,
  ⟨3176961,3496327⟩
]

theorem screenA198400Block16320_16352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16320 screenA198400Boundary16352 screenA198400Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16320 screenA198400Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows16352_16384 : List CellEndpoint := [
  ⟨3176924,3496294⟩,
  ⟨3176886,3496261⟩,
  ⟨3176848,3496229⟩,
  ⟨3176810,3496196⟩,
  ⟨3176772,3496164⟩,
  ⟨3176734,3496131⟩,
  ⟨3176696,3496098⟩,
  ⟨3176659,3496066⟩,
  ⟨3176621,3496033⟩,
  ⟨3176583,3496000⟩,
  ⟨3176545,3495968⟩,
  ⟨3176507,3495935⟩,
  ⟨3176470,3495903⟩,
  ⟨3176432,3495870⟩,
  ⟨3176394,3495837⟩,
  ⟨3176356,3495805⟩,
  ⟨3176318,3495772⟩,
  ⟨3176280,3495740⟩,
  ⟨3176243,3495707⟩,
  ⟨3176205,3495674⟩,
  ⟨3176167,3495642⟩,
  ⟨3176129,3495609⟩,
  ⟨3176091,3495577⟩,
  ⟨3176054,3495544⟩,
  ⟨3176016,3495511⟩,
  ⟨3175978,3495479⟩,
  ⟨3175940,3495446⟩,
  ⟨3175902,3495414⟩,
  ⟨3175865,3495381⟩,
  ⟨3175827,3495348⟩,
  ⟨3175789,3495316⟩,
  ⟨3175751,3495283⟩
]

theorem screenA198400Block16352_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16352 screenA198400Boundary16384 screenA198400Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 16352 screenA198400Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows15872_15936 : List CellEndpoint := screenA198400Rows15872_15904++screenA198400Rows15904_15936
theorem screenA198400Block15872_15936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15872 screenA198400Boundary15936 screenA198400Rows15872_15936 :=
  screenA198400Block15872_15904.append screenA198400Block15904_15936

def screenA198400Rows15936_16000 : List CellEndpoint := screenA198400Rows15936_15968++screenA198400Rows15968_16000
theorem screenA198400Block15936_16000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15936 screenA198400Boundary16000 screenA198400Rows15936_16000 :=
  screenA198400Block15936_15968.append screenA198400Block15968_16000

def screenA198400Rows15872_16000 : List CellEndpoint := screenA198400Rows15872_15936++screenA198400Rows15936_16000
theorem screenA198400Block15872_16000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15872 screenA198400Boundary16000 screenA198400Rows15872_16000 :=
  screenA198400Block15872_15936.append screenA198400Block15936_16000

def screenA198400Rows16000_16064 : List CellEndpoint := screenA198400Rows16000_16032++screenA198400Rows16032_16064
theorem screenA198400Block16000_16064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16000 screenA198400Boundary16064 screenA198400Rows16000_16064 :=
  screenA198400Block16000_16032.append screenA198400Block16032_16064

def screenA198400Rows16064_16128 : List CellEndpoint := screenA198400Rows16064_16096++screenA198400Rows16096_16128
theorem screenA198400Block16064_16128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16064 screenA198400Boundary16128 screenA198400Rows16064_16128 :=
  screenA198400Block16064_16096.append screenA198400Block16096_16128

def screenA198400Rows16000_16128 : List CellEndpoint := screenA198400Rows16000_16064++screenA198400Rows16064_16128
theorem screenA198400Block16000_16128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16000 screenA198400Boundary16128 screenA198400Rows16000_16128 :=
  screenA198400Block16000_16064.append screenA198400Block16064_16128

def screenA198400Rows15872_16128 : List CellEndpoint := screenA198400Rows15872_16000++screenA198400Rows16000_16128
theorem screenA198400Block15872_16128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15872 screenA198400Boundary16128 screenA198400Rows15872_16128 :=
  screenA198400Block15872_16000.append screenA198400Block16000_16128

def screenA198400Rows16128_16192 : List CellEndpoint := screenA198400Rows16128_16160++screenA198400Rows16160_16192
theorem screenA198400Block16128_16192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16128 screenA198400Boundary16192 screenA198400Rows16128_16192 :=
  screenA198400Block16128_16160.append screenA198400Block16160_16192

def screenA198400Rows16192_16256 : List CellEndpoint := screenA198400Rows16192_16224++screenA198400Rows16224_16256
theorem screenA198400Block16192_16256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16192 screenA198400Boundary16256 screenA198400Rows16192_16256 :=
  screenA198400Block16192_16224.append screenA198400Block16224_16256

def screenA198400Rows16128_16256 : List CellEndpoint := screenA198400Rows16128_16192++screenA198400Rows16192_16256
theorem screenA198400Block16128_16256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16128 screenA198400Boundary16256 screenA198400Rows16128_16256 :=
  screenA198400Block16128_16192.append screenA198400Block16192_16256

def screenA198400Rows16256_16320 : List CellEndpoint := screenA198400Rows16256_16288++screenA198400Rows16288_16320
theorem screenA198400Block16256_16320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16256 screenA198400Boundary16320 screenA198400Rows16256_16320 :=
  screenA198400Block16256_16288.append screenA198400Block16288_16320

def screenA198400Rows16320_16384 : List CellEndpoint := screenA198400Rows16320_16352++screenA198400Rows16352_16384
theorem screenA198400Block16320_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16320 screenA198400Boundary16384 screenA198400Rows16320_16384 :=
  screenA198400Block16320_16352.append screenA198400Block16352_16384

def screenA198400Rows16256_16384 : List CellEndpoint := screenA198400Rows16256_16320++screenA198400Rows16320_16384
theorem screenA198400Block16256_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16256 screenA198400Boundary16384 screenA198400Rows16256_16384 :=
  screenA198400Block16256_16320.append screenA198400Block16320_16384

def screenA198400Rows16128_16384 : List CellEndpoint := screenA198400Rows16128_16256++screenA198400Rows16256_16384
theorem screenA198400Block16128_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary16128 screenA198400Boundary16384 screenA198400Rows16128_16384 :=
  screenA198400Block16128_16256.append screenA198400Block16256_16384

def screenA198400Rows15872_16384 : List CellEndpoint := screenA198400Rows15872_16128++screenA198400Rows16128_16384
theorem screenA198400Block15872_16384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary15872 screenA198400Boundary16384 screenA198400Rows15872_16384 :=
  screenA198400Block15872_16128.append screenA198400Block16128_16384

end V8.RealModel.ScreenGrid
