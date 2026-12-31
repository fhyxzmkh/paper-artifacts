import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows10752_10784 : List CellEndpoint := [
  ⟨3222343,3529657⟩,
  ⟨3222288,3529608⟩,
  ⟨3222233,3529559⟩,
  ⟨3222178,3529510⟩,
  ⟨3222123,3529461⟩,
  ⟨3222068,3529411⟩,
  ⟨3222013,3529362⟩,
  ⟨3221958,3529313⟩,
  ⟨3221903,3529264⟩,
  ⟨3221848,3529215⟩,
  ⟨3221792,3529165⟩,
  ⟨3221737,3529116⟩,
  ⟨3221682,3529067⟩,
  ⟨3221627,3529018⟩,
  ⟨3221572,3528969⟩,
  ⟨3221517,3528920⟩,
  ⟨3221462,3528870⟩,
  ⟨3221407,3528821⟩,
  ⟨3221352,3528772⟩,
  ⟨3221297,3528723⟩,
  ⟨3221242,3528674⟩,
  ⟨3221187,3528625⟩,
  ⟨3221132,3528576⟩,
  ⟨3221077,3528526⟩,
  ⟨3221022,3528477⟩,
  ⟨3220967,3528428⟩,
  ⟨3220912,3528379⟩,
  ⟨3220857,3528330⟩,
  ⟨3220802,3528281⟩,
  ⟨3220747,3528232⟩,
  ⟨3220692,3528183⟩,
  ⟨3220638,3528134⟩
]

theorem screenA101300Block10752_10784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10752 screenA101300Boundary10784 screenA101300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10752 screenA101300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10784_10816 : List CellEndpoint := [
  ⟨3220583,3528084⟩,
  ⟨3220528,3528035⟩,
  ⟨3220473,3527986⟩,
  ⟨3220418,3527937⟩,
  ⟨3220363,3527888⟩,
  ⟨3220308,3527839⟩,
  ⟨3220253,3527790⟩,
  ⟨3220198,3527741⟩,
  ⟨3220143,3527692⟩,
  ⟨3220088,3527643⟩,
  ⟨3220033,3527594⟩,
  ⟨3219978,3527545⟩,
  ⟨3219923,3527496⟩,
  ⟨3219869,3527447⟩,
  ⟨3219814,3527398⟩,
  ⟨3219759,3527348⟩,
  ⟨3219704,3527299⟩,
  ⟨3219649,3527250⟩,
  ⟨3219594,3527201⟩,
  ⟨3219539,3527152⟩,
  ⟨3219484,3527103⟩,
  ⟨3219429,3527054⟩,
  ⟨3219375,3527005⟩,
  ⟨3219320,3526956⟩,
  ⟨3219265,3526907⟩,
  ⟨3219210,3526858⟩,
  ⟨3219155,3526809⟩,
  ⟨3219100,3526760⟩,
  ⟨3219045,3526711⟩,
  ⟨3218991,3526662⟩,
  ⟨3218936,3526613⟩,
  ⟨3218881,3526564⟩
]

theorem screenA101300Block10784_10816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10784 screenA101300Boundary10816 screenA101300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10784 screenA101300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10816_10848 : List CellEndpoint := [
  ⟨3218826,3526516⟩,
  ⟨3218771,3526467⟩,
  ⟨3218717,3526418⟩,
  ⟨3218662,3526369⟩,
  ⟨3218607,3526320⟩,
  ⟨3218552,3526271⟩,
  ⟨3218497,3526222⟩,
  ⟨3218442,3526173⟩,
  ⟨3218388,3526124⟩,
  ⟨3218333,3526075⟩,
  ⟨3218278,3526026⟩,
  ⟨3218223,3525977⟩,
  ⟨3218169,3525928⟩,
  ⟨3218114,3525879⟩,
  ⟨3218059,3525830⟩,
  ⟨3218004,3525781⟩,
  ⟨3217949,3525733⟩,
  ⟨3217895,3525684⟩,
  ⟨3217840,3525635⟩,
  ⟨3217785,3525586⟩,
  ⟨3217730,3525537⟩,
  ⟨3217676,3525488⟩,
  ⟨3217621,3525439⟩,
  ⟨3217566,3525390⟩,
  ⟨3217511,3525341⟩,
  ⟨3217457,3525293⟩,
  ⟨3217402,3525244⟩,
  ⟨3217347,3525195⟩,
  ⟨3217292,3525146⟩,
  ⟨3217238,3525097⟩,
  ⟨3217183,3525048⟩,
  ⟨3217128,3524999⟩
]

theorem screenA101300Block10816_10848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10816 screenA101300Boundary10848 screenA101300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10816 screenA101300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10848_10880 : List CellEndpoint := [
  ⟨3217074,3524951⟩,
  ⟨3217019,3524902⟩,
  ⟨3216964,3524853⟩,
  ⟨3216910,3524804⟩,
  ⟨3216855,3524755⟩,
  ⟨3216800,3524707⟩,
  ⟨3216745,3524658⟩,
  ⟨3216691,3524609⟩,
  ⟨3216636,3524560⟩,
  ⟨3216581,3524511⟩,
  ⟨3216527,3524462⟩,
  ⟨3216472,3524414⟩,
  ⟨3216417,3524365⟩,
  ⟨3216363,3524316⟩,
  ⟨3216308,3524267⟩,
  ⟨3216253,3524219⟩,
  ⟨3216199,3524170⟩,
  ⟨3216144,3524121⟩,
  ⟨3216089,3524072⟩,
  ⟨3216035,3524023⟩,
  ⟨3215980,3523975⟩,
  ⟨3215926,3523926⟩,
  ⟨3215871,3523877⟩,
  ⟨3215816,3523828⟩,
  ⟨3215762,3523780⟩,
  ⟨3215707,3523731⟩,
  ⟨3215652,3523682⟩,
  ⟨3215598,3523633⟩,
  ⟨3215543,3523585⟩,
  ⟨3215489,3523536⟩,
  ⟨3215434,3523487⟩,
  ⟨3215379,3523439⟩
]

theorem screenA101300Block10848_10880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10848 screenA101300Boundary10880 screenA101300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10848 screenA101300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10880_10912 : List CellEndpoint := [
  ⟨3215325,3523390⟩,
  ⟨3215270,3523341⟩,
  ⟨3215216,3523292⟩,
  ⟨3215161,3523244⟩,
  ⟨3215107,3523195⟩,
  ⟨3215052,3523146⟩,
  ⟨3214997,3523098⟩,
  ⟨3214943,3523049⟩,
  ⟨3214888,3523000⟩,
  ⟨3214834,3522952⟩,
  ⟨3214779,3522903⟩,
  ⟨3214725,3522854⟩,
  ⟨3214670,3522805⟩,
  ⟨3214616,3522757⟩,
  ⟨3214561,3522708⟩,
  ⟨3214506,3522659⟩,
  ⟨3214452,3522611⟩,
  ⟨3214397,3522562⟩,
  ⟨3214343,3522514⟩,
  ⟨3214288,3522465⟩,
  ⟨3214234,3522416⟩,
  ⟨3214179,3522368⟩,
  ⟨3214125,3522319⟩,
  ⟨3214070,3522270⟩,
  ⟨3214016,3522222⟩,
  ⟨3213961,3522173⟩,
  ⟨3213907,3522125⟩,
  ⟨3213852,3522076⟩,
  ⟨3213798,3522027⟩,
  ⟨3213743,3521979⟩,
  ⟨3213689,3521930⟩,
  ⟨3213634,3521881⟩
]

theorem screenA101300Block10880_10912 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10880 screenA101300Boundary10912 screenA101300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10880 screenA101300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10912_10944 : List CellEndpoint := [
  ⟨3213580,3521833⟩,
  ⟨3213526,3521784⟩,
  ⟨3213471,3521736⟩,
  ⟨3213417,3521687⟩,
  ⟨3213362,3521639⟩,
  ⟨3213308,3521590⟩,
  ⟨3213253,3521541⟩,
  ⟨3213199,3521493⟩,
  ⟨3213144,3521444⟩,
  ⟨3213090,3521396⟩,
  ⟨3213036,3521347⟩,
  ⟨3212981,3521299⟩,
  ⟨3212927,3521250⟩,
  ⟨3212872,3521202⟩,
  ⟨3212818,3521153⟩,
  ⟨3212764,3521104⟩,
  ⟨3212709,3521056⟩,
  ⟨3212655,3521007⟩,
  ⟨3212600,3520959⟩,
  ⟨3212546,3520910⟩,
  ⟨3212492,3520862⟩,
  ⟨3212437,3520813⟩,
  ⟨3212383,3520765⟩,
  ⟨3212328,3520716⟩,
  ⟨3212274,3520668⟩,
  ⟨3212220,3520619⟩,
  ⟨3212165,3520571⟩,
  ⟨3212111,3520522⟩,
  ⟨3212057,3520474⟩,
  ⟨3212002,3520425⟩,
  ⟨3211948,3520377⟩,
  ⟨3211894,3520328⟩
]

theorem screenA101300Block10912_10944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10912 screenA101300Boundary10944 screenA101300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10912 screenA101300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10944_10976 : List CellEndpoint := [
  ⟨3211839,3520280⟩,
  ⟨3211785,3520231⟩,
  ⟨3211731,3520183⟩,
  ⟨3211676,3520135⟩,
  ⟨3211622,3520086⟩,
  ⟨3211568,3520038⟩,
  ⟨3211513,3519989⟩,
  ⟨3211459,3519941⟩,
  ⟨3211405,3519892⟩,
  ⟨3211350,3519844⟩,
  ⟨3211296,3519795⟩,
  ⟨3211242,3519747⟩,
  ⟨3211187,3519699⟩,
  ⟨3211133,3519650⟩,
  ⟨3211079,3519602⟩,
  ⟨3211024,3519553⟩,
  ⟨3210970,3519505⟩,
  ⟨3210916,3519457⟩,
  ⟨3210862,3519408⟩,
  ⟨3210807,3519360⟩,
  ⟨3210753,3519311⟩,
  ⟨3210699,3519263⟩,
  ⟨3210644,3519215⟩,
  ⟨3210590,3519166⟩,
  ⟨3210536,3519118⟩,
  ⟨3210482,3519069⟩,
  ⟨3210427,3519021⟩,
  ⟨3210373,3518973⟩,
  ⟨3210319,3518924⟩,
  ⟨3210265,3518876⟩,
  ⟨3210210,3518828⟩,
  ⟨3210156,3518779⟩
]

theorem screenA101300Block10944_10976 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10944 screenA101300Boundary10976 screenA101300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10944 screenA101300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10976_11008 : List CellEndpoint := [
  ⟨3210102,3518731⟩,
  ⟨3210048,3518683⟩,
  ⟨3209993,3518634⟩,
  ⟨3209939,3518586⟩,
  ⟨3209885,3518538⟩,
  ⟨3209831,3518489⟩,
  ⟨3209777,3518441⟩,
  ⟨3209722,3518393⟩,
  ⟨3209668,3518344⟩,
  ⟨3209614,3518296⟩,
  ⟨3209560,3518248⟩,
  ⟨3209506,3518199⟩,
  ⟨3209451,3518151⟩,
  ⟨3209397,3518103⟩,
  ⟨3209343,3518054⟩,
  ⟨3209289,3518006⟩,
  ⟨3209235,3517958⟩,
  ⟨3209181,3517910⟩,
  ⟨3209126,3517861⟩,
  ⟨3209072,3517813⟩,
  ⟨3209018,3517765⟩,
  ⟨3208964,3517717⟩,
  ⟨3208910,3517668⟩,
  ⟨3208856,3517620⟩,
  ⟨3208801,3517572⟩,
  ⟨3208747,3517524⟩,
  ⟨3208693,3517475⟩,
  ⟨3208639,3517427⟩,
  ⟨3208585,3517379⟩,
  ⟨3208531,3517331⟩,
  ⟨3208477,3517282⟩,
  ⟨3208423,3517234⟩
]

theorem screenA101300Block10976_11008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10976 screenA101300Boundary11008 screenA101300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10976 screenA101300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11008_11040 : List CellEndpoint := [
  ⟨3208368,3517186⟩,
  ⟨3208314,3517138⟩,
  ⟨3208260,3517089⟩,
  ⟨3208206,3517041⟩,
  ⟨3208152,3516993⟩,
  ⟨3208098,3516945⟩,
  ⟨3208044,3516897⟩,
  ⟨3207990,3516848⟩,
  ⟨3207936,3516800⟩,
  ⟨3207882,3516752⟩,
  ⟨3207828,3516704⟩,
  ⟨3207773,3516656⟩,
  ⟨3207719,3516607⟩,
  ⟨3207665,3516559⟩,
  ⟨3207611,3516511⟩,
  ⟨3207557,3516463⟩,
  ⟨3207503,3516415⟩,
  ⟨3207449,3516367⟩,
  ⟨3207395,3516318⟩,
  ⟨3207341,3516270⟩,
  ⟨3207287,3516222⟩,
  ⟨3207233,3516174⟩,
  ⟨3207179,3516126⟩,
  ⟨3207125,3516078⟩,
  ⟨3207071,3516030⟩,
  ⟨3207017,3515981⟩,
  ⟨3206963,3515933⟩,
  ⟨3206909,3515885⟩,
  ⟨3206855,3515837⟩,
  ⟨3206801,3515789⟩,
  ⟨3206747,3515741⟩,
  ⟨3206693,3515693⟩
]

theorem screenA101300Block11008_11040 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11008 screenA101300Boundary11040 screenA101300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11008 screenA101300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11040_11072 : List CellEndpoint := [
  ⟨3206639,3515645⟩,
  ⟨3206585,3515597⟩,
  ⟨3206531,3515548⟩,
  ⟨3206477,3515500⟩,
  ⟨3206423,3515452⟩,
  ⟨3206369,3515404⟩,
  ⟨3206315,3515356⟩,
  ⟨3206261,3515308⟩,
  ⟨3206207,3515260⟩,
  ⟨3206153,3515212⟩,
  ⟨3206099,3515164⟩,
  ⟨3206045,3515116⟩,
  ⟨3205991,3515068⟩,
  ⟨3205937,3515020⟩,
  ⟨3205884,3514972⟩,
  ⟨3205830,3514924⟩,
  ⟨3205776,3514876⟩,
  ⟨3205722,3514827⟩,
  ⟨3205668,3514779⟩,
  ⟨3205614,3514731⟩,
  ⟨3205560,3514683⟩,
  ⟨3205506,3514635⟩,
  ⟨3205452,3514587⟩,
  ⟨3205398,3514539⟩,
  ⟨3205344,3514491⟩,
  ⟨3205290,3514443⟩,
  ⟨3205236,3514395⟩,
  ⟨3205183,3514347⟩,
  ⟨3205129,3514299⟩,
  ⟨3205075,3514251⟩,
  ⟨3205021,3514203⟩,
  ⟨3204967,3514155⟩
]

theorem screenA101300Block11040_11072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11040 screenA101300Boundary11072 screenA101300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11040 screenA101300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11072_11104 : List CellEndpoint := [
  ⟨3204913,3514107⟩,
  ⟨3204859,3514059⟩,
  ⟨3204805,3514011⟩,
  ⟨3204752,3513963⟩,
  ⟨3204698,3513915⟩,
  ⟨3204644,3513867⟩,
  ⟨3204590,3513819⟩,
  ⟨3204536,3513772⟩,
  ⟨3204482,3513724⟩,
  ⟨3204428,3513676⟩,
  ⟨3204375,3513628⟩,
  ⟨3204321,3513580⟩,
  ⟨3204267,3513532⟩,
  ⟨3204213,3513484⟩,
  ⟨3204159,3513436⟩,
  ⟨3204105,3513388⟩,
  ⟨3204052,3513340⟩,
  ⟨3203998,3513292⟩,
  ⟨3203944,3513244⟩,
  ⟨3203890,3513196⟩,
  ⟨3203836,3513148⟩,
  ⟨3203783,3513101⟩,
  ⟨3203729,3513053⟩,
  ⟨3203675,3513005⟩,
  ⟨3203621,3512957⟩,
  ⟨3203567,3512909⟩,
  ⟨3203514,3512861⟩,
  ⟨3203460,3512813⟩,
  ⟨3203406,3512765⟩,
  ⟨3203352,3512717⟩,
  ⟨3203298,3512670⟩,
  ⟨3203245,3512622⟩
]

theorem screenA101300Block11072_11104 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11072 screenA101300Boundary11104 screenA101300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11072 screenA101300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11104_11136 : List CellEndpoint := [
  ⟨3203191,3512574⟩,
  ⟨3203137,3512526⟩,
  ⟨3203083,3512478⟩,
  ⟨3203030,3512430⟩,
  ⟨3202976,3512382⟩,
  ⟨3202922,3512335⟩,
  ⟨3202868,3512287⟩,
  ⟨3202815,3512239⟩,
  ⟨3202761,3512191⟩,
  ⟨3202707,3512143⟩,
  ⟨3202654,3512095⟩,
  ⟨3202600,3512048⟩,
  ⟨3202546,3512000⟩,
  ⟨3202492,3511952⟩,
  ⟨3202439,3511904⟩,
  ⟨3202385,3511856⟩,
  ⟨3202331,3511809⟩,
  ⟨3202278,3511761⟩,
  ⟨3202224,3511713⟩,
  ⟨3202170,3511665⟩,
  ⟨3202116,3511617⟩,
  ⟨3202063,3511570⟩,
  ⟨3202009,3511522⟩,
  ⟨3201955,3511474⟩,
  ⟨3201902,3511426⟩,
  ⟨3201848,3511378⟩,
  ⟨3201794,3511331⟩,
  ⟨3201741,3511283⟩,
  ⟨3201687,3511235⟩,
  ⟨3201633,3511187⟩,
  ⟨3201580,3511140⟩,
  ⟨3201526,3511092⟩
]

theorem screenA101300Block11104_11136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11104 screenA101300Boundary11136 screenA101300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11104 screenA101300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11136_11168 : List CellEndpoint := [
  ⟨3201473,3511044⟩,
  ⟨3201419,3510996⟩,
  ⟨3201365,3510949⟩,
  ⟨3201312,3510901⟩,
  ⟨3201258,3510853⟩,
  ⟨3201204,3510806⟩,
  ⟨3201151,3510758⟩,
  ⟨3201097,3510710⟩,
  ⟨3201044,3510662⟩,
  ⟨3200990,3510615⟩,
  ⟨3200936,3510567⟩,
  ⟨3200883,3510519⟩,
  ⟨3200829,3510472⟩,
  ⟨3200776,3510424⟩,
  ⟨3200722,3510376⟩,
  ⟨3200668,3510328⟩,
  ⟨3200615,3510281⟩,
  ⟨3200561,3510233⟩,
  ⟨3200508,3510185⟩,
  ⟨3200454,3510138⟩,
  ⟨3200400,3510090⟩,
  ⟨3200347,3510042⟩,
  ⟨3200293,3509995⟩,
  ⟨3200240,3509947⟩,
  ⟨3200186,3509899⟩,
  ⟨3200133,3509852⟩,
  ⟨3200079,3509804⟩,
  ⟨3200025,3509756⟩,
  ⟨3199972,3509709⟩,
  ⟨3199918,3509661⟩,
  ⟨3199865,3509614⟩,
  ⟨3199811,3509566⟩
]

theorem screenA101300Block11136_11168 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11136 screenA101300Boundary11168 screenA101300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11136 screenA101300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11168_11200 : List CellEndpoint := [
  ⟨3199758,3509518⟩,
  ⟨3199704,3509471⟩,
  ⟨3199651,3509423⟩,
  ⟨3199597,3509375⟩,
  ⟨3199544,3509328⟩,
  ⟨3199490,3509280⟩,
  ⟨3199437,3509233⟩,
  ⟨3199383,3509185⟩,
  ⟨3199330,3509137⟩,
  ⟨3199276,3509090⟩,
  ⟨3199223,3509042⟩,
  ⟨3199169,3508995⟩,
  ⟨3199116,3508947⟩,
  ⟨3199062,3508900⟩,
  ⟨3199009,3508852⟩,
  ⟨3198955,3508804⟩,
  ⟨3198902,3508757⟩,
  ⟨3198848,3508709⟩,
  ⟨3198795,3508662⟩,
  ⟨3198741,3508614⟩,
  ⟨3198688,3508567⟩,
  ⟨3198634,3508519⟩,
  ⟨3198581,3508471⟩,
  ⟨3198528,3508424⟩,
  ⟨3198474,3508376⟩,
  ⟨3198421,3508329⟩,
  ⟨3198367,3508281⟩,
  ⟨3198314,3508234⟩,
  ⟨3198260,3508186⟩,
  ⟨3198207,3508139⟩,
  ⟨3198154,3508091⟩,
  ⟨3198100,3508044⟩
]

theorem screenA101300Block11168_11200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11168 screenA101300Boundary11200 screenA101300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11168 screenA101300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11200_11232 : List CellEndpoint := [
  ⟨3198047,3507996⟩,
  ⟨3197993,3507949⟩,
  ⟨3197940,3507901⟩,
  ⟨3197887,3507854⟩,
  ⟨3197833,3507806⟩,
  ⟨3197780,3507759⟩,
  ⟨3197726,3507711⟩,
  ⟨3197673,3507664⟩,
  ⟨3197620,3507616⟩,
  ⟨3197566,3507569⟩,
  ⟨3197513,3507521⟩,
  ⟨3197459,3507474⟩,
  ⟨3197406,3507426⟩,
  ⟨3197353,3507379⟩,
  ⟨3197299,3507332⟩,
  ⟨3197246,3507284⟩,
  ⟨3197193,3507237⟩,
  ⟨3197139,3507189⟩,
  ⟨3197086,3507142⟩,
  ⟨3197032,3507094⟩,
  ⟨3196979,3507047⟩,
  ⟨3196926,3506999⟩,
  ⟨3196872,3506952⟩,
  ⟨3196819,3506905⟩,
  ⟨3196766,3506857⟩,
  ⟨3196712,3506810⟩,
  ⟨3196659,3506762⟩,
  ⟨3196606,3506715⟩,
  ⟨3196553,3506668⟩,
  ⟨3196499,3506620⟩,
  ⟨3196446,3506573⟩,
  ⟨3196393,3506525⟩
]

theorem screenA101300Block11200_11232 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11200 screenA101300Boundary11232 screenA101300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11200 screenA101300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11232_11264 : List CellEndpoint := [
  ⟨3196339,3506478⟩,
  ⟨3196286,3506431⟩,
  ⟨3196233,3506383⟩,
  ⟨3196179,3506336⟩,
  ⟨3196126,3506288⟩,
  ⟨3196073,3506241⟩,
  ⟨3196020,3506194⟩,
  ⟨3195966,3506146⟩,
  ⟨3195913,3506099⟩,
  ⟨3195860,3506052⟩,
  ⟨3195806,3506004⟩,
  ⟨3195753,3505957⟩,
  ⟨3195700,3505910⟩,
  ⟨3195647,3505862⟩,
  ⟨3195593,3505815⟩,
  ⟨3195540,3505768⟩,
  ⟨3195487,3505720⟩,
  ⟨3195434,3505673⟩,
  ⟨3195380,3505626⟩,
  ⟨3195327,3505578⟩,
  ⟨3195274,3505531⟩,
  ⟨3195221,3505484⟩,
  ⟨3195168,3505436⟩,
  ⟨3195114,3505389⟩,
  ⟨3195061,3505342⟩,
  ⟨3195008,3505294⟩,
  ⟨3194955,3505247⟩,
  ⟨3194901,3505200⟩,
  ⟨3194848,3505152⟩,
  ⟨3194795,3505105⟩,
  ⟨3194742,3505058⟩,
  ⟨3194689,3505011⟩
]

theorem screenA101300Block11232_11264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11232 screenA101300Boundary11264 screenA101300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11232 screenA101300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10752_10816 : List CellEndpoint := screenA101300Rows10752_10784++screenA101300Rows10784_10816
theorem screenA101300Block10752_10816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10752 screenA101300Boundary10816 screenA101300Rows10752_10816 :=
  screenA101300Block10752_10784.append screenA101300Block10784_10816

def screenA101300Rows10816_10880 : List CellEndpoint := screenA101300Rows10816_10848++screenA101300Rows10848_10880
theorem screenA101300Block10816_10880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10816 screenA101300Boundary10880 screenA101300Rows10816_10880 :=
  screenA101300Block10816_10848.append screenA101300Block10848_10880

def screenA101300Rows10752_10880 : List CellEndpoint := screenA101300Rows10752_10816++screenA101300Rows10816_10880
theorem screenA101300Block10752_10880 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10752 screenA101300Boundary10880 screenA101300Rows10752_10880 :=
  screenA101300Block10752_10816.append screenA101300Block10816_10880

def screenA101300Rows10880_10944 : List CellEndpoint := screenA101300Rows10880_10912++screenA101300Rows10912_10944
theorem screenA101300Block10880_10944 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10880 screenA101300Boundary10944 screenA101300Rows10880_10944 :=
  screenA101300Block10880_10912.append screenA101300Block10912_10944

def screenA101300Rows10944_11008 : List CellEndpoint := screenA101300Rows10944_10976++screenA101300Rows10976_11008
theorem screenA101300Block10944_11008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10944 screenA101300Boundary11008 screenA101300Rows10944_11008 :=
  screenA101300Block10944_10976.append screenA101300Block10976_11008

def screenA101300Rows10880_11008 : List CellEndpoint := screenA101300Rows10880_10944++screenA101300Rows10944_11008
theorem screenA101300Block10880_11008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10880 screenA101300Boundary11008 screenA101300Rows10880_11008 :=
  screenA101300Block10880_10944.append screenA101300Block10944_11008

def screenA101300Rows10752_11008 : List CellEndpoint := screenA101300Rows10752_10880++screenA101300Rows10880_11008
theorem screenA101300Block10752_11008 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10752 screenA101300Boundary11008 screenA101300Rows10752_11008 :=
  screenA101300Block10752_10880.append screenA101300Block10880_11008

def screenA101300Rows11008_11072 : List CellEndpoint := screenA101300Rows11008_11040++screenA101300Rows11040_11072
theorem screenA101300Block11008_11072 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11008 screenA101300Boundary11072 screenA101300Rows11008_11072 :=
  screenA101300Block11008_11040.append screenA101300Block11040_11072

def screenA101300Rows11072_11136 : List CellEndpoint := screenA101300Rows11072_11104++screenA101300Rows11104_11136
theorem screenA101300Block11072_11136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11072 screenA101300Boundary11136 screenA101300Rows11072_11136 :=
  screenA101300Block11072_11104.append screenA101300Block11104_11136

def screenA101300Rows11008_11136 : List CellEndpoint := screenA101300Rows11008_11072++screenA101300Rows11072_11136
theorem screenA101300Block11008_11136 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11008 screenA101300Boundary11136 screenA101300Rows11008_11136 :=
  screenA101300Block11008_11072.append screenA101300Block11072_11136

def screenA101300Rows11136_11200 : List CellEndpoint := screenA101300Rows11136_11168++screenA101300Rows11168_11200
theorem screenA101300Block11136_11200 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11136 screenA101300Boundary11200 screenA101300Rows11136_11200 :=
  screenA101300Block11136_11168.append screenA101300Block11168_11200

def screenA101300Rows11200_11264 : List CellEndpoint := screenA101300Rows11200_11232++screenA101300Rows11232_11264
theorem screenA101300Block11200_11264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11200 screenA101300Boundary11264 screenA101300Rows11200_11264 :=
  screenA101300Block11200_11232.append screenA101300Block11232_11264

def screenA101300Rows11136_11264 : List CellEndpoint := screenA101300Rows11136_11200++screenA101300Rows11200_11264
theorem screenA101300Block11136_11264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11136 screenA101300Boundary11264 screenA101300Rows11136_11264 :=
  screenA101300Block11136_11200.append screenA101300Block11200_11264

def screenA101300Rows11008_11264 : List CellEndpoint := screenA101300Rows11008_11136++screenA101300Rows11136_11264
theorem screenA101300Block11008_11264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11008 screenA101300Boundary11264 screenA101300Rows11008_11264 :=
  screenA101300Block11008_11136.append screenA101300Block11136_11264

def screenA101300Rows10752_11264 : List CellEndpoint := screenA101300Rows10752_11008++screenA101300Rows11008_11264
theorem screenA101300Block10752_11264 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10752 screenA101300Boundary11264 screenA101300Rows10752_11264 :=
  screenA101300Block10752_11008.append screenA101300Block11008_11264

end V8.RealModel.ScreenGrid
