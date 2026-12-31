import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows06656_06688 : List CellEndpoint := [
  ⟨3781170,4046465⟩,
  ⟨3781095,4046395⟩,
  ⟨3781020,4046324⟩,
  ⟨3780945,4046254⟩,
  ⟨3780870,4046184⟩,
  ⟨3780795,4046113⟩,
  ⟨3780721,4046043⟩,
  ⟨3780646,4045973⟩,
  ⟨3780571,4045903⟩,
  ⟨3780496,4045832⟩,
  ⟨3780421,4045762⟩,
  ⟨3780347,4045692⟩,
  ⟨3780272,4045621⟩,
  ⟨3780197,4045551⟩,
  ⟨3780122,4045481⟩,
  ⟨3780048,4045411⟩,
  ⟨3779973,4045340⟩,
  ⟨3779898,4045270⟩,
  ⟨3779823,4045200⟩,
  ⟨3779749,4045130⟩,
  ⟨3779674,4045060⟩,
  ⟨3779599,4044989⟩,
  ⟨3779525,4044919⟩,
  ⟨3779450,4044849⟩,
  ⟨3779375,4044779⟩,
  ⟨3779301,4044709⟩,
  ⟨3779226,4044639⟩,
  ⟨3779151,4044569⟩,
  ⟨3779077,4044498⟩,
  ⟨3779002,4044428⟩,
  ⟨3778928,4044358⟩,
  ⟨3778853,4044288⟩
]

theorem screenA294200Block06656_06688 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06656 screenA294200Boundary06688 screenA294200Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6656 screenA294200Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06688_06720 : List CellEndpoint := [
  ⟨3778778,4044218⟩,
  ⟨3778704,4044148⟩,
  ⟨3778629,4044078⟩,
  ⟨3778555,4044008⟩,
  ⟨3778480,4043938⟩,
  ⟨3778406,4043868⟩,
  ⟨3778331,4043798⟩,
  ⟨3778257,4043728⟩,
  ⟨3778182,4043658⟩,
  ⟨3778108,4043588⟩,
  ⟨3778033,4043518⟩,
  ⟨3777959,4043448⟩,
  ⟨3777884,4043378⟩,
  ⟨3777810,4043308⟩,
  ⟨3777735,4043238⟩,
  ⟨3777661,4043168⟩,
  ⟨3777587,4043098⟩,
  ⟨3777512,4043028⟩,
  ⟨3777438,4042958⟩,
  ⟨3777363,4042889⟩,
  ⟨3777289,4042819⟩,
  ⟨3777215,4042749⟩,
  ⟨3777140,4042679⟩,
  ⟨3777066,4042609⟩,
  ⟨3776992,4042539⟩,
  ⟨3776917,4042469⟩,
  ⟨3776843,4042399⟩,
  ⟨3776769,4042330⟩,
  ⟨3776694,4042260⟩,
  ⟨3776620,4042190⟩,
  ⟨3776546,4042120⟩,
  ⟨3776471,4042050⟩
]

theorem screenA294200Block06688_06720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06688 screenA294200Boundary06720 screenA294200Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6688 screenA294200Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06720_06752 : List CellEndpoint := [
  ⟨3776397,4041981⟩,
  ⟨3776323,4041911⟩,
  ⟨3776249,4041841⟩,
  ⟨3776174,4041771⟩,
  ⟨3776100,4041702⟩,
  ⟨3776026,4041632⟩,
  ⟨3775952,4041562⟩,
  ⟨3775878,4041493⟩,
  ⟨3775803,4041423⟩,
  ⟨3775729,4041353⟩,
  ⟨3775655,4041283⟩,
  ⟨3775581,4041214⟩,
  ⟨3775507,4041144⟩,
  ⟨3775433,4041074⟩,
  ⟨3775358,4041005⟩,
  ⟨3775284,4040935⟩,
  ⟨3775210,4040866⟩,
  ⟨3775136,4040796⟩,
  ⟨3775062,4040726⟩,
  ⟨3774988,4040657⟩,
  ⟨3774914,4040587⟩,
  ⟨3774840,4040518⟩,
  ⟨3774766,4040448⟩,
  ⟨3774692,4040378⟩,
  ⟨3774618,4040309⟩,
  ⟨3774544,4040239⟩,
  ⟨3774470,4040170⟩,
  ⟨3774396,4040100⟩,
  ⟨3774322,4040031⟩,
  ⟨3774248,4039961⟩,
  ⟨3774174,4039892⟩,
  ⟨3774100,4039822⟩
]

theorem screenA294200Block06720_06752 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06720 screenA294200Boundary06752 screenA294200Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6720 screenA294200Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06752_06784 : List CellEndpoint := [
  ⟨3774026,4039753⟩,
  ⟨3773952,4039683⟩,
  ⟨3773878,4039614⟩,
  ⟨3773804,4039544⟩,
  ⟨3773730,4039475⟩,
  ⟨3773656,4039405⟩,
  ⟨3773582,4039336⟩,
  ⟨3773508,4039267⟩,
  ⟨3773434,4039197⟩,
  ⟨3773361,4039128⟩,
  ⟨3773287,4039058⟩,
  ⟨3773213,4038989⟩,
  ⟨3773139,4038920⟩,
  ⟨3773065,4038850⟩,
  ⟨3772991,4038781⟩,
  ⟨3772918,4038712⟩,
  ⟨3772844,4038642⟩,
  ⟨3772770,4038573⟩,
  ⟨3772696,4038504⟩,
  ⟨3772622,4038434⟩,
  ⟨3772549,4038365⟩,
  ⟨3772475,4038296⟩,
  ⟨3772401,4038227⟩,
  ⟨3772327,4038157⟩,
  ⟨3772254,4038088⟩,
  ⟨3772180,4038019⟩,
  ⟨3772106,4037950⟩,
  ⟨3772032,4037880⟩,
  ⟨3771959,4037811⟩,
  ⟨3771885,4037742⟩,
  ⟨3771811,4037673⟩,
  ⟨3771738,4037603⟩
]

theorem screenA294200Block06752_06784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06752 screenA294200Boundary06784 screenA294200Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6752 screenA294200Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06784_06816 : List CellEndpoint := [
  ⟨3771664,4037534⟩,
  ⟨3771590,4037465⟩,
  ⟨3771517,4037396⟩,
  ⟨3771443,4037327⟩,
  ⟨3771370,4037258⟩,
  ⟨3771296,4037188⟩,
  ⟨3771222,4037119⟩,
  ⟨3771149,4037050⟩,
  ⟨3771075,4036981⟩,
  ⟨3771002,4036912⟩,
  ⟨3770928,4036843⟩,
  ⟨3770855,4036774⟩,
  ⟨3770781,4036705⟩,
  ⟨3770707,4036636⟩,
  ⟨3770634,4036567⟩,
  ⟨3770560,4036498⟩,
  ⟨3770487,4036429⟩,
  ⟨3770413,4036359⟩,
  ⟨3770340,4036290⟩,
  ⟨3770266,4036221⟩,
  ⟨3770193,4036152⟩,
  ⟨3770120,4036083⟩,
  ⟨3770046,4036014⟩,
  ⟨3769973,4035945⟩,
  ⟨3769899,4035877⟩,
  ⟨3769826,4035808⟩,
  ⟨3769752,4035739⟩,
  ⟨3769679,4035670⟩,
  ⟨3769606,4035601⟩,
  ⟨3769532,4035532⟩,
  ⟨3769459,4035463⟩,
  ⟨3769385,4035394⟩
]

theorem screenA294200Block06784_06816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06784 screenA294200Boundary06816 screenA294200Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6784 screenA294200Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06816_06848 : List CellEndpoint := [
  ⟨3769312,4035325⟩,
  ⟨3769239,4035256⟩,
  ⟨3769165,4035187⟩,
  ⟨3769092,4035118⟩,
  ⟨3769019,4035050⟩,
  ⟨3768946,4034981⟩,
  ⟨3768872,4034912⟩,
  ⟨3768799,4034843⟩,
  ⟨3768726,4034774⟩,
  ⟨3768652,4034705⟩,
  ⟨3768579,4034637⟩,
  ⟨3768506,4034568⟩,
  ⟨3768433,4034499⟩,
  ⟨3768359,4034430⟩,
  ⟨3768286,4034362⟩,
  ⟨3768213,4034293⟩,
  ⟨3768140,4034224⟩,
  ⟨3768067,4034155⟩,
  ⟨3767993,4034087⟩,
  ⟨3767920,4034018⟩,
  ⟨3767847,4033949⟩,
  ⟨3767774,4033880⟩,
  ⟨3767701,4033812⟩,
  ⟨3767628,4033743⟩,
  ⟨3767554,4033674⟩,
  ⟨3767481,4033606⟩,
  ⟨3767408,4033537⟩,
  ⟨3767335,4033468⟩,
  ⟨3767262,4033400⟩,
  ⟨3767189,4033331⟩,
  ⟨3767116,4033262⟩,
  ⟨3767043,4033194⟩
]

theorem screenA294200Block06816_06848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06816 screenA294200Boundary06848 screenA294200Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6816 screenA294200Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06848_06880 : List CellEndpoint := [
  ⟨3766970,4033125⟩,
  ⟨3766897,4033057⟩,
  ⟨3766824,4032988⟩,
  ⟨3766751,4032919⟩,
  ⟨3766678,4032851⟩,
  ⟨3766605,4032782⟩,
  ⟨3766532,4032714⟩,
  ⟨3766459,4032645⟩,
  ⟨3766386,4032577⟩,
  ⟨3766313,4032508⟩,
  ⟨3766240,4032440⟩,
  ⟨3766167,4032371⟩,
  ⟨3766094,4032303⟩,
  ⟨3766021,4032234⟩,
  ⟨3765948,4032166⟩,
  ⟨3765875,4032097⟩,
  ⟨3765802,4032029⟩,
  ⟨3765729,4031960⟩,
  ⟨3765656,4031892⟩,
  ⟨3765583,4031823⟩,
  ⟨3765511,4031755⟩,
  ⟨3765438,4031687⟩,
  ⟨3765365,4031618⟩,
  ⟨3765292,4031550⟩,
  ⟨3765219,4031481⟩,
  ⟨3765146,4031413⟩,
  ⟨3765074,4031345⟩,
  ⟨3765001,4031276⟩,
  ⟨3764928,4031208⟩,
  ⟨3764855,4031139⟩,
  ⟨3764782,4031071⟩,
  ⟨3764710,4031003⟩
]

theorem screenA294200Block06848_06880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06848 screenA294200Boundary06880 screenA294200Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6848 screenA294200Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06880_06912 : List CellEndpoint := [
  ⟨3764637,4030934⟩,
  ⟨3764564,4030866⟩,
  ⟨3764491,4030798⟩,
  ⟨3764419,4030730⟩,
  ⟨3764346,4030661⟩,
  ⟨3764273,4030593⟩,
  ⟨3764201,4030525⟩,
  ⟨3764128,4030456⟩,
  ⟨3764055,4030388⟩,
  ⟨3763982,4030320⟩,
  ⟨3763910,4030252⟩,
  ⟨3763837,4030184⟩,
  ⟨3763764,4030115⟩,
  ⟨3763692,4030047⟩,
  ⟨3763619,4029979⟩,
  ⟨3763547,4029911⟩,
  ⟨3763474,4029843⟩,
  ⟨3763401,4029774⟩,
  ⟨3763329,4029706⟩,
  ⟨3763256,4029638⟩,
  ⟨3763184,4029570⟩,
  ⟨3763111,4029502⟩,
  ⟨3763038,4029434⟩,
  ⟨3762966,4029366⟩,
  ⟨3762893,4029297⟩,
  ⟨3762821,4029229⟩,
  ⟨3762748,4029161⟩,
  ⟨3762676,4029093⟩,
  ⟨3762603,4029025⟩,
  ⟨3762531,4028957⟩,
  ⟨3762458,4028889⟩,
  ⟨3762386,4028821⟩
]

theorem screenA294200Block06880_06912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06880 screenA294200Boundary06912 screenA294200Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6880 screenA294200Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06912_06944 : List CellEndpoint := [
  ⟨3762313,4028753⟩,
  ⟨3762241,4028685⟩,
  ⟨3762169,4028617⟩,
  ⟨3762096,4028549⟩,
  ⟨3762024,4028481⟩,
  ⟨3761951,4028413⟩,
  ⟨3761879,4028345⟩,
  ⟨3761806,4028277⟩,
  ⟨3761734,4028209⟩,
  ⟨3761662,4028141⟩,
  ⟨3761589,4028073⟩,
  ⟨3761517,4028005⟩,
  ⟨3761445,4027937⟩,
  ⟨3761372,4027869⟩,
  ⟨3761300,4027801⟩,
  ⟨3761228,4027733⟩,
  ⟨3761155,4027665⟩,
  ⟨3761083,4027598⟩,
  ⟨3761011,4027530⟩,
  ⟨3760938,4027462⟩,
  ⟨3760866,4027394⟩,
  ⟨3760794,4027326⟩,
  ⟨3760721,4027258⟩,
  ⟨3760649,4027190⟩,
  ⟨3760577,4027123⟩,
  ⟨3760505,4027055⟩,
  ⟨3760433,4026987⟩,
  ⟨3760360,4026919⟩,
  ⟨3760288,4026851⟩,
  ⟨3760216,4026784⟩,
  ⟨3760144,4026716⟩,
  ⟨3760072,4026648⟩
]

theorem screenA294200Block06912_06944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06912 screenA294200Boundary06944 screenA294200Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6912 screenA294200Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06944_06976 : List CellEndpoint := [
  ⟨3759999,4026580⟩,
  ⟨3759927,4026512⟩,
  ⟨3759855,4026445⟩,
  ⟨3759783,4026377⟩,
  ⟨3759711,4026309⟩,
  ⟨3759639,4026242⟩,
  ⟨3759566,4026174⟩,
  ⟨3759494,4026106⟩,
  ⟨3759422,4026038⟩,
  ⟨3759350,4025971⟩,
  ⟨3759278,4025903⟩,
  ⟨3759206,4025835⟩,
  ⟨3759134,4025768⟩,
  ⟨3759062,4025700⟩,
  ⟨3758990,4025633⟩,
  ⟨3758918,4025565⟩,
  ⟨3758846,4025497⟩,
  ⟨3758774,4025430⟩,
  ⟨3758702,4025362⟩,
  ⟨3758630,4025294⟩,
  ⟨3758558,4025227⟩,
  ⟨3758486,4025159⟩,
  ⟨3758414,4025092⟩,
  ⟨3758342,4025024⟩,
  ⟨3758270,4024957⟩,
  ⟨3758198,4024889⟩,
  ⟨3758126,4024822⟩,
  ⟨3758054,4024754⟩,
  ⟨3757982,4024687⟩,
  ⟨3757910,4024619⟩,
  ⟨3757838,4024552⟩,
  ⟨3757766,4024484⟩
]

theorem screenA294200Block06944_06976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06944 screenA294200Boundary06976 screenA294200Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6944 screenA294200Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06976_07008 : List CellEndpoint := [
  ⟨3757694,4024417⟩,
  ⟨3757623,4024349⟩,
  ⟨3757551,4024282⟩,
  ⟨3757479,4024214⟩,
  ⟨3757407,4024147⟩,
  ⟨3757335,4024079⟩,
  ⟨3757263,4024012⟩,
  ⟨3757191,4023944⟩,
  ⟨3757120,4023877⟩,
  ⟨3757048,4023810⟩,
  ⟨3756976,4023742⟩,
  ⟨3756904,4023675⟩,
  ⟨3756832,4023607⟩,
  ⟨3756761,4023540⟩,
  ⟨3756689,4023473⟩,
  ⟨3756617,4023405⟩,
  ⟨3756545,4023338⟩,
  ⟨3756474,4023271⟩,
  ⟨3756402,4023203⟩,
  ⟨3756330,4023136⟩,
  ⟨3756259,4023069⟩,
  ⟨3756187,4023001⟩,
  ⟨3756115,4022934⟩,
  ⟨3756043,4022867⟩,
  ⟨3755972,4022800⟩,
  ⟨3755900,4022732⟩,
  ⟨3755828,4022665⟩,
  ⟨3755757,4022598⟩,
  ⟨3755685,4022531⟩,
  ⟨3755614,4022463⟩,
  ⟨3755542,4022396⟩,
  ⟨3755470,4022329⟩
]

theorem screenA294200Block06976_07008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06976 screenA294200Boundary07008 screenA294200Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6976 screenA294200Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07008_07040 : List CellEndpoint := [
  ⟨3755399,4022262⟩,
  ⟨3755327,4022195⟩,
  ⟨3755256,4022127⟩,
  ⟨3755184,4022060⟩,
  ⟨3755112,4021993⟩,
  ⟨3755041,4021926⟩,
  ⟨3754969,4021859⟩,
  ⟨3754898,4021792⟩,
  ⟨3754826,4021724⟩,
  ⟨3754755,4021657⟩,
  ⟨3754683,4021590⟩,
  ⟨3754612,4021523⟩,
  ⟨3754540,4021456⟩,
  ⟨3754469,4021389⟩,
  ⟨3754397,4021322⟩,
  ⟨3754326,4021255⟩,
  ⟨3754254,4021188⟩,
  ⟨3754183,4021121⟩,
  ⟨3754111,4021054⟩,
  ⟨3754040,4020987⟩,
  ⟨3753969,4020919⟩,
  ⟨3753897,4020852⟩,
  ⟨3753826,4020785⟩,
  ⟨3753754,4020718⟩,
  ⟨3753683,4020651⟩,
  ⟨3753612,4020584⟩,
  ⟨3753540,4020517⟩,
  ⟨3753469,4020450⟩,
  ⟨3753397,4020384⟩,
  ⟨3753326,4020317⟩,
  ⟨3753255,4020250⟩,
  ⟨3753183,4020183⟩
]

theorem screenA294200Block07008_07040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07008 screenA294200Boundary07040 screenA294200Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7008 screenA294200Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07040_07072 : List CellEndpoint := [
  ⟨3753112,4020116⟩,
  ⟨3753041,4020049⟩,
  ⟨3752970,4019982⟩,
  ⟨3752898,4019915⟩,
  ⟨3752827,4019848⟩,
  ⟨3752756,4019781⟩,
  ⟨3752684,4019714⟩,
  ⟨3752613,4019647⟩,
  ⟨3752542,4019581⟩,
  ⟨3752471,4019514⟩,
  ⟨3752399,4019447⟩,
  ⟨3752328,4019380⟩,
  ⟨3752257,4019313⟩,
  ⟨3752186,4019246⟩,
  ⟨3752115,4019180⟩,
  ⟨3752043,4019113⟩,
  ⟨3751972,4019046⟩,
  ⟨3751901,4018979⟩,
  ⟨3751830,4018912⟩,
  ⟨3751759,4018846⟩,
  ⟨3751688,4018779⟩,
  ⟨3751616,4018712⟩,
  ⟨3751545,4018645⟩,
  ⟨3751474,4018579⟩,
  ⟨3751403,4018512⟩,
  ⟨3751332,4018445⟩,
  ⟨3751261,4018379⟩,
  ⟨3751190,4018312⟩,
  ⟨3751119,4018245⟩,
  ⟨3751048,4018178⟩,
  ⟨3750977,4018112⟩,
  ⟨3750906,4018045⟩
]

theorem screenA294200Block07040_07072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07040 screenA294200Boundary07072 screenA294200Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7040 screenA294200Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07072_07104 : List CellEndpoint := [
  ⟨3750835,4017978⟩,
  ⟨3750764,4017912⟩,
  ⟨3750693,4017845⟩,
  ⟨3750621,4017778⟩,
  ⟨3750550,4017712⟩,
  ⟨3750479,4017645⟩,
  ⟨3750408,4017579⟩,
  ⟨3750337,4017512⟩,
  ⟨3750267,4017445⟩,
  ⟨3750196,4017379⟩,
  ⟨3750125,4017312⟩,
  ⟨3750054,4017246⟩,
  ⟨3749983,4017179⟩,
  ⟨3749912,4017113⟩,
  ⟨3749841,4017046⟩,
  ⟨3749770,4016980⟩,
  ⟨3749699,4016913⟩,
  ⟨3749628,4016846⟩,
  ⟨3749557,4016780⟩,
  ⟨3749486,4016713⟩,
  ⟨3749415,4016647⟩,
  ⟨3749345,4016580⟩,
  ⟨3749274,4016514⟩,
  ⟨3749203,4016448⟩,
  ⟨3749132,4016381⟩,
  ⟨3749061,4016315⟩,
  ⟨3748990,4016248⟩,
  ⟨3748920,4016182⟩,
  ⟨3748849,4016115⟩,
  ⟨3748778,4016049⟩,
  ⟨3748707,4015983⟩,
  ⟨3748636,4015916⟩
]

theorem screenA294200Block07072_07104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07072 screenA294200Boundary07104 screenA294200Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7072 screenA294200Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07104_07136 : List CellEndpoint := [
  ⟨3748566,4015850⟩,
  ⟨3748495,4015783⟩,
  ⟨3748424,4015717⟩,
  ⟨3748353,4015651⟩,
  ⟨3748283,4015584⟩,
  ⟨3748212,4015518⟩,
  ⟨3748141,4015452⟩,
  ⟨3748071,4015385⟩,
  ⟨3748000,4015319⟩,
  ⟨3747929,4015253⟩,
  ⟨3747859,4015186⟩,
  ⟨3747788,4015120⟩,
  ⟨3747717,4015054⟩,
  ⟨3747647,4014987⟩,
  ⟨3747576,4014921⟩,
  ⟨3747505,4014855⟩,
  ⟨3747435,4014789⟩,
  ⟨3747364,4014722⟩,
  ⟨3747293,4014656⟩,
  ⟨3747223,4014590⟩,
  ⟨3747152,4014524⟩,
  ⟨3747082,4014457⟩,
  ⟨3747011,4014391⟩,
  ⟨3746941,4014325⟩,
  ⟨3746870,4014259⟩,
  ⟨3746799,4014193⟩,
  ⟨3746729,4014126⟩,
  ⟨3746658,4014060⟩,
  ⟨3746588,4013994⟩,
  ⟨3746517,4013928⟩,
  ⟨3746447,4013862⟩,
  ⟨3746376,4013796⟩
]

theorem screenA294200Block07104_07136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07104 screenA294200Boundary07136 screenA294200Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7104 screenA294200Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows07136_07168 : List CellEndpoint := [
  ⟨3746306,4013730⟩,
  ⟨3746235,4013663⟩,
  ⟨3746165,4013597⟩,
  ⟨3746094,4013531⟩,
  ⟨3746024,4013465⟩,
  ⟨3745954,4013399⟩,
  ⟨3745883,4013333⟩,
  ⟨3745813,4013267⟩,
  ⟨3745742,4013201⟩,
  ⟨3745672,4013135⟩,
  ⟨3745601,4013069⟩,
  ⟨3745531,4013003⟩,
  ⟨3745461,4012937⟩,
  ⟨3745390,4012871⟩,
  ⟨3745320,4012805⟩,
  ⟨3745250,4012739⟩,
  ⟨3745179,4012673⟩,
  ⟨3745109,4012607⟩,
  ⟨3745039,4012541⟩,
  ⟨3744968,4012475⟩,
  ⟨3744898,4012409⟩,
  ⟨3744828,4012343⟩,
  ⟨3744757,4012277⟩,
  ⟨3744687,4012211⟩,
  ⟨3744617,4012145⟩,
  ⟨3744546,4012079⟩,
  ⟨3744476,4012013⟩,
  ⟨3744406,4011947⟩,
  ⟨3744336,4011881⟩,
  ⟨3744265,4011816⟩,
  ⟨3744195,4011750⟩,
  ⟨3744125,4011684⟩
]

theorem screenA294200Block07136_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07136 screenA294200Boundary07168 screenA294200Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 7136 screenA294200Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06656_06720 : List CellEndpoint := screenA294200Rows06656_06688++screenA294200Rows06688_06720
theorem screenA294200Block06656_06720 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06656 screenA294200Boundary06720 screenA294200Rows06656_06720 :=
  screenA294200Block06656_06688.append screenA294200Block06688_06720

def screenA294200Rows06720_06784 : List CellEndpoint := screenA294200Rows06720_06752++screenA294200Rows06752_06784
theorem screenA294200Block06720_06784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06720 screenA294200Boundary06784 screenA294200Rows06720_06784 :=
  screenA294200Block06720_06752.append screenA294200Block06752_06784

def screenA294200Rows06656_06784 : List CellEndpoint := screenA294200Rows06656_06720++screenA294200Rows06720_06784
theorem screenA294200Block06656_06784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06656 screenA294200Boundary06784 screenA294200Rows06656_06784 :=
  screenA294200Block06656_06720.append screenA294200Block06720_06784

def screenA294200Rows06784_06848 : List CellEndpoint := screenA294200Rows06784_06816++screenA294200Rows06816_06848
theorem screenA294200Block06784_06848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06784 screenA294200Boundary06848 screenA294200Rows06784_06848 :=
  screenA294200Block06784_06816.append screenA294200Block06816_06848

def screenA294200Rows06848_06912 : List CellEndpoint := screenA294200Rows06848_06880++screenA294200Rows06880_06912
theorem screenA294200Block06848_06912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06848 screenA294200Boundary06912 screenA294200Rows06848_06912 :=
  screenA294200Block06848_06880.append screenA294200Block06880_06912

def screenA294200Rows06784_06912 : List CellEndpoint := screenA294200Rows06784_06848++screenA294200Rows06848_06912
theorem screenA294200Block06784_06912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06784 screenA294200Boundary06912 screenA294200Rows06784_06912 :=
  screenA294200Block06784_06848.append screenA294200Block06848_06912

def screenA294200Rows06656_06912 : List CellEndpoint := screenA294200Rows06656_06784++screenA294200Rows06784_06912
theorem screenA294200Block06656_06912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06656 screenA294200Boundary06912 screenA294200Rows06656_06912 :=
  screenA294200Block06656_06784.append screenA294200Block06784_06912

def screenA294200Rows06912_06976 : List CellEndpoint := screenA294200Rows06912_06944++screenA294200Rows06944_06976
theorem screenA294200Block06912_06976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06912 screenA294200Boundary06976 screenA294200Rows06912_06976 :=
  screenA294200Block06912_06944.append screenA294200Block06944_06976

def screenA294200Rows06976_07040 : List CellEndpoint := screenA294200Rows06976_07008++screenA294200Rows07008_07040
theorem screenA294200Block06976_07040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06976 screenA294200Boundary07040 screenA294200Rows06976_07040 :=
  screenA294200Block06976_07008.append screenA294200Block07008_07040

def screenA294200Rows06912_07040 : List CellEndpoint := screenA294200Rows06912_06976++screenA294200Rows06976_07040
theorem screenA294200Block06912_07040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06912 screenA294200Boundary07040 screenA294200Rows06912_07040 :=
  screenA294200Block06912_06976.append screenA294200Block06976_07040

def screenA294200Rows07040_07104 : List CellEndpoint := screenA294200Rows07040_07072++screenA294200Rows07072_07104
theorem screenA294200Block07040_07104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07040 screenA294200Boundary07104 screenA294200Rows07040_07104 :=
  screenA294200Block07040_07072.append screenA294200Block07072_07104

def screenA294200Rows07104_07168 : List CellEndpoint := screenA294200Rows07104_07136++screenA294200Rows07136_07168
theorem screenA294200Block07104_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07104 screenA294200Boundary07168 screenA294200Rows07104_07168 :=
  screenA294200Block07104_07136.append screenA294200Block07136_07168

def screenA294200Rows07040_07168 : List CellEndpoint := screenA294200Rows07040_07104++screenA294200Rows07104_07168
theorem screenA294200Block07040_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary07040 screenA294200Boundary07168 screenA294200Rows07040_07168 :=
  screenA294200Block07040_07104.append screenA294200Block07104_07168

def screenA294200Rows06912_07168 : List CellEndpoint := screenA294200Rows06912_07040++screenA294200Rows07040_07168
theorem screenA294200Block06912_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06912 screenA294200Boundary07168 screenA294200Rows06912_07168 :=
  screenA294200Block06912_07040.append screenA294200Block07040_07168

def screenA294200Rows06656_07168 : List CellEndpoint := screenA294200Rows06656_06912++screenA294200Rows06912_07168
theorem screenA294200Block06656_07168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06656 screenA294200Boundary07168 screenA294200Rows06656_07168 :=
  screenA294200Block06656_06912.append screenA294200Block06912_07168

end V8.RealModel.ScreenGrid
