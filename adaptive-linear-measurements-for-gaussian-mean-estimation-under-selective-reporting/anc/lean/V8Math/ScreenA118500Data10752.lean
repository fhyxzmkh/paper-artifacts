import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows10752_10784 : List CellEndpoint := [
  ⟨3269220,3571731⟩,
  ⟨3269166,3571683⟩,
  ⟨3269112,3571634⟩,
  ⟨3269058,3571585⟩,
  ⟨3269004,3571537⟩,
  ⟨3268950,3571488⟩,
  ⟨3268896,3571439⟩,
  ⟨3268842,3571390⟩,
  ⟨3268788,3571342⟩,
  ⟨3268734,3571293⟩,
  ⟨3268680,3571244⟩,
  ⟨3268626,3571196⟩,
  ⟨3268572,3571147⟩,
  ⟨3268518,3571098⟩,
  ⟨3268464,3571050⟩,
  ⟨3268410,3571001⟩,
  ⟨3268356,3570953⟩,
  ⟨3268302,3570904⟩,
  ⟨3268248,3570855⟩,
  ⟨3268194,3570807⟩,
  ⟨3268140,3570758⟩,
  ⟨3268086,3570709⟩,
  ⟨3268032,3570661⟩,
  ⟨3267978,3570612⟩,
  ⟨3267924,3570564⟩,
  ⟨3267870,3570515⟩,
  ⟨3267816,3570466⟩,
  ⟨3267762,3570418⟩,
  ⟨3267708,3570369⟩,
  ⟨3267654,3570321⟩,
  ⟨3267601,3570272⟩,
  ⟨3267547,3570223⟩
]

theorem screenA118500Block10752_10784 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10752 screenA118500Boundary10784 screenA118500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10752 screenA118500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10784_10816 : List CellEndpoint := [
  ⟨3267493,3570175⟩,
  ⟨3267439,3570126⟩,
  ⟨3267385,3570078⟩,
  ⟨3267331,3570029⟩,
  ⟨3267277,3569980⟩,
  ⟨3267223,3569932⟩,
  ⟨3267169,3569883⟩,
  ⟨3267116,3569835⟩,
  ⟨3267062,3569786⟩,
  ⟨3267008,3569738⟩,
  ⟨3266954,3569689⟩,
  ⟨3266900,3569641⟩,
  ⟨3266846,3569592⟩,
  ⟨3266792,3569544⟩,
  ⟨3266738,3569495⟩,
  ⟨3266685,3569447⟩,
  ⟨3266631,3569398⟩,
  ⟨3266577,3569349⟩,
  ⟨3266523,3569301⟩,
  ⟨3266469,3569252⟩,
  ⟨3266415,3569204⟩,
  ⟨3266362,3569155⟩,
  ⟨3266308,3569107⟩,
  ⟨3266254,3569058⟩,
  ⟨3266200,3569010⟩,
  ⟨3266146,3568961⟩,
  ⟨3266093,3568913⟩,
  ⟨3266039,3568865⟩,
  ⟨3265985,3568816⟩,
  ⟨3265931,3568768⟩,
  ⟨3265877,3568719⟩,
  ⟨3265824,3568671⟩
]

theorem screenA118500Block10784_10816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10784 screenA118500Boundary10816 screenA118500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10784 screenA118500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10816_10848 : List CellEndpoint := [
  ⟨3265770,3568622⟩,
  ⟨3265716,3568574⟩,
  ⟨3265662,3568525⟩,
  ⟨3265608,3568477⟩,
  ⟨3265555,3568428⟩,
  ⟨3265501,3568380⟩,
  ⟨3265447,3568332⟩,
  ⟨3265393,3568283⟩,
  ⟨3265340,3568235⟩,
  ⟨3265286,3568186⟩,
  ⟨3265232,3568138⟩,
  ⟨3265178,3568089⟩,
  ⟨3265125,3568041⟩,
  ⟨3265071,3567993⟩,
  ⟨3265017,3567944⟩,
  ⟨3264963,3567896⟩,
  ⟨3264910,3567847⟩,
  ⟨3264856,3567799⟩,
  ⟨3264802,3567751⟩,
  ⟨3264749,3567702⟩,
  ⟨3264695,3567654⟩,
  ⟨3264641,3567606⟩,
  ⟨3264587,3567557⟩,
  ⟨3264534,3567509⟩,
  ⟨3264480,3567460⟩,
  ⟨3264426,3567412⟩,
  ⟨3264373,3567364⟩,
  ⟨3264319,3567315⟩,
  ⟨3264265,3567267⟩,
  ⟨3264212,3567219⟩,
  ⟨3264158,3567170⟩,
  ⟨3264104,3567122⟩
]

theorem screenA118500Block10816_10848 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10816 screenA118500Boundary10848 screenA118500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10816 screenA118500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10848_10880 : List CellEndpoint := [
  ⟨3264051,3567074⟩,
  ⟨3263997,3567025⟩,
  ⟨3263943,3566977⟩,
  ⟨3263890,3566929⟩,
  ⟨3263836,3566880⟩,
  ⟨3263782,3566832⟩,
  ⟨3263729,3566784⟩,
  ⟨3263675,3566735⟩,
  ⟨3263621,3566687⟩,
  ⟨3263568,3566639⟩,
  ⟨3263514,3566591⟩,
  ⟨3263461,3566542⟩,
  ⟨3263407,3566494⟩,
  ⟨3263353,3566446⟩,
  ⟨3263300,3566397⟩,
  ⟨3263246,3566349⟩,
  ⟨3263192,3566301⟩,
  ⟨3263139,3566253⟩,
  ⟨3263085,3566204⟩,
  ⟨3263032,3566156⟩,
  ⟨3262978,3566108⟩,
  ⟨3262925,3566060⟩,
  ⟨3262871,3566011⟩,
  ⟨3262817,3565963⟩,
  ⟨3262764,3565915⟩,
  ⟨3262710,3565867⟩,
  ⟨3262657,3565818⟩,
  ⟨3262603,3565770⟩,
  ⟨3262550,3565722⟩,
  ⟨3262496,3565674⟩,
  ⟨3262442,3565625⟩,
  ⟨3262389,3565577⟩
]

theorem screenA118500Block10848_10880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10848 screenA118500Boundary10880 screenA118500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10848 screenA118500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10880_10912 : List CellEndpoint := [
  ⟨3262335,3565529⟩,
  ⟨3262282,3565481⟩,
  ⟨3262228,3565433⟩,
  ⟨3262175,3565384⟩,
  ⟨3262121,3565336⟩,
  ⟨3262068,3565288⟩,
  ⟨3262014,3565240⟩,
  ⟨3261961,3565192⟩,
  ⟨3261907,3565144⟩,
  ⟨3261854,3565095⟩,
  ⟨3261800,3565047⟩,
  ⟨3261747,3564999⟩,
  ⟨3261693,3564951⟩,
  ⟨3261640,3564903⟩,
  ⟨3261586,3564855⟩,
  ⟨3261533,3564806⟩,
  ⟨3261479,3564758⟩,
  ⟨3261426,3564710⟩,
  ⟨3261372,3564662⟩,
  ⟨3261319,3564614⟩,
  ⟨3261265,3564566⟩,
  ⟨3261212,3564518⟩,
  ⟨3261159,3564469⟩,
  ⟨3261105,3564421⟩,
  ⟨3261052,3564373⟩,
  ⟨3260998,3564325⟩,
  ⟨3260945,3564277⟩,
  ⟨3260891,3564229⟩,
  ⟨3260838,3564181⟩,
  ⟨3260784,3564133⟩,
  ⟨3260731,3564085⟩,
  ⟨3260678,3564036⟩
]

theorem screenA118500Block10880_10912 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10880 screenA118500Boundary10912 screenA118500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10880 screenA118500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10912_10944 : List CellEndpoint := [
  ⟨3260624,3563988⟩,
  ⟨3260571,3563940⟩,
  ⟨3260517,3563892⟩,
  ⟨3260464,3563844⟩,
  ⟨3260411,3563796⟩,
  ⟨3260357,3563748⟩,
  ⟨3260304,3563700⟩,
  ⟨3260250,3563652⟩,
  ⟨3260197,3563604⟩,
  ⟨3260144,3563556⟩,
  ⟨3260090,3563508⟩,
  ⟨3260037,3563460⟩,
  ⟨3259983,3563412⟩,
  ⟨3259930,3563364⟩,
  ⟨3259877,3563316⟩,
  ⟨3259823,3563268⟩,
  ⟨3259770,3563220⟩,
  ⟨3259717,3563172⟩,
  ⟨3259663,3563124⟩,
  ⟨3259610,3563076⟩,
  ⟨3259557,3563028⟩,
  ⟨3259503,3562980⟩,
  ⟨3259450,3562931⟩,
  ⟨3259396,3562884⟩,
  ⟨3259343,3562836⟩,
  ⟨3259290,3562788⟩,
  ⟨3259236,3562740⟩,
  ⟨3259183,3562692⟩,
  ⟨3259130,3562644⟩,
  ⟨3259076,3562596⟩,
  ⟨3259023,3562548⟩,
  ⟨3258970,3562500⟩
]

theorem screenA118500Block10912_10944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10912 screenA118500Boundary10944 screenA118500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10912 screenA118500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10944_10976 : List CellEndpoint := [
  ⟨3258917,3562452⟩,
  ⟨3258863,3562404⟩,
  ⟨3258810,3562356⟩,
  ⟨3258757,3562308⟩,
  ⟨3258703,3562260⟩,
  ⟨3258650,3562212⟩,
  ⟨3258597,3562164⟩,
  ⟨3258543,3562116⟩,
  ⟨3258490,3562068⟩,
  ⟨3258437,3562020⟩,
  ⟨3258384,3561972⟩,
  ⟨3258330,3561924⟩,
  ⟨3258277,3561876⟩,
  ⟨3258224,3561829⟩,
  ⟨3258171,3561781⟩,
  ⟨3258117,3561733⟩,
  ⟨3258064,3561685⟩,
  ⟨3258011,3561637⟩,
  ⟨3257958,3561589⟩,
  ⟨3257904,3561541⟩,
  ⟨3257851,3561493⟩,
  ⟨3257798,3561445⟩,
  ⟨3257745,3561397⟩,
  ⟨3257691,3561350⟩,
  ⟨3257638,3561302⟩,
  ⟨3257585,3561254⟩,
  ⟨3257532,3561206⟩,
  ⟨3257479,3561158⟩,
  ⟨3257425,3561110⟩,
  ⟨3257372,3561062⟩,
  ⟨3257319,3561015⟩,
  ⟨3257266,3560967⟩
]

theorem screenA118500Block10944_10976 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10944 screenA118500Boundary10976 screenA118500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10944 screenA118500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10976_11008 : List CellEndpoint := [
  ⟨3257213,3560919⟩,
  ⟨3257159,3560871⟩,
  ⟨3257106,3560823⟩,
  ⟨3257053,3560775⟩,
  ⟨3257000,3560728⟩,
  ⟨3256947,3560680⟩,
  ⟨3256894,3560632⟩,
  ⟨3256840,3560584⟩,
  ⟨3256787,3560536⟩,
  ⟨3256734,3560488⟩,
  ⟨3256681,3560441⟩,
  ⟨3256628,3560393⟩,
  ⟨3256575,3560345⟩,
  ⟨3256522,3560297⟩,
  ⟨3256469,3560249⟩,
  ⟨3256415,3560202⟩,
  ⟨3256362,3560154⟩,
  ⟨3256309,3560106⟩,
  ⟨3256256,3560058⟩,
  ⟨3256203,3560011⟩,
  ⟨3256150,3559963⟩,
  ⟨3256097,3559915⟩,
  ⟨3256044,3559867⟩,
  ⟨3255991,3559820⟩,
  ⟨3255937,3559772⟩,
  ⟨3255884,3559724⟩,
  ⟨3255831,3559676⟩,
  ⟨3255778,3559629⟩,
  ⟨3255725,3559581⟩,
  ⟨3255672,3559533⟩,
  ⟨3255619,3559485⟩,
  ⟨3255566,3559438⟩
]

theorem screenA118500Block10976_11008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10976 screenA118500Boundary11008 screenA118500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 10976 screenA118500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11008_11040 : List CellEndpoint := [
  ⟨3255513,3559390⟩,
  ⟨3255460,3559342⟩,
  ⟨3255407,3559295⟩,
  ⟨3255354,3559247⟩,
  ⟨3255301,3559199⟩,
  ⟨3255248,3559151⟩,
  ⟨3255194,3559104⟩,
  ⟨3255141,3559056⟩,
  ⟨3255088,3559008⟩,
  ⟨3255035,3558961⟩,
  ⟨3254982,3558913⟩,
  ⟨3254929,3558865⟩,
  ⟨3254876,3558818⟩,
  ⟨3254823,3558770⟩,
  ⟨3254770,3558722⟩,
  ⟨3254717,3558675⟩,
  ⟨3254664,3558627⟩,
  ⟨3254611,3558579⟩,
  ⟨3254558,3558532⟩,
  ⟨3254505,3558484⟩,
  ⟨3254452,3558436⟩,
  ⟨3254399,3558389⟩,
  ⟨3254346,3558341⟩,
  ⟨3254293,3558293⟩,
  ⟨3254240,3558246⟩,
  ⟨3254187,3558198⟩,
  ⟨3254134,3558151⟩,
  ⟨3254081,3558103⟩,
  ⟨3254029,3558055⟩,
  ⟨3253976,3558008⟩,
  ⟨3253923,3557960⟩,
  ⟨3253870,3557912⟩
]

theorem screenA118500Block11008_11040 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11008 screenA118500Boundary11040 screenA118500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11008 screenA118500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11040_11072 : List CellEndpoint := [
  ⟨3253817,3557865⟩,
  ⟨3253764,3557817⟩,
  ⟨3253711,3557770⟩,
  ⟨3253658,3557722⟩,
  ⟨3253605,3557675⟩,
  ⟨3253552,3557627⟩,
  ⟨3253499,3557579⟩,
  ⟨3253446,3557532⟩,
  ⟨3253393,3557484⟩,
  ⟨3253340,3557437⟩,
  ⟨3253288,3557389⟩,
  ⟨3253235,3557342⟩,
  ⟨3253182,3557294⟩,
  ⟨3253129,3557246⟩,
  ⟨3253076,3557199⟩,
  ⟨3253023,3557151⟩,
  ⟨3252970,3557104⟩,
  ⟨3252917,3557056⟩,
  ⟨3252864,3557009⟩,
  ⟨3252811,3556961⟩,
  ⟨3252759,3556914⟩,
  ⟨3252706,3556866⟩,
  ⟨3252653,3556819⟩,
  ⟨3252600,3556771⟩,
  ⟨3252547,3556724⟩,
  ⟨3252494,3556676⟩,
  ⟨3252441,3556629⟩,
  ⟨3252388,3556581⟩,
  ⟨3252336,3556534⟩,
  ⟨3252283,3556486⟩,
  ⟨3252230,3556439⟩,
  ⟨3252177,3556391⟩
]

theorem screenA118500Block11040_11072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11040 screenA118500Boundary11072 screenA118500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11040 screenA118500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11072_11104 : List CellEndpoint := [
  ⟨3252124,3556344⟩,
  ⟨3252071,3556296⟩,
  ⟨3252019,3556249⟩,
  ⟨3251966,3556201⟩,
  ⟨3251913,3556154⟩,
  ⟨3251860,3556106⟩,
  ⟨3251807,3556059⟩,
  ⟨3251755,3556011⟩,
  ⟨3251702,3555964⟩,
  ⟨3251649,3555916⟩,
  ⟨3251596,3555869⟩,
  ⟨3251543,3555822⟩,
  ⟨3251491,3555774⟩,
  ⟨3251438,3555727⟩,
  ⟨3251385,3555679⟩,
  ⟨3251332,3555632⟩,
  ⟨3251279,3555584⟩,
  ⟨3251227,3555537⟩,
  ⟨3251174,3555490⟩,
  ⟨3251121,3555442⟩,
  ⟨3251068,3555395⟩,
  ⟨3251016,3555347⟩,
  ⟨3250963,3555300⟩,
  ⟨3250910,3555253⟩,
  ⟨3250857,3555205⟩,
  ⟨3250805,3555158⟩,
  ⟨3250752,3555110⟩,
  ⟨3250699,3555063⟩,
  ⟨3250646,3555016⟩,
  ⟨3250594,3554968⟩,
  ⟨3250541,3554921⟩,
  ⟨3250488,3554874⟩
]

theorem screenA118500Block11072_11104 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11072 screenA118500Boundary11104 screenA118500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11072 screenA118500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11104_11136 : List CellEndpoint := [
  ⟨3250435,3554826⟩,
  ⟨3250383,3554779⟩,
  ⟨3250330,3554732⟩,
  ⟨3250277,3554684⟩,
  ⟨3250225,3554637⟩,
  ⟨3250172,3554589⟩,
  ⟨3250119,3554542⟩,
  ⟨3250067,3554495⟩,
  ⟨3250014,3554447⟩,
  ⟨3249961,3554400⟩,
  ⟨3249908,3554353⟩,
  ⟨3249856,3554305⟩,
  ⟨3249803,3554258⟩,
  ⟨3249750,3554211⟩,
  ⟨3249698,3554164⟩,
  ⟨3249645,3554116⟩,
  ⟨3249592,3554069⟩,
  ⟨3249540,3554022⟩,
  ⟨3249487,3553974⟩,
  ⟨3249435,3553927⟩,
  ⟨3249382,3553880⟩,
  ⟨3249329,3553832⟩,
  ⟨3249277,3553785⟩,
  ⟨3249224,3553738⟩,
  ⟨3249171,3553691⟩,
  ⟨3249119,3553643⟩,
  ⟨3249066,3553596⟩,
  ⟨3249014,3553549⟩,
  ⟨3248961,3553502⟩,
  ⟨3248908,3553454⟩,
  ⟨3248856,3553407⟩,
  ⟨3248803,3553360⟩
]

theorem screenA118500Block11104_11136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11104 screenA118500Boundary11136 screenA118500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11104 screenA118500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11136_11168 : List CellEndpoint := [
  ⟨3248750,3553313⟩,
  ⟨3248698,3553265⟩,
  ⟨3248645,3553218⟩,
  ⟨3248593,3553171⟩,
  ⟨3248540,3553124⟩,
  ⟨3248488,3553076⟩,
  ⟨3248435,3553029⟩,
  ⟨3248382,3552982⟩,
  ⟨3248330,3552935⟩,
  ⟨3248277,3552888⟩,
  ⟨3248225,3552840⟩,
  ⟨3248172,3552793⟩,
  ⟨3248120,3552746⟩,
  ⟨3248067,3552699⟩,
  ⟨3248015,3552652⟩,
  ⟨3247962,3552604⟩,
  ⟨3247909,3552557⟩,
  ⟨3247857,3552510⟩,
  ⟨3247804,3552463⟩,
  ⟨3247752,3552416⟩,
  ⟨3247699,3552369⟩,
  ⟨3247647,3552321⟩,
  ⟨3247594,3552274⟩,
  ⟨3247542,3552227⟩,
  ⟨3247489,3552180⟩,
  ⟨3247437,3552133⟩,
  ⟨3247384,3552086⟩,
  ⟨3247332,3552038⟩,
  ⟨3247279,3551991⟩,
  ⟨3247227,3551944⟩,
  ⟨3247174,3551897⟩,
  ⟨3247122,3551850⟩
]

theorem screenA118500Block11136_11168 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11136 screenA118500Boundary11168 screenA118500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11136 screenA118500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11168_11200 : List CellEndpoint := [
  ⟨3247069,3551803⟩,
  ⟨3247017,3551756⟩,
  ⟨3246964,3551709⟩,
  ⟨3246912,3551661⟩,
  ⟨3246859,3551614⟩,
  ⟨3246807,3551567⟩,
  ⟨3246754,3551520⟩,
  ⟨3246702,3551473⟩,
  ⟨3246650,3551426⟩,
  ⟨3246597,3551379⟩,
  ⟨3246545,3551332⟩,
  ⟨3246492,3551285⟩,
  ⟨3246440,3551238⟩,
  ⟨3246387,3551190⟩,
  ⟨3246335,3551143⟩,
  ⟨3246282,3551096⟩,
  ⟨3246230,3551049⟩,
  ⟨3246178,3551002⟩,
  ⟨3246125,3550955⟩,
  ⟨3246073,3550908⟩,
  ⟨3246020,3550861⟩,
  ⟨3245968,3550814⟩,
  ⟨3245915,3550767⟩,
  ⟨3245863,3550720⟩,
  ⟨3245811,3550673⟩,
  ⟨3245758,3550626⟩,
  ⟨3245706,3550579⟩,
  ⟨3245653,3550532⟩,
  ⟨3245601,3550485⟩,
  ⟨3245549,3550438⟩,
  ⟨3245496,3550391⟩,
  ⟨3245444,3550344⟩
]

theorem screenA118500Block11168_11200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11168 screenA118500Boundary11200 screenA118500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11168 screenA118500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11200_11232 : List CellEndpoint := [
  ⟨3245392,3550297⟩,
  ⟨3245339,3550250⟩,
  ⟨3245287,3550203⟩,
  ⟨3245234,3550156⟩,
  ⟨3245182,3550109⟩,
  ⟨3245130,3550062⟩,
  ⟨3245077,3550015⟩,
  ⟨3245025,3549968⟩,
  ⟨3244973,3549921⟩,
  ⟨3244920,3549874⟩,
  ⟨3244868,3549827⟩,
  ⟨3244816,3549780⟩,
  ⟨3244763,3549733⟩,
  ⟨3244711,3549686⟩,
  ⟨3244659,3549639⟩,
  ⟨3244606,3549592⟩,
  ⟨3244554,3549545⟩,
  ⟨3244502,3549498⟩,
  ⟨3244449,3549451⟩,
  ⟨3244397,3549404⟩,
  ⟨3244345,3549357⟩,
  ⟨3244292,3549310⟩,
  ⟨3244240,3549263⟩,
  ⟨3244188,3549216⟩,
  ⟨3244136,3549170⟩,
  ⟨3244083,3549123⟩,
  ⟨3244031,3549076⟩,
  ⟨3243979,3549029⟩,
  ⟨3243926,3548982⟩,
  ⟨3243874,3548935⟩,
  ⟨3243822,3548888⟩,
  ⟨3243770,3548841⟩
]

theorem screenA118500Block11200_11232 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11200 screenA118500Boundary11232 screenA118500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11200 screenA118500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11232_11264 : List CellEndpoint := [
  ⟨3243717,3548794⟩,
  ⟨3243665,3548747⟩,
  ⟨3243613,3548701⟩,
  ⟨3243561,3548654⟩,
  ⟨3243508,3548607⟩,
  ⟨3243456,3548560⟩,
  ⟨3243404,3548513⟩,
  ⟨3243352,3548466⟩,
  ⟨3243300,3548419⟩,
  ⟨3243247,3548372⟩,
  ⟨3243195,3548326⟩,
  ⟨3243143,3548279⟩,
  ⟨3243091,3548232⟩,
  ⟨3243038,3548185⟩,
  ⟨3242986,3548138⟩,
  ⟨3242934,3548091⟩,
  ⟨3242882,3548045⟩,
  ⟨3242830,3547998⟩,
  ⟨3242777,3547951⟩,
  ⟨3242725,3547904⟩,
  ⟨3242673,3547857⟩,
  ⟨3242621,3547810⟩,
  ⟨3242569,3547764⟩,
  ⟨3242517,3547717⟩,
  ⟨3242464,3547670⟩,
  ⟨3242412,3547623⟩,
  ⟨3242360,3547576⟩,
  ⟨3242308,3547530⟩,
  ⟨3242256,3547483⟩,
  ⟨3242204,3547436⟩,
  ⟨3242151,3547389⟩,
  ⟨3242099,3547342⟩
]

theorem screenA118500Block11232_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11232 screenA118500Boundary11264 screenA118500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11232 screenA118500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows10752_10816 : List CellEndpoint := screenA118500Rows10752_10784++screenA118500Rows10784_10816
theorem screenA118500Block10752_10816 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10752 screenA118500Boundary10816 screenA118500Rows10752_10816 :=
  screenA118500Block10752_10784.append screenA118500Block10784_10816

def screenA118500Rows10816_10880 : List CellEndpoint := screenA118500Rows10816_10848++screenA118500Rows10848_10880
theorem screenA118500Block10816_10880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10816 screenA118500Boundary10880 screenA118500Rows10816_10880 :=
  screenA118500Block10816_10848.append screenA118500Block10848_10880

def screenA118500Rows10752_10880 : List CellEndpoint := screenA118500Rows10752_10816++screenA118500Rows10816_10880
theorem screenA118500Block10752_10880 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10752 screenA118500Boundary10880 screenA118500Rows10752_10880 :=
  screenA118500Block10752_10816.append screenA118500Block10816_10880

def screenA118500Rows10880_10944 : List CellEndpoint := screenA118500Rows10880_10912++screenA118500Rows10912_10944
theorem screenA118500Block10880_10944 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10880 screenA118500Boundary10944 screenA118500Rows10880_10944 :=
  screenA118500Block10880_10912.append screenA118500Block10912_10944

def screenA118500Rows10944_11008 : List CellEndpoint := screenA118500Rows10944_10976++screenA118500Rows10976_11008
theorem screenA118500Block10944_11008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10944 screenA118500Boundary11008 screenA118500Rows10944_11008 :=
  screenA118500Block10944_10976.append screenA118500Block10976_11008

def screenA118500Rows10880_11008 : List CellEndpoint := screenA118500Rows10880_10944++screenA118500Rows10944_11008
theorem screenA118500Block10880_11008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10880 screenA118500Boundary11008 screenA118500Rows10880_11008 :=
  screenA118500Block10880_10944.append screenA118500Block10944_11008

def screenA118500Rows10752_11008 : List CellEndpoint := screenA118500Rows10752_10880++screenA118500Rows10880_11008
theorem screenA118500Block10752_11008 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10752 screenA118500Boundary11008 screenA118500Rows10752_11008 :=
  screenA118500Block10752_10880.append screenA118500Block10880_11008

def screenA118500Rows11008_11072 : List CellEndpoint := screenA118500Rows11008_11040++screenA118500Rows11040_11072
theorem screenA118500Block11008_11072 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11008 screenA118500Boundary11072 screenA118500Rows11008_11072 :=
  screenA118500Block11008_11040.append screenA118500Block11040_11072

def screenA118500Rows11072_11136 : List CellEndpoint := screenA118500Rows11072_11104++screenA118500Rows11104_11136
theorem screenA118500Block11072_11136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11072 screenA118500Boundary11136 screenA118500Rows11072_11136 :=
  screenA118500Block11072_11104.append screenA118500Block11104_11136

def screenA118500Rows11008_11136 : List CellEndpoint := screenA118500Rows11008_11072++screenA118500Rows11072_11136
theorem screenA118500Block11008_11136 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11008 screenA118500Boundary11136 screenA118500Rows11008_11136 :=
  screenA118500Block11008_11072.append screenA118500Block11072_11136

def screenA118500Rows11136_11200 : List CellEndpoint := screenA118500Rows11136_11168++screenA118500Rows11168_11200
theorem screenA118500Block11136_11200 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11136 screenA118500Boundary11200 screenA118500Rows11136_11200 :=
  screenA118500Block11136_11168.append screenA118500Block11168_11200

def screenA118500Rows11200_11264 : List CellEndpoint := screenA118500Rows11200_11232++screenA118500Rows11232_11264
theorem screenA118500Block11200_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11200 screenA118500Boundary11264 screenA118500Rows11200_11264 :=
  screenA118500Block11200_11232.append screenA118500Block11232_11264

def screenA118500Rows11136_11264 : List CellEndpoint := screenA118500Rows11136_11200++screenA118500Rows11200_11264
theorem screenA118500Block11136_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11136 screenA118500Boundary11264 screenA118500Rows11136_11264 :=
  screenA118500Block11136_11200.append screenA118500Block11200_11264

def screenA118500Rows11008_11264 : List CellEndpoint := screenA118500Rows11008_11136++screenA118500Rows11136_11264
theorem screenA118500Block11008_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11008 screenA118500Boundary11264 screenA118500Rows11008_11264 :=
  screenA118500Block11008_11136.append screenA118500Block11136_11264

def screenA118500Rows10752_11264 : List CellEndpoint := screenA118500Rows10752_11008++screenA118500Rows11008_11264
theorem screenA118500Block10752_11264 : GridCertificateBlock screenA118500Parameters screenA118500Boundary10752 screenA118500Boundary11264 screenA118500Rows10752_11264 :=
  screenA118500Block10752_11008.append screenA118500Block11008_11264

end V8.RealModel.ScreenGrid
