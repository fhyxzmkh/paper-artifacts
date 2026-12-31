import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows10752_10784 : List CellEndpoint := [
  ⟨3386742,3680376⟩,
  ⟨3386690,3680328⟩,
  ⟨3386637,3680281⟩,
  ⟨3386585,3680233⟩,
  ⟨3386533,3680186⟩,
  ⟨3386481,3680138⟩,
  ⟨3386428,3680091⟩,
  ⟨3386376,3680044⟩,
  ⟨3386324,3679996⟩,
  ⟨3386272,3679949⟩,
  ⟨3386220,3679901⟩,
  ⟨3386167,3679854⟩,
  ⟨3386115,3679807⟩,
  ⟨3386063,3679759⟩,
  ⟨3386011,3679712⟩,
  ⟨3385958,3679665⟩,
  ⟨3385906,3679617⟩,
  ⟨3385854,3679570⟩,
  ⟨3385802,3679522⟩,
  ⟨3385750,3679475⟩,
  ⟨3385698,3679428⟩,
  ⟨3385645,3679380⟩,
  ⟨3385593,3679333⟩,
  ⟨3385541,3679286⟩,
  ⟨3385489,3679238⟩,
  ⟨3385437,3679191⟩,
  ⟨3385384,3679144⟩,
  ⟨3385332,3679096⟩,
  ⟨3385280,3679049⟩,
  ⟨3385228,3679002⟩,
  ⟨3385176,3678954⟩,
  ⟨3385124,3678907⟩
]

theorem screenA175400Block10752_10784 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10752 screenA175400Boundary10784 screenA175400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10752 screenA175400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10784_10816 : List CellEndpoint := [
  ⟨3385072,3678860⟩,
  ⟨3385019,3678812⟩,
  ⟨3384967,3678765⟩,
  ⟨3384915,3678718⟩,
  ⟨3384863,3678671⟩,
  ⟨3384811,3678623⟩,
  ⟨3384759,3678576⟩,
  ⟨3384707,3678529⟩,
  ⟨3384655,3678481⟩,
  ⟨3384603,3678434⟩,
  ⟨3384550,3678387⟩,
  ⟨3384498,3678340⟩,
  ⟨3384446,3678292⟩,
  ⟨3384394,3678245⟩,
  ⟨3384342,3678198⟩,
  ⟨3384290,3678151⟩,
  ⟨3384238,3678103⟩,
  ⟨3384186,3678056⟩,
  ⟨3384134,3678009⟩,
  ⟨3384082,3677962⟩,
  ⟨3384030,3677914⟩,
  ⟨3383978,3677867⟩,
  ⟨3383926,3677820⟩,
  ⟨3383873,3677773⟩,
  ⟨3383821,3677726⟩,
  ⟨3383769,3677678⟩,
  ⟨3383717,3677631⟩,
  ⟨3383665,3677584⟩,
  ⟨3383613,3677537⟩,
  ⟨3383561,3677489⟩,
  ⟨3383509,3677442⟩,
  ⟨3383457,3677395⟩
]

theorem screenA175400Block10784_10816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10784 screenA175400Boundary10816 screenA175400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10784 screenA175400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10816_10848 : List CellEndpoint := [
  ⟨3383405,3677348⟩,
  ⟨3383353,3677301⟩,
  ⟨3383301,3677254⟩,
  ⟨3383249,3677206⟩,
  ⟨3383197,3677159⟩,
  ⟨3383145,3677112⟩,
  ⟨3383093,3677065⟩,
  ⟨3383041,3677018⟩,
  ⟨3382989,3676971⟩,
  ⟨3382937,3676923⟩,
  ⟨3382885,3676876⟩,
  ⟨3382833,3676829⟩,
  ⟨3382781,3676782⟩,
  ⟨3382729,3676735⟩,
  ⟨3382677,3676688⟩,
  ⟨3382625,3676641⟩,
  ⟨3382573,3676593⟩,
  ⟨3382522,3676546⟩,
  ⟨3382470,3676499⟩,
  ⟨3382418,3676452⟩,
  ⟨3382366,3676405⟩,
  ⟨3382314,3676358⟩,
  ⟨3382262,3676311⟩,
  ⟨3382210,3676264⟩,
  ⟨3382158,3676217⟩,
  ⟨3382106,3676170⟩,
  ⟨3382054,3676122⟩,
  ⟨3382002,3676075⟩,
  ⟨3381950,3676028⟩,
  ⟨3381898,3675981⟩,
  ⟨3381847,3675934⟩,
  ⟨3381795,3675887⟩
]

theorem screenA175400Block10816_10848 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10816 screenA175400Boundary10848 screenA175400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10816 screenA175400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10848_10880 : List CellEndpoint := [
  ⟨3381743,3675840⟩,
  ⟨3381691,3675793⟩,
  ⟨3381639,3675746⟩,
  ⟨3381587,3675699⟩,
  ⟨3381535,3675652⟩,
  ⟨3381483,3675605⟩,
  ⟨3381431,3675558⟩,
  ⟨3381379,3675511⟩,
  ⟨3381328,3675464⟩,
  ⟨3381276,3675417⟩,
  ⟨3381224,3675370⟩,
  ⟨3381172,3675323⟩,
  ⟨3381120,3675276⟩,
  ⟨3381068,3675229⟩,
  ⟨3381016,3675182⟩,
  ⟨3380965,3675135⟩,
  ⟨3380913,3675088⟩,
  ⟨3380861,3675041⟩,
  ⟨3380809,3674994⟩,
  ⟨3380757,3674947⟩,
  ⟨3380705,3674900⟩,
  ⟨3380654,3674853⟩,
  ⟨3380602,3674806⟩,
  ⟨3380550,3674759⟩,
  ⟨3380498,3674712⟩,
  ⟨3380446,3674665⟩,
  ⟨3380395,3674618⟩,
  ⟨3380343,3674571⟩,
  ⟨3380291,3674524⟩,
  ⟨3380239,3674477⟩,
  ⟨3380187,3674430⟩,
  ⟨3380136,3674383⟩
]

theorem screenA175400Block10848_10880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10848 screenA175400Boundary10880 screenA175400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10848 screenA175400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10880_10912 : List CellEndpoint := [
  ⟨3380084,3674336⟩,
  ⟨3380032,3674289⟩,
  ⟨3379980,3674242⟩,
  ⟨3379928,3674195⟩,
  ⟨3379877,3674148⟩,
  ⟨3379825,3674101⟩,
  ⟨3379773,3674054⟩,
  ⟨3379721,3674008⟩,
  ⟨3379670,3673961⟩,
  ⟨3379618,3673914⟩,
  ⟨3379566,3673867⟩,
  ⟨3379514,3673820⟩,
  ⟨3379463,3673773⟩,
  ⟨3379411,3673726⟩,
  ⟨3379359,3673679⟩,
  ⟨3379308,3673632⟩,
  ⟨3379256,3673585⟩,
  ⟨3379204,3673539⟩,
  ⟨3379152,3673492⟩,
  ⟨3379101,3673445⟩,
  ⟨3379049,3673398⟩,
  ⟨3378997,3673351⟩,
  ⟨3378946,3673304⟩,
  ⟨3378894,3673257⟩,
  ⟨3378842,3673211⟩,
  ⟨3378791,3673164⟩,
  ⟨3378739,3673117⟩,
  ⟨3378687,3673070⟩,
  ⟨3378636,3673023⟩,
  ⟨3378584,3672976⟩,
  ⟨3378532,3672930⟩,
  ⟨3378481,3672883⟩
]

theorem screenA175400Block10880_10912 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10880 screenA175400Boundary10912 screenA175400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10880 screenA175400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10912_10944 : List CellEndpoint := [
  ⟨3378429,3672836⟩,
  ⟨3378377,3672789⟩,
  ⟨3378326,3672742⟩,
  ⟨3378274,3672695⟩,
  ⟨3378222,3672649⟩,
  ⟨3378171,3672602⟩,
  ⟨3378119,3672555⟩,
  ⟨3378067,3672508⟩,
  ⟨3378016,3672461⟩,
  ⟨3377964,3672415⟩,
  ⟨3377913,3672368⟩,
  ⟨3377861,3672321⟩,
  ⟨3377809,3672274⟩,
  ⟨3377758,3672228⟩,
  ⟨3377706,3672181⟩,
  ⟨3377654,3672134⟩,
  ⟨3377603,3672087⟩,
  ⟨3377551,3672040⟩,
  ⟨3377500,3671994⟩,
  ⟨3377448,3671947⟩,
  ⟨3377397,3671900⟩,
  ⟨3377345,3671853⟩,
  ⟨3377293,3671807⟩,
  ⟨3377242,3671760⟩,
  ⟨3377190,3671713⟩,
  ⟨3377139,3671667⟩,
  ⟨3377087,3671620⟩,
  ⟨3377036,3671573⟩,
  ⟨3376984,3671526⟩,
  ⟨3376932,3671480⟩,
  ⟨3376881,3671433⟩,
  ⟨3376829,3671386⟩
]

theorem screenA175400Block10912_10944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10912 screenA175400Boundary10944 screenA175400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10912 screenA175400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10944_10976 : List CellEndpoint := [
  ⟨3376778,3671340⟩,
  ⟨3376726,3671293⟩,
  ⟨3376675,3671246⟩,
  ⟨3376623,3671199⟩,
  ⟨3376572,3671153⟩,
  ⟨3376520,3671106⟩,
  ⟨3376469,3671059⟩,
  ⟨3376417,3671013⟩,
  ⟨3376366,3670966⟩,
  ⟨3376314,3670919⟩,
  ⟨3376263,3670873⟩,
  ⟨3376211,3670826⟩,
  ⟨3376160,3670779⟩,
  ⟨3376108,3670733⟩,
  ⟨3376057,3670686⟩,
  ⟨3376005,3670639⟩,
  ⟨3375954,3670593⟩,
  ⟨3375902,3670546⟩,
  ⟨3375851,3670500⟩,
  ⟨3375799,3670453⟩,
  ⟨3375748,3670406⟩,
  ⟨3375696,3670360⟩,
  ⟨3375645,3670313⟩,
  ⟨3375593,3670266⟩,
  ⟨3375542,3670220⟩,
  ⟨3375490,3670173⟩,
  ⟨3375439,3670127⟩,
  ⟨3375388,3670080⟩,
  ⟨3375336,3670033⟩,
  ⟨3375285,3669987⟩,
  ⟨3375233,3669940⟩,
  ⟨3375182,3669894⟩
]

theorem screenA175400Block10944_10976 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10944 screenA175400Boundary10976 screenA175400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10944 screenA175400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10976_11008 : List CellEndpoint := [
  ⟨3375130,3669847⟩,
  ⟨3375079,3669801⟩,
  ⟨3375028,3669754⟩,
  ⟨3374976,3669707⟩,
  ⟨3374925,3669661⟩,
  ⟨3374873,3669614⟩,
  ⟨3374822,3669568⟩,
  ⟨3374770,3669521⟩,
  ⟨3374719,3669475⟩,
  ⟨3374668,3669428⟩,
  ⟨3374616,3669381⟩,
  ⟨3374565,3669335⟩,
  ⟨3374514,3669288⟩,
  ⟨3374462,3669242⟩,
  ⟨3374411,3669195⟩,
  ⟨3374359,3669149⟩,
  ⟨3374308,3669102⟩,
  ⟨3374257,3669056⟩,
  ⟨3374205,3669009⟩,
  ⟨3374154,3668963⟩,
  ⟨3374103,3668916⟩,
  ⟨3374051,3668870⟩,
  ⟨3374000,3668823⟩,
  ⟨3373949,3668777⟩,
  ⟨3373897,3668730⟩,
  ⟨3373846,3668684⟩,
  ⟨3373795,3668637⟩,
  ⟨3373743,3668591⟩,
  ⟨3373692,3668544⟩,
  ⟨3373641,3668498⟩,
  ⟨3373589,3668451⟩,
  ⟨3373538,3668405⟩
]

theorem screenA175400Block10976_11008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10976 screenA175400Boundary11008 screenA175400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 10976 screenA175400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11008_11040 : List CellEndpoint := [
  ⟨3373487,3668358⟩,
  ⟨3373435,3668312⟩,
  ⟨3373384,3668266⟩,
  ⟨3373333,3668219⟩,
  ⟨3373281,3668173⟩,
  ⟨3373230,3668126⟩,
  ⟨3373179,3668080⟩,
  ⟨3373128,3668033⟩,
  ⟨3373076,3667987⟩,
  ⟨3373025,3667940⟩,
  ⟨3372974,3667894⟩,
  ⟨3372923,3667848⟩,
  ⟨3372871,3667801⟩,
  ⟨3372820,3667755⟩,
  ⟨3372769,3667708⟩,
  ⟨3372718,3667662⟩,
  ⟨3372666,3667616⟩,
  ⟨3372615,3667569⟩,
  ⟨3372564,3667523⟩,
  ⟨3372513,3667476⟩,
  ⟨3372461,3667430⟩,
  ⟨3372410,3667384⟩,
  ⟨3372359,3667337⟩,
  ⟨3372308,3667291⟩,
  ⟨3372256,3667244⟩,
  ⟨3372205,3667198⟩,
  ⟨3372154,3667152⟩,
  ⟨3372103,3667105⟩,
  ⟨3372052,3667059⟩,
  ⟨3372000,3667013⟩,
  ⟨3371949,3666966⟩,
  ⟨3371898,3666920⟩
]

theorem screenA175400Block11008_11040 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11008 screenA175400Boundary11040 screenA175400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11008 screenA175400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11040_11072 : List CellEndpoint := [
  ⟨3371847,3666874⟩,
  ⟨3371796,3666827⟩,
  ⟨3371744,3666781⟩,
  ⟨3371693,3666735⟩,
  ⟨3371642,3666688⟩,
  ⟨3371591,3666642⟩,
  ⟨3371540,3666596⟩,
  ⟨3371489,3666549⟩,
  ⟨3371437,3666503⟩,
  ⟨3371386,3666457⟩,
  ⟨3371335,3666410⟩,
  ⟨3371284,3666364⟩,
  ⟨3371233,3666318⟩,
  ⟨3371182,3666271⟩,
  ⟨3371131,3666225⟩,
  ⟨3371079,3666179⟩,
  ⟨3371028,3666133⟩,
  ⟨3370977,3666086⟩,
  ⟨3370926,3666040⟩,
  ⟨3370875,3665994⟩,
  ⟨3370824,3665947⟩,
  ⟨3370773,3665901⟩,
  ⟨3370722,3665855⟩,
  ⟨3370670,3665809⟩,
  ⟨3370619,3665762⟩,
  ⟨3370568,3665716⟩,
  ⟨3370517,3665670⟩,
  ⟨3370466,3665624⟩,
  ⟨3370415,3665577⟩,
  ⟨3370364,3665531⟩,
  ⟨3370313,3665485⟩,
  ⟨3370262,3665439⟩
]

theorem screenA175400Block11040_11072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11040 screenA175400Boundary11072 screenA175400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11040 screenA175400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11072_11104 : List CellEndpoint := [
  ⟨3370211,3665392⟩,
  ⟨3370160,3665346⟩,
  ⟨3370108,3665300⟩,
  ⟨3370057,3665254⟩,
  ⟨3370006,3665208⟩,
  ⟨3369955,3665161⟩,
  ⟨3369904,3665115⟩,
  ⟨3369853,3665069⟩,
  ⟨3369802,3665023⟩,
  ⟨3369751,3664977⟩,
  ⟨3369700,3664930⟩,
  ⟨3369649,3664884⟩,
  ⟨3369598,3664838⟩,
  ⟨3369547,3664792⟩,
  ⟨3369496,3664746⟩,
  ⟨3369445,3664699⟩,
  ⟨3369394,3664653⟩,
  ⟨3369343,3664607⟩,
  ⟨3369292,3664561⟩,
  ⟨3369241,3664515⟩,
  ⟨3369190,3664469⟩,
  ⟨3369139,3664423⟩,
  ⟨3369088,3664376⟩,
  ⟨3369037,3664330⟩,
  ⟨3368986,3664284⟩,
  ⟨3368935,3664238⟩,
  ⟨3368884,3664192⟩,
  ⟨3368833,3664146⟩,
  ⟨3368782,3664100⟩,
  ⟨3368731,3664053⟩,
  ⟨3368680,3664007⟩,
  ⟨3368629,3663961⟩
]

theorem screenA175400Block11072_11104 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11072 screenA175400Boundary11104 screenA175400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11072 screenA175400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11104_11136 : List CellEndpoint := [
  ⟨3368578,3663915⟩,
  ⟨3368527,3663869⟩,
  ⟨3368476,3663823⟩,
  ⟨3368425,3663777⟩,
  ⟨3368374,3663731⟩,
  ⟨3368323,3663685⟩,
  ⟨3368272,3663639⟩,
  ⟨3368221,3663592⟩,
  ⟨3368170,3663546⟩,
  ⟨3368119,3663500⟩,
  ⟨3368069,3663454⟩,
  ⟨3368018,3663408⟩,
  ⟨3367967,3663362⟩,
  ⟨3367916,3663316⟩,
  ⟨3367865,3663270⟩,
  ⟨3367814,3663224⟩,
  ⟨3367763,3663178⟩,
  ⟨3367712,3663132⟩,
  ⟨3367661,3663086⟩,
  ⟨3367610,3663040⟩,
  ⟨3367560,3662994⟩,
  ⟨3367509,3662948⟩,
  ⟨3367458,3662902⟩,
  ⟨3367407,3662856⟩,
  ⟨3367356,3662810⟩,
  ⟨3367305,3662764⟩,
  ⟨3367254,3662718⟩,
  ⟨3367203,3662671⟩,
  ⟨3367153,3662625⟩,
  ⟨3367102,3662579⟩,
  ⟨3367051,3662533⟩,
  ⟨3367000,3662487⟩
]

theorem screenA175400Block11104_11136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11104 screenA175400Boundary11136 screenA175400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11104 screenA175400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11136_11168 : List CellEndpoint := [
  ⟨3366949,3662441⟩,
  ⟨3366898,3662395⟩,
  ⟨3366847,3662349⟩,
  ⟨3366797,3662304⟩,
  ⟨3366746,3662258⟩,
  ⟨3366695,3662212⟩,
  ⟨3366644,3662166⟩,
  ⟨3366593,3662120⟩,
  ⟨3366542,3662074⟩,
  ⟨3366492,3662028⟩,
  ⟨3366441,3661982⟩,
  ⟨3366390,3661936⟩,
  ⟨3366339,3661890⟩,
  ⟨3366288,3661844⟩,
  ⟨3366238,3661798⟩,
  ⟨3366187,3661752⟩,
  ⟨3366136,3661706⟩,
  ⟨3366085,3661660⟩,
  ⟨3366035,3661614⟩,
  ⟨3365984,3661568⟩,
  ⟨3365933,3661522⟩,
  ⟨3365882,3661476⟩,
  ⟨3365831,3661431⟩,
  ⟨3365781,3661385⟩,
  ⟨3365730,3661339⟩,
  ⟨3365679,3661293⟩,
  ⟨3365628,3661247⟩,
  ⟨3365578,3661201⟩,
  ⟨3365527,3661155⟩,
  ⟨3365476,3661109⟩,
  ⟨3365425,3661063⟩,
  ⟨3365375,3661017⟩
]

theorem screenA175400Block11136_11168 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11136 screenA175400Boundary11168 screenA175400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11136 screenA175400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11168_11200 : List CellEndpoint := [
  ⟨3365324,3660972⟩,
  ⟨3365273,3660926⟩,
  ⟨3365222,3660880⟩,
  ⟨3365172,3660834⟩,
  ⟨3365121,3660788⟩,
  ⟨3365070,3660742⟩,
  ⟨3365020,3660696⟩,
  ⟨3364969,3660650⟩,
  ⟨3364918,3660605⟩,
  ⟨3364867,3660559⟩,
  ⟨3364817,3660513⟩,
  ⟨3364766,3660467⟩,
  ⟨3364715,3660421⟩,
  ⟨3364665,3660375⟩,
  ⟨3364614,3660330⟩,
  ⟨3364563,3660284⟩,
  ⟨3364513,3660238⟩,
  ⟨3364462,3660192⟩,
  ⟨3364411,3660146⟩,
  ⟨3364361,3660101⟩,
  ⟨3364310,3660055⟩,
  ⟨3364259,3660009⟩,
  ⟨3364209,3659963⟩,
  ⟨3364158,3659917⟩,
  ⟨3364107,3659872⟩,
  ⟨3364057,3659826⟩,
  ⟨3364006,3659780⟩,
  ⟨3363955,3659734⟩,
  ⟨3363905,3659688⟩,
  ⟨3363854,3659643⟩,
  ⟨3363803,3659597⟩,
  ⟨3363753,3659551⟩
]

theorem screenA175400Block11168_11200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11168 screenA175400Boundary11200 screenA175400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11168 screenA175400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11200_11232 : List CellEndpoint := [
  ⟨3363702,3659505⟩,
  ⟨3363651,3659460⟩,
  ⟨3363601,3659414⟩,
  ⟨3363550,3659368⟩,
  ⟨3363500,3659322⟩,
  ⟨3363449,3659277⟩,
  ⟨3363398,3659231⟩,
  ⟨3363348,3659185⟩,
  ⟨3363297,3659139⟩,
  ⟨3363247,3659094⟩,
  ⟨3363196,3659048⟩,
  ⟨3363145,3659002⟩,
  ⟨3363095,3658956⟩,
  ⟨3363044,3658911⟩,
  ⟨3362994,3658865⟩,
  ⟨3362943,3658819⟩,
  ⟨3362893,3658774⟩,
  ⟨3362842,3658728⟩,
  ⟨3362791,3658682⟩,
  ⟨3362741,3658636⟩,
  ⟨3362690,3658591⟩,
  ⟨3362640,3658545⟩,
  ⟨3362589,3658499⟩,
  ⟨3362539,3658454⟩,
  ⟨3362488,3658408⟩,
  ⟨3362438,3658362⟩,
  ⟨3362387,3658317⟩,
  ⟨3362337,3658271⟩,
  ⟨3362286,3658225⟩,
  ⟨3362236,3658180⟩,
  ⟨3362185,3658134⟩,
  ⟨3362135,3658088⟩
]

theorem screenA175400Block11200_11232 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11200 screenA175400Boundary11232 screenA175400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11200 screenA175400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows11232_11264 : List CellEndpoint := [
  ⟨3362084,3658043⟩,
  ⟨3362034,3657997⟩,
  ⟨3361983,3657951⟩,
  ⟨3361933,3657906⟩,
  ⟨3361882,3657860⟩,
  ⟨3361832,3657815⟩,
  ⟨3361781,3657769⟩,
  ⟨3361731,3657723⟩,
  ⟨3361680,3657678⟩,
  ⟨3361630,3657632⟩,
  ⟨3361579,3657586⟩,
  ⟨3361529,3657541⟩,
  ⟨3361478,3657495⟩,
  ⟨3361428,3657450⟩,
  ⟨3361377,3657404⟩,
  ⟨3361327,3657358⟩,
  ⟨3361277,3657313⟩,
  ⟨3361226,3657267⟩,
  ⟨3361176,3657222⟩,
  ⟨3361125,3657176⟩,
  ⟨3361075,3657130⟩,
  ⟨3361024,3657085⟩,
  ⟨3360974,3657039⟩,
  ⟨3360923,3656994⟩,
  ⟨3360873,3656948⟩,
  ⟨3360823,3656903⟩,
  ⟨3360772,3656857⟩,
  ⟨3360722,3656811⟩,
  ⟨3360671,3656766⟩,
  ⟨3360621,3656720⟩,
  ⟨3360571,3656675⟩,
  ⟨3360520,3656629⟩
]

theorem screenA175400Block11232_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11232 screenA175400Boundary11264 screenA175400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 11232 screenA175400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows10752_10816 : List CellEndpoint := screenA175400Rows10752_10784++screenA175400Rows10784_10816
theorem screenA175400Block10752_10816 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10752 screenA175400Boundary10816 screenA175400Rows10752_10816 :=
  screenA175400Block10752_10784.append screenA175400Block10784_10816

def screenA175400Rows10816_10880 : List CellEndpoint := screenA175400Rows10816_10848++screenA175400Rows10848_10880
theorem screenA175400Block10816_10880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10816 screenA175400Boundary10880 screenA175400Rows10816_10880 :=
  screenA175400Block10816_10848.append screenA175400Block10848_10880

def screenA175400Rows10752_10880 : List CellEndpoint := screenA175400Rows10752_10816++screenA175400Rows10816_10880
theorem screenA175400Block10752_10880 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10752 screenA175400Boundary10880 screenA175400Rows10752_10880 :=
  screenA175400Block10752_10816.append screenA175400Block10816_10880

def screenA175400Rows10880_10944 : List CellEndpoint := screenA175400Rows10880_10912++screenA175400Rows10912_10944
theorem screenA175400Block10880_10944 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10880 screenA175400Boundary10944 screenA175400Rows10880_10944 :=
  screenA175400Block10880_10912.append screenA175400Block10912_10944

def screenA175400Rows10944_11008 : List CellEndpoint := screenA175400Rows10944_10976++screenA175400Rows10976_11008
theorem screenA175400Block10944_11008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10944 screenA175400Boundary11008 screenA175400Rows10944_11008 :=
  screenA175400Block10944_10976.append screenA175400Block10976_11008

def screenA175400Rows10880_11008 : List CellEndpoint := screenA175400Rows10880_10944++screenA175400Rows10944_11008
theorem screenA175400Block10880_11008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10880 screenA175400Boundary11008 screenA175400Rows10880_11008 :=
  screenA175400Block10880_10944.append screenA175400Block10944_11008

def screenA175400Rows10752_11008 : List CellEndpoint := screenA175400Rows10752_10880++screenA175400Rows10880_11008
theorem screenA175400Block10752_11008 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10752 screenA175400Boundary11008 screenA175400Rows10752_11008 :=
  screenA175400Block10752_10880.append screenA175400Block10880_11008

def screenA175400Rows11008_11072 : List CellEndpoint := screenA175400Rows11008_11040++screenA175400Rows11040_11072
theorem screenA175400Block11008_11072 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11008 screenA175400Boundary11072 screenA175400Rows11008_11072 :=
  screenA175400Block11008_11040.append screenA175400Block11040_11072

def screenA175400Rows11072_11136 : List CellEndpoint := screenA175400Rows11072_11104++screenA175400Rows11104_11136
theorem screenA175400Block11072_11136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11072 screenA175400Boundary11136 screenA175400Rows11072_11136 :=
  screenA175400Block11072_11104.append screenA175400Block11104_11136

def screenA175400Rows11008_11136 : List CellEndpoint := screenA175400Rows11008_11072++screenA175400Rows11072_11136
theorem screenA175400Block11008_11136 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11008 screenA175400Boundary11136 screenA175400Rows11008_11136 :=
  screenA175400Block11008_11072.append screenA175400Block11072_11136

def screenA175400Rows11136_11200 : List CellEndpoint := screenA175400Rows11136_11168++screenA175400Rows11168_11200
theorem screenA175400Block11136_11200 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11136 screenA175400Boundary11200 screenA175400Rows11136_11200 :=
  screenA175400Block11136_11168.append screenA175400Block11168_11200

def screenA175400Rows11200_11264 : List CellEndpoint := screenA175400Rows11200_11232++screenA175400Rows11232_11264
theorem screenA175400Block11200_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11200 screenA175400Boundary11264 screenA175400Rows11200_11264 :=
  screenA175400Block11200_11232.append screenA175400Block11232_11264

def screenA175400Rows11136_11264 : List CellEndpoint := screenA175400Rows11136_11200++screenA175400Rows11200_11264
theorem screenA175400Block11136_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11136 screenA175400Boundary11264 screenA175400Rows11136_11264 :=
  screenA175400Block11136_11200.append screenA175400Block11200_11264

def screenA175400Rows11008_11264 : List CellEndpoint := screenA175400Rows11008_11136++screenA175400Rows11136_11264
theorem screenA175400Block11008_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary11008 screenA175400Boundary11264 screenA175400Rows11008_11264 :=
  screenA175400Block11008_11136.append screenA175400Block11136_11264

def screenA175400Rows10752_11264 : List CellEndpoint := screenA175400Rows10752_11008++screenA175400Rows11008_11264
theorem screenA175400Block10752_11264 : GridCertificateBlock screenA175400Parameters screenA175400Boundary10752 screenA175400Boundary11264 screenA175400Rows10752_11264 :=
  screenA175400Block10752_11008.append screenA175400Block11008_11264

end V8.RealModel.ScreenGrid
