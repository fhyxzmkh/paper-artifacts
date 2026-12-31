import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows12800_12832 : List CellEndpoint := [
  ⟨3208085,3518735⟩,
  ⟨3208038,3518694⟩,
  ⟨3207991,3518652⟩,
  ⟨3207945,3518611⟩,
  ⟨3207898,3518570⟩,
  ⟨3207851,3518528⟩,
  ⟨3207804,3518487⟩,
  ⟨3207757,3518445⟩,
  ⟨3207710,3518404⟩,
  ⟨3207663,3518362⟩,
  ⟨3207616,3518321⟩,
  ⟨3207570,3518279⟩,
  ⟨3207523,3518238⟩,
  ⟨3207476,3518197⟩,
  ⟨3207429,3518155⟩,
  ⟨3207382,3518114⟩,
  ⟨3207335,3518072⟩,
  ⟨3207288,3518031⟩,
  ⟨3207242,3517990⟩,
  ⟨3207195,3517948⟩,
  ⟨3207148,3517907⟩,
  ⟨3207101,3517865⟩,
  ⟨3207054,3517824⟩,
  ⟨3207007,3517783⟩,
  ⟨3206961,3517741⟩,
  ⟨3206914,3517700⟩,
  ⟨3206867,3517658⟩,
  ⟨3206820,3517617⟩,
  ⟨3206773,3517576⟩,
  ⟨3206726,3517534⟩,
  ⟨3206680,3517493⟩,
  ⟨3206633,3517452⟩
]

theorem screenA135500Block12800_12832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12800 screenA135500Boundary12832 screenA135500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12800 screenA135500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12832_12864 : List CellEndpoint := [
  ⟨3206586,3517410⟩,
  ⟨3206539,3517369⟩,
  ⟨3206492,3517327⟩,
  ⟨3206446,3517286⟩,
  ⟨3206399,3517245⟩,
  ⟨3206352,3517203⟩,
  ⟨3206305,3517162⟩,
  ⟨3206258,3517121⟩,
  ⟨3206212,3517079⟩,
  ⟨3206165,3517038⟩,
  ⟨3206118,3516997⟩,
  ⟨3206071,3516955⟩,
  ⟨3206024,3516914⟩,
  ⟨3205978,3516873⟩,
  ⟨3205931,3516831⟩,
  ⟨3205884,3516790⟩,
  ⟨3205837,3516749⟩,
  ⟨3205791,3516707⟩,
  ⟨3205744,3516666⟩,
  ⟨3205697,3516625⟩,
  ⟨3205650,3516583⟩,
  ⟨3205604,3516542⟩,
  ⟨3205557,3516501⟩,
  ⟨3205510,3516459⟩,
  ⟨3205463,3516418⟩,
  ⟨3205417,3516377⟩,
  ⟨3205370,3516336⟩,
  ⟨3205323,3516294⟩,
  ⟨3205276,3516253⟩,
  ⟨3205230,3516212⟩,
  ⟨3205183,3516170⟩,
  ⟨3205136,3516129⟩
]

theorem screenA135500Block12832_12864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12832 screenA135500Boundary12864 screenA135500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12832 screenA135500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12864_12896 : List CellEndpoint := [
  ⟨3205089,3516088⟩,
  ⟨3205043,3516047⟩,
  ⟨3204996,3516005⟩,
  ⟨3204949,3515964⟩,
  ⟨3204903,3515923⟩,
  ⟨3204856,3515882⟩,
  ⟨3204809,3515840⟩,
  ⟨3204762,3515799⟩,
  ⟨3204716,3515758⟩,
  ⟨3204669,3515717⟩,
  ⟨3204622,3515675⟩,
  ⟨3204576,3515634⟩,
  ⟨3204529,3515593⟩,
  ⟨3204482,3515552⟩,
  ⟨3204436,3515510⟩,
  ⟨3204389,3515469⟩,
  ⟨3204342,3515428⟩,
  ⟨3204296,3515387⟩,
  ⟨3204249,3515345⟩,
  ⟨3204202,3515304⟩,
  ⟨3204156,3515263⟩,
  ⟨3204109,3515222⟩,
  ⟨3204062,3515180⟩,
  ⟨3204016,3515139⟩,
  ⟨3203969,3515098⟩,
  ⟨3203922,3515057⟩,
  ⟨3203876,3515016⟩,
  ⟨3203829,3514974⟩,
  ⟨3203782,3514933⟩,
  ⟨3203736,3514892⟩,
  ⟨3203689,3514851⟩,
  ⟨3203642,3514810⟩
]

theorem screenA135500Block12864_12896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12864 screenA135500Boundary12896 screenA135500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12864 screenA135500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12896_12928 : List CellEndpoint := [
  ⟨3203596,3514768⟩,
  ⟨3203549,3514727⟩,
  ⟨3203502,3514686⟩,
  ⟨3203456,3514645⟩,
  ⟨3203409,3514604⟩,
  ⟨3203363,3514563⟩,
  ⟨3203316,3514521⟩,
  ⟨3203269,3514480⟩,
  ⟨3203223,3514439⟩,
  ⟨3203176,3514398⟩,
  ⟨3203130,3514357⟩,
  ⟨3203083,3514316⟩,
  ⟨3203036,3514274⟩,
  ⟨3202990,3514233⟩,
  ⟨3202943,3514192⟩,
  ⟨3202897,3514151⟩,
  ⟨3202850,3514110⟩,
  ⟨3202803,3514069⟩,
  ⟨3202757,3514027⟩,
  ⟨3202710,3513986⟩,
  ⟨3202664,3513945⟩,
  ⟨3202617,3513904⟩,
  ⟨3202570,3513863⟩,
  ⟨3202524,3513822⟩,
  ⟨3202477,3513781⟩,
  ⟨3202431,3513740⟩,
  ⟨3202384,3513698⟩,
  ⟨3202338,3513657⟩,
  ⟨3202291,3513616⟩,
  ⟨3202244,3513575⟩,
  ⟨3202198,3513534⟩,
  ⟨3202151,3513493⟩
]

theorem screenA135500Block12896_12928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12896 screenA135500Boundary12928 screenA135500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12896 screenA135500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12928_12960 : List CellEndpoint := [
  ⟨3202105,3513452⟩,
  ⟨3202058,3513411⟩,
  ⟨3202012,3513370⟩,
  ⟨3201965,3513329⟩,
  ⟨3201919,3513287⟩,
  ⟨3201872,3513246⟩,
  ⟨3201826,3513205⟩,
  ⟨3201779,3513164⟩,
  ⟨3201733,3513123⟩,
  ⟨3201686,3513082⟩,
  ⟨3201639,3513041⟩,
  ⟨3201593,3513000⟩,
  ⟨3201546,3512959⟩,
  ⟨3201500,3512918⟩,
  ⟨3201453,3512877⟩,
  ⟨3201407,3512836⟩,
  ⟨3201360,3512795⟩,
  ⟨3201314,3512754⟩,
  ⟨3201267,3512712⟩,
  ⟨3201221,3512671⟩,
  ⟨3201174,3512630⟩,
  ⟨3201128,3512589⟩,
  ⟨3201081,3512548⟩,
  ⟨3201035,3512507⟩,
  ⟨3200988,3512466⟩,
  ⟨3200942,3512425⟩,
  ⟨3200895,3512384⟩,
  ⟨3200849,3512343⟩,
  ⟨3200802,3512302⟩,
  ⟨3200756,3512261⟩,
  ⟨3200709,3512220⟩,
  ⟨3200663,3512179⟩
]

theorem screenA135500Block12928_12960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12928 screenA135500Boundary12960 screenA135500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12928 screenA135500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12960_12992 : List CellEndpoint := [
  ⟨3200617,3512138⟩,
  ⟨3200570,3512097⟩,
  ⟨3200524,3512056⟩,
  ⟨3200477,3512015⟩,
  ⟨3200431,3511974⟩,
  ⟨3200384,3511933⟩,
  ⟨3200338,3511892⟩,
  ⟨3200291,3511851⟩,
  ⟨3200245,3511810⟩,
  ⟨3200198,3511769⟩,
  ⟨3200152,3511728⟩,
  ⟨3200106,3511687⟩,
  ⟨3200059,3511646⟩,
  ⟨3200013,3511605⟩,
  ⟨3199966,3511564⟩,
  ⟨3199920,3511523⟩,
  ⟨3199873,3511482⟩,
  ⟨3199827,3511441⟩,
  ⟨3199780,3511400⟩,
  ⟨3199734,3511359⟩,
  ⟨3199688,3511318⟩,
  ⟨3199641,3511277⟩,
  ⟨3199595,3511236⟩,
  ⟨3199548,3511195⟩,
  ⟨3199502,3511155⟩,
  ⟨3199456,3511114⟩,
  ⟨3199409,3511073⟩,
  ⟨3199363,3511032⟩,
  ⟨3199316,3510991⟩,
  ⟨3199270,3510950⟩,
  ⟨3199224,3510909⟩,
  ⟨3199177,3510868⟩
]

theorem screenA135500Block12960_12992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12960 screenA135500Boundary12992 screenA135500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12960 screenA135500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12992_13024 : List CellEndpoint := [
  ⟨3199131,3510827⟩,
  ⟨3199085,3510786⟩,
  ⟨3199038,3510745⟩,
  ⟨3198992,3510704⟩,
  ⟨3198945,3510663⟩,
  ⟨3198899,3510622⟩,
  ⟨3198853,3510582⟩,
  ⟨3198806,3510541⟩,
  ⟨3198760,3510500⟩,
  ⟨3198714,3510459⟩,
  ⟨3198667,3510418⟩,
  ⟨3198621,3510377⟩,
  ⟨3198575,3510336⟩,
  ⟨3198528,3510295⟩,
  ⟨3198482,3510254⟩,
  ⟨3198435,3510214⟩,
  ⟨3198389,3510173⟩,
  ⟨3198343,3510132⟩,
  ⟨3198296,3510091⟩,
  ⟨3198250,3510050⟩,
  ⟨3198204,3510009⟩,
  ⟨3198158,3509968⟩,
  ⟨3198111,3509927⟩,
  ⟨3198065,3509887⟩,
  ⟨3198019,3509846⟩,
  ⟨3197972,3509805⟩,
  ⟨3197926,3509764⟩,
  ⟨3197880,3509723⟩,
  ⟨3197833,3509682⟩,
  ⟨3197787,3509641⟩,
  ⟨3197741,3509601⟩,
  ⟨3197694,3509560⟩
]

theorem screenA135500Block12992_13024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12992 screenA135500Boundary13024 screenA135500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 12992 screenA135500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13024_13056 : List CellEndpoint := [
  ⟨3197648,3509519⟩,
  ⟨3197602,3509478⟩,
  ⟨3197556,3509437⟩,
  ⟨3197509,3509396⟩,
  ⟨3197463,3509356⟩,
  ⟨3197417,3509315⟩,
  ⟨3197370,3509274⟩,
  ⟨3197324,3509233⟩,
  ⟨3197278,3509192⟩,
  ⟨3197232,3509151⟩,
  ⟨3197185,3509111⟩,
  ⟨3197139,3509070⟩,
  ⟨3197093,3509029⟩,
  ⟨3197047,3508988⟩,
  ⟨3197000,3508947⟩,
  ⟨3196954,3508907⟩,
  ⟨3196908,3508866⟩,
  ⟨3196861,3508825⟩,
  ⟨3196815,3508784⟩,
  ⟨3196769,3508743⟩,
  ⟨3196723,3508703⟩,
  ⟨3196676,3508662⟩,
  ⟨3196630,3508621⟩,
  ⟨3196584,3508580⟩,
  ⟨3196538,3508540⟩,
  ⟨3196492,3508499⟩,
  ⟨3196445,3508458⟩,
  ⟨3196399,3508417⟩,
  ⟨3196353,3508377⟩,
  ⟨3196307,3508336⟩,
  ⟨3196260,3508295⟩,
  ⟨3196214,3508254⟩
]

theorem screenA135500Block13024_13056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13024 screenA135500Boundary13056 screenA135500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13024 screenA135500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13056_13088 : List CellEndpoint := [
  ⟨3196168,3508213⟩,
  ⟨3196122,3508173⟩,
  ⟨3196076,3508132⟩,
  ⟨3196029,3508091⟩,
  ⟨3195983,3508051⟩,
  ⟨3195937,3508010⟩,
  ⟨3195891,3507969⟩,
  ⟨3195845,3507928⟩,
  ⟨3195798,3507888⟩,
  ⟨3195752,3507847⟩,
  ⟨3195706,3507806⟩,
  ⟨3195660,3507765⟩,
  ⟨3195614,3507725⟩,
  ⟨3195567,3507684⟩,
  ⟨3195521,3507643⟩,
  ⟨3195475,3507603⟩,
  ⟨3195429,3507562⟩,
  ⟨3195383,3507521⟩,
  ⟨3195336,3507480⟩,
  ⟨3195290,3507440⟩,
  ⟨3195244,3507399⟩,
  ⟨3195198,3507358⟩,
  ⟨3195152,3507318⟩,
  ⟨3195106,3507277⟩,
  ⟨3195060,3507236⟩,
  ⟨3195013,3507196⟩,
  ⟨3194967,3507155⟩,
  ⟨3194921,3507114⟩,
  ⟨3194875,3507074⟩,
  ⟨3194829,3507033⟩,
  ⟨3194783,3506992⟩,
  ⟨3194737,3506952⟩
]

theorem screenA135500Block13056_13088 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13056 screenA135500Boundary13088 screenA135500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13056 screenA135500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13088_13120 : List CellEndpoint := [
  ⟨3194690,3506911⟩,
  ⟨3194644,3506870⟩,
  ⟨3194598,3506830⟩,
  ⟨3194552,3506789⟩,
  ⟨3194506,3506748⟩,
  ⟨3194460,3506708⟩,
  ⟨3194414,3506667⟩,
  ⟨3194368,3506626⟩,
  ⟨3194321,3506586⟩,
  ⟨3194275,3506545⟩,
  ⟨3194229,3506504⟩,
  ⟨3194183,3506464⟩,
  ⟨3194137,3506423⟩,
  ⟨3194091,3506382⟩,
  ⟨3194045,3506342⟩,
  ⟨3193999,3506301⟩,
  ⟨3193953,3506261⟩,
  ⟨3193907,3506220⟩,
  ⟨3193861,3506179⟩,
  ⟨3193814,3506139⟩,
  ⟨3193768,3506098⟩,
  ⟨3193722,3506058⟩,
  ⟨3193676,3506017⟩,
  ⟨3193630,3505976⟩,
  ⟨3193584,3505936⟩,
  ⟨3193538,3505895⟩,
  ⟨3193492,3505855⟩,
  ⟨3193446,3505814⟩,
  ⟨3193400,3505773⟩,
  ⟨3193354,3505733⟩,
  ⟨3193308,3505692⟩,
  ⟨3193262,3505652⟩
]

theorem screenA135500Block13088_13120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13088 screenA135500Boundary13120 screenA135500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13088 screenA135500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13120_13152 : List CellEndpoint := [
  ⟨3193216,3505611⟩,
  ⟨3193170,3505570⟩,
  ⟨3193124,3505530⟩,
  ⟨3193078,3505489⟩,
  ⟨3193032,3505449⟩,
  ⟨3192985,3505408⟩,
  ⟨3192939,3505368⟩,
  ⟨3192893,3505327⟩,
  ⟨3192847,3505286⟩,
  ⟨3192801,3505246⟩,
  ⟨3192755,3505205⟩,
  ⟨3192709,3505165⟩,
  ⟨3192663,3505124⟩,
  ⟨3192617,3505084⟩,
  ⟨3192571,3505043⟩,
  ⟨3192525,3505003⟩,
  ⟨3192479,3504962⟩,
  ⟨3192433,3504922⟩,
  ⟨3192387,3504881⟩,
  ⟨3192341,3504840⟩,
  ⟨3192295,3504800⟩,
  ⟨3192249,3504759⟩,
  ⟨3192203,3504719⟩,
  ⟨3192157,3504678⟩,
  ⟨3192111,3504638⟩,
  ⟨3192065,3504597⟩,
  ⟨3192019,3504557⟩,
  ⟨3191973,3504516⟩,
  ⟨3191927,3504476⟩,
  ⟨3191881,3504435⟩,
  ⟨3191836,3504395⟩,
  ⟨3191790,3504354⟩
]

theorem screenA135500Block13120_13152 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13120 screenA135500Boundary13152 screenA135500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13120 screenA135500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13152_13184 : List CellEndpoint := [
  ⟨3191744,3504314⟩,
  ⟨3191698,3504273⟩,
  ⟨3191652,3504233⟩,
  ⟨3191606,3504192⟩,
  ⟨3191560,3504152⟩,
  ⟨3191514,3504111⟩,
  ⟨3191468,3504071⟩,
  ⟨3191422,3504030⟩,
  ⟨3191376,3503990⟩,
  ⟨3191330,3503950⟩,
  ⟨3191284,3503909⟩,
  ⟨3191238,3503869⟩,
  ⟨3191192,3503828⟩,
  ⟨3191146,3503788⟩,
  ⟨3191100,3503747⟩,
  ⟨3191054,3503707⟩,
  ⟨3191008,3503666⟩,
  ⟨3190963,3503626⟩,
  ⟨3190917,3503585⟩,
  ⟨3190871,3503545⟩,
  ⟨3190825,3503505⟩,
  ⟨3190779,3503464⟩,
  ⟨3190733,3503424⟩,
  ⟨3190687,3503383⟩,
  ⟨3190641,3503343⟩,
  ⟨3190595,3503302⟩,
  ⟨3190549,3503262⟩,
  ⟨3190503,3503222⟩,
  ⟨3190458,3503181⟩,
  ⟨3190412,3503141⟩,
  ⟨3190366,3503100⟩,
  ⟨3190320,3503060⟩
]

theorem screenA135500Block13152_13184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13152 screenA135500Boundary13184 screenA135500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13152 screenA135500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13184_13216 : List CellEndpoint := [
  ⟨3190274,3503019⟩,
  ⟨3190228,3502979⟩,
  ⟨3190182,3502939⟩,
  ⟨3190136,3502898⟩,
  ⟨3190090,3502858⟩,
  ⟨3190045,3502817⟩,
  ⟨3189999,3502777⟩,
  ⟨3189953,3502737⟩,
  ⟨3189907,3502696⟩,
  ⟨3189861,3502656⟩,
  ⟨3189815,3502616⟩,
  ⟨3189769,3502575⟩,
  ⟨3189724,3502535⟩,
  ⟨3189678,3502494⟩,
  ⟨3189632,3502454⟩,
  ⟨3189586,3502414⟩,
  ⟨3189540,3502373⟩,
  ⟨3189494,3502333⟩,
  ⟨3189448,3502293⟩,
  ⟨3189403,3502252⟩,
  ⟨3189357,3502212⟩,
  ⟨3189311,3502171⟩,
  ⟨3189265,3502131⟩,
  ⟨3189219,3502091⟩,
  ⟨3189173,3502050⟩,
  ⟨3189128,3502010⟩,
  ⟨3189082,3501970⟩,
  ⟨3189036,3501929⟩,
  ⟨3188990,3501889⟩,
  ⟨3188944,3501849⟩,
  ⟨3188899,3501808⟩,
  ⟨3188853,3501768⟩
]

theorem screenA135500Block13184_13216 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13184 screenA135500Boundary13216 screenA135500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13184 screenA135500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13216_13248 : List CellEndpoint := [
  ⟨3188807,3501728⟩,
  ⟨3188761,3501687⟩,
  ⟨3188715,3501647⟩,
  ⟨3188670,3501607⟩,
  ⟨3188624,3501567⟩,
  ⟨3188578,3501526⟩,
  ⟨3188532,3501486⟩,
  ⟨3188486,3501446⟩,
  ⟨3188441,3501405⟩,
  ⟨3188395,3501365⟩,
  ⟨3188349,3501325⟩,
  ⟨3188303,3501284⟩,
  ⟨3188258,3501244⟩,
  ⟨3188212,3501204⟩,
  ⟨3188166,3501164⟩,
  ⟨3188120,3501123⟩,
  ⟨3188075,3501083⟩,
  ⟨3188029,3501043⟩,
  ⟨3187983,3501002⟩,
  ⟨3187937,3500962⟩,
  ⟨3187892,3500922⟩,
  ⟨3187846,3500882⟩,
  ⟨3187800,3500841⟩,
  ⟨3187754,3500801⟩,
  ⟨3187709,3500761⟩,
  ⟨3187663,3500721⟩,
  ⟨3187617,3500680⟩,
  ⟨3187571,3500640⟩,
  ⟨3187526,3500600⟩,
  ⟨3187480,3500560⟩,
  ⟨3187434,3500519⟩,
  ⟨3187388,3500479⟩
]

theorem screenA135500Block13216_13248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13216 screenA135500Boundary13248 screenA135500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13216 screenA135500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13248_13280 : List CellEndpoint := [
  ⟨3187343,3500439⟩,
  ⟨3187297,3500399⟩,
  ⟨3187251,3500358⟩,
  ⟨3187206,3500318⟩,
  ⟨3187160,3500278⟩,
  ⟨3187114,3500238⟩,
  ⟨3187068,3500197⟩,
  ⟨3187023,3500157⟩,
  ⟨3186977,3500117⟩,
  ⟨3186931,3500077⟩,
  ⟨3186886,3500037⟩,
  ⟨3186840,3499996⟩,
  ⟨3186794,3499956⟩,
  ⟨3186749,3499916⟩,
  ⟨3186703,3499876⟩,
  ⟨3186657,3499836⟩,
  ⟨3186612,3499795⟩,
  ⟨3186566,3499755⟩,
  ⟨3186520,3499715⟩,
  ⟨3186475,3499675⟩,
  ⟨3186429,3499635⟩,
  ⟨3186383,3499594⟩,
  ⟨3186338,3499554⟩,
  ⟨3186292,3499514⟩,
  ⟨3186246,3499474⟩,
  ⟨3186201,3499434⟩,
  ⟨3186155,3499393⟩,
  ⟨3186109,3499353⟩,
  ⟨3186064,3499313⟩,
  ⟨3186018,3499273⟩,
  ⟨3185972,3499233⟩,
  ⟨3185927,3499193⟩
]

theorem screenA135500Block13248_13280 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13248 screenA135500Boundary13280 screenA135500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13248 screenA135500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows13280_13312 : List CellEndpoint := [
  ⟨3185881,3499153⟩,
  ⟨3185836,3499112⟩,
  ⟨3185790,3499072⟩,
  ⟨3185744,3499032⟩,
  ⟨3185699,3498992⟩,
  ⟨3185653,3498952⟩,
  ⟨3185607,3498912⟩,
  ⟨3185562,3498872⟩,
  ⟨3185516,3498831⟩,
  ⟨3185471,3498791⟩,
  ⟨3185425,3498751⟩,
  ⟨3185379,3498711⟩,
  ⟨3185334,3498671⟩,
  ⟨3185288,3498631⟩,
  ⟨3185243,3498591⟩,
  ⟨3185197,3498551⟩,
  ⟨3185151,3498510⟩,
  ⟨3185106,3498470⟩,
  ⟨3185060,3498430⟩,
  ⟨3185015,3498390⟩,
  ⟨3184969,3498350⟩,
  ⟨3184923,3498310⟩,
  ⟨3184878,3498270⟩,
  ⟨3184832,3498230⟩,
  ⟨3184787,3498190⟩,
  ⟨3184741,3498149⟩,
  ⟨3184695,3498109⟩,
  ⟨3184650,3498069⟩,
  ⟨3184604,3498029⟩,
  ⟨3184559,3497989⟩,
  ⟨3184513,3497949⟩,
  ⟨3184468,3497909⟩
]

theorem screenA135500Block13280_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13280 screenA135500Boundary13312 screenA135500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 13280 screenA135500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows12800_12864 : List CellEndpoint := screenA135500Rows12800_12832++screenA135500Rows12832_12864
theorem screenA135500Block12800_12864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12800 screenA135500Boundary12864 screenA135500Rows12800_12864 :=
  screenA135500Block12800_12832.append screenA135500Block12832_12864

def screenA135500Rows12864_12928 : List CellEndpoint := screenA135500Rows12864_12896++screenA135500Rows12896_12928
theorem screenA135500Block12864_12928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12864 screenA135500Boundary12928 screenA135500Rows12864_12928 :=
  screenA135500Block12864_12896.append screenA135500Block12896_12928

def screenA135500Rows12800_12928 : List CellEndpoint := screenA135500Rows12800_12864++screenA135500Rows12864_12928
theorem screenA135500Block12800_12928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12800 screenA135500Boundary12928 screenA135500Rows12800_12928 :=
  screenA135500Block12800_12864.append screenA135500Block12864_12928

def screenA135500Rows12928_12992 : List CellEndpoint := screenA135500Rows12928_12960++screenA135500Rows12960_12992
theorem screenA135500Block12928_12992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12928 screenA135500Boundary12992 screenA135500Rows12928_12992 :=
  screenA135500Block12928_12960.append screenA135500Block12960_12992

def screenA135500Rows12992_13056 : List CellEndpoint := screenA135500Rows12992_13024++screenA135500Rows13024_13056
theorem screenA135500Block12992_13056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12992 screenA135500Boundary13056 screenA135500Rows12992_13056 :=
  screenA135500Block12992_13024.append screenA135500Block13024_13056

def screenA135500Rows12928_13056 : List CellEndpoint := screenA135500Rows12928_12992++screenA135500Rows12992_13056
theorem screenA135500Block12928_13056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12928 screenA135500Boundary13056 screenA135500Rows12928_13056 :=
  screenA135500Block12928_12992.append screenA135500Block12992_13056

def screenA135500Rows12800_13056 : List CellEndpoint := screenA135500Rows12800_12928++screenA135500Rows12928_13056
theorem screenA135500Block12800_13056 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12800 screenA135500Boundary13056 screenA135500Rows12800_13056 :=
  screenA135500Block12800_12928.append screenA135500Block12928_13056

def screenA135500Rows13056_13120 : List CellEndpoint := screenA135500Rows13056_13088++screenA135500Rows13088_13120
theorem screenA135500Block13056_13120 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13056 screenA135500Boundary13120 screenA135500Rows13056_13120 :=
  screenA135500Block13056_13088.append screenA135500Block13088_13120

def screenA135500Rows13120_13184 : List CellEndpoint := screenA135500Rows13120_13152++screenA135500Rows13152_13184
theorem screenA135500Block13120_13184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13120 screenA135500Boundary13184 screenA135500Rows13120_13184 :=
  screenA135500Block13120_13152.append screenA135500Block13152_13184

def screenA135500Rows13056_13184 : List CellEndpoint := screenA135500Rows13056_13120++screenA135500Rows13120_13184
theorem screenA135500Block13056_13184 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13056 screenA135500Boundary13184 screenA135500Rows13056_13184 :=
  screenA135500Block13056_13120.append screenA135500Block13120_13184

def screenA135500Rows13184_13248 : List CellEndpoint := screenA135500Rows13184_13216++screenA135500Rows13216_13248
theorem screenA135500Block13184_13248 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13184 screenA135500Boundary13248 screenA135500Rows13184_13248 :=
  screenA135500Block13184_13216.append screenA135500Block13216_13248

def screenA135500Rows13248_13312 : List CellEndpoint := screenA135500Rows13248_13280++screenA135500Rows13280_13312
theorem screenA135500Block13248_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13248 screenA135500Boundary13312 screenA135500Rows13248_13312 :=
  screenA135500Block13248_13280.append screenA135500Block13280_13312

def screenA135500Rows13184_13312 : List CellEndpoint := screenA135500Rows13184_13248++screenA135500Rows13248_13312
theorem screenA135500Block13184_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13184 screenA135500Boundary13312 screenA135500Rows13184_13312 :=
  screenA135500Block13184_13248.append screenA135500Block13248_13312

def screenA135500Rows13056_13312 : List CellEndpoint := screenA135500Rows13056_13184++screenA135500Rows13184_13312
theorem screenA135500Block13056_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary13056 screenA135500Boundary13312 screenA135500Rows13056_13312 :=
  screenA135500Block13056_13184.append screenA135500Block13184_13312

def screenA135500Rows12800_13312 : List CellEndpoint := screenA135500Rows12800_13056++screenA135500Rows13056_13312
theorem screenA135500Block12800_13312 : GridCertificateBlock screenA135500Parameters screenA135500Boundary12800 screenA135500Boundary13312 screenA135500Rows12800_13312 :=
  screenA135500Block12800_13056.append screenA135500Block13056_13312

end V8.RealModel.ScreenGrid
