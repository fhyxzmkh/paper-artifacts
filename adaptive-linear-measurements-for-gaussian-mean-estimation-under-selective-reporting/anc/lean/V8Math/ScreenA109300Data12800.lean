import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows12800_12832 : List CellEndpoint := [
  ⟨3140479,3457098⟩,
  ⟨3140431,3457056⟩,
  ⟨3140383,3457014⟩,
  ⟨3140335,3456972⟩,
  ⟨3140287,3456930⟩,
  ⟨3140239,3456887⟩,
  ⟨3140191,3456845⟩,
  ⟨3140144,3456803⟩,
  ⟨3140096,3456761⟩,
  ⟨3140048,3456719⟩,
  ⟨3140000,3456677⟩,
  ⟨3139952,3456635⟩,
  ⟨3139904,3456593⟩,
  ⟨3139856,3456551⟩,
  ⟨3139808,3456509⟩,
  ⟨3139760,3456467⟩,
  ⟨3139713,3456425⟩,
  ⟨3139665,3456383⟩,
  ⟨3139617,3456341⟩,
  ⟨3139569,3456299⟩,
  ⟨3139521,3456256⟩,
  ⟨3139473,3456214⟩,
  ⟨3139425,3456172⟩,
  ⟨3139377,3456130⟩,
  ⟨3139330,3456088⟩,
  ⟨3139282,3456046⟩,
  ⟨3139234,3456004⟩,
  ⟨3139186,3455962⟩,
  ⟨3139138,3455920⟩,
  ⟨3139090,3455878⟩,
  ⟨3139043,3455836⟩,
  ⟨3138995,3455794⟩
]

theorem screenA109300Block12800_12832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12800 screenA109300Boundary12832 screenA109300Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12800 screenA109300Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12832_12864 : List CellEndpoint := [
  ⟨3138947,3455752⟩,
  ⟨3138899,3455710⟩,
  ⟨3138851,3455668⟩,
  ⟨3138803,3455626⟩,
  ⟨3138756,3455584⟩,
  ⟨3138708,3455542⟩,
  ⟨3138660,3455500⟩,
  ⟨3138612,3455458⟩,
  ⟨3138564,3455416⟩,
  ⟨3138517,3455374⟩,
  ⟨3138469,3455332⟩,
  ⟨3138421,3455290⟩,
  ⟨3138373,3455248⟩,
  ⟨3138325,3455206⟩,
  ⟨3138278,3455164⟩,
  ⟨3138230,3455122⟩,
  ⟨3138182,3455080⟩,
  ⟨3138134,3455038⟩,
  ⟨3138086,3454996⟩,
  ⟨3138039,3454954⟩,
  ⟨3137991,3454912⟩,
  ⟨3137943,3454870⟩,
  ⟨3137895,3454828⟩,
  ⟨3137848,3454786⟩,
  ⟨3137800,3454745⟩,
  ⟨3137752,3454703⟩,
  ⟨3137704,3454661⟩,
  ⟨3137657,3454619⟩,
  ⟨3137609,3454577⟩,
  ⟨3137561,3454535⟩,
  ⟨3137513,3454493⟩,
  ⟨3137466,3454451⟩
]

theorem screenA109300Block12832_12864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12832 screenA109300Boundary12864 screenA109300Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12832 screenA109300Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12864_12896 : List CellEndpoint := [
  ⟨3137418,3454409⟩,
  ⟨3137370,3454367⟩,
  ⟨3137322,3454325⟩,
  ⟨3137275,3454283⟩,
  ⟨3137227,3454241⟩,
  ⟨3137179,3454199⟩,
  ⟨3137131,3454158⟩,
  ⟨3137084,3454116⟩,
  ⟨3137036,3454074⟩,
  ⟨3136988,3454032⟩,
  ⟨3136941,3453990⟩,
  ⟨3136893,3453948⟩,
  ⟨3136845,3453906⟩,
  ⟨3136797,3453864⟩,
  ⟨3136750,3453822⟩,
  ⟨3136702,3453781⟩,
  ⟨3136654,3453739⟩,
  ⟨3136607,3453697⟩,
  ⟨3136559,3453655⟩,
  ⟨3136511,3453613⟩,
  ⟨3136464,3453571⟩,
  ⟨3136416,3453529⟩,
  ⟨3136368,3453487⟩,
  ⟨3136321,3453446⟩,
  ⟨3136273,3453404⟩,
  ⟨3136225,3453362⟩,
  ⟨3136178,3453320⟩,
  ⟨3136130,3453278⟩,
  ⟨3136082,3453236⟩,
  ⟨3136035,3453194⟩,
  ⟨3135987,3453153⟩,
  ⟨3135939,3453111⟩
]

theorem screenA109300Block12864_12896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12864 screenA109300Boundary12896 screenA109300Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12864 screenA109300Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12896_12928 : List CellEndpoint := [
  ⟨3135892,3453069⟩,
  ⟨3135844,3453027⟩,
  ⟨3135796,3452985⟩,
  ⟨3135749,3452943⟩,
  ⟨3135701,3452902⟩,
  ⟨3135653,3452860⟩,
  ⟨3135606,3452818⟩,
  ⟨3135558,3452776⟩,
  ⟨3135510,3452734⟩,
  ⟨3135463,3452693⟩,
  ⟨3135415,3452651⟩,
  ⟨3135368,3452609⟩,
  ⟨3135320,3452567⟩,
  ⟨3135272,3452525⟩,
  ⟨3135225,3452484⟩,
  ⟨3135177,3452442⟩,
  ⟨3135129,3452400⟩,
  ⟨3135082,3452358⟩,
  ⟨3135034,3452316⟩,
  ⟨3134987,3452275⟩,
  ⟨3134939,3452233⟩,
  ⟨3134891,3452191⟩,
  ⟨3134844,3452149⟩,
  ⟨3134796,3452107⟩,
  ⟨3134749,3452066⟩,
  ⟨3134701,3452024⟩,
  ⟨3134653,3451982⟩,
  ⟨3134606,3451940⟩,
  ⟨3134558,3451899⟩,
  ⟨3134511,3451857⟩,
  ⟨3134463,3451815⟩,
  ⟨3134416,3451773⟩
]

theorem screenA109300Block12896_12928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12896 screenA109300Boundary12928 screenA109300Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12896 screenA109300Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12928_12960 : List CellEndpoint := [
  ⟨3134368,3451732⟩,
  ⟨3134320,3451690⟩,
  ⟨3134273,3451648⟩,
  ⟨3134225,3451606⟩,
  ⟨3134178,3451565⟩,
  ⟨3134130,3451523⟩,
  ⟨3134083,3451481⟩,
  ⟨3134035,3451439⟩,
  ⟨3133987,3451398⟩,
  ⟨3133940,3451356⟩,
  ⟨3133892,3451314⟩,
  ⟨3133845,3451273⟩,
  ⟨3133797,3451231⟩,
  ⟨3133750,3451189⟩,
  ⟨3133702,3451147⟩,
  ⟨3133655,3451106⟩,
  ⟨3133607,3451064⟩,
  ⟨3133560,3451022⟩,
  ⟨3133512,3450981⟩,
  ⟨3133465,3450939⟩,
  ⟨3133417,3450897⟩,
  ⟨3133370,3450856⟩,
  ⟨3133322,3450814⟩,
  ⟨3133274,3450772⟩,
  ⟨3133227,3450731⟩,
  ⟨3133179,3450689⟩,
  ⟨3133132,3450647⟩,
  ⟨3133084,3450606⟩,
  ⟨3133037,3450564⟩,
  ⟨3132989,3450522⟩,
  ⟨3132942,3450481⟩,
  ⟨3132894,3450439⟩
]

theorem screenA109300Block12928_12960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12928 screenA109300Boundary12960 screenA109300Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12928 screenA109300Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12960_12992 : List CellEndpoint := [
  ⟨3132847,3450397⟩,
  ⟨3132800,3450356⟩,
  ⟨3132752,3450314⟩,
  ⟨3132705,3450272⟩,
  ⟨3132657,3450231⟩,
  ⟨3132610,3450189⟩,
  ⟨3132562,3450147⟩,
  ⟨3132515,3450106⟩,
  ⟨3132467,3450064⟩,
  ⟨3132420,3450022⟩,
  ⟨3132372,3449981⟩,
  ⟨3132325,3449939⟩,
  ⟨3132277,3449898⟩,
  ⟨3132230,3449856⟩,
  ⟨3132182,3449814⟩,
  ⟨3132135,3449773⟩,
  ⟨3132088,3449731⟩,
  ⟨3132040,3449689⟩,
  ⟨3131993,3449648⟩,
  ⟨3131945,3449606⟩,
  ⟨3131898,3449565⟩,
  ⟨3131850,3449523⟩,
  ⟨3131803,3449481⟩,
  ⟨3131756,3449440⟩,
  ⟨3131708,3449398⟩,
  ⟨3131661,3449357⟩,
  ⟨3131613,3449315⟩,
  ⟨3131566,3449274⟩,
  ⟨3131518,3449232⟩,
  ⟨3131471,3449190⟩,
  ⟨3131424,3449149⟩,
  ⟨3131376,3449107⟩
]

theorem screenA109300Block12960_12992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12960 screenA109300Boundary12992 screenA109300Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12960 screenA109300Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12992_13024 : List CellEndpoint := [
  ⟨3131329,3449066⟩,
  ⟨3131281,3449024⟩,
  ⟨3131234,3448983⟩,
  ⟨3131187,3448941⟩,
  ⟨3131139,3448899⟩,
  ⟨3131092,3448858⟩,
  ⟨3131045,3448816⟩,
  ⟨3130997,3448775⟩,
  ⟨3130950,3448733⟩,
  ⟨3130902,3448692⟩,
  ⟨3130855,3448650⟩,
  ⟨3130808,3448609⟩,
  ⟨3130760,3448567⟩,
  ⟨3130713,3448526⟩,
  ⟨3130666,3448484⟩,
  ⟨3130618,3448442⟩,
  ⟨3130571,3448401⟩,
  ⟨3130523,3448359⟩,
  ⟨3130476,3448318⟩,
  ⟨3130429,3448276⟩,
  ⟨3130381,3448235⟩,
  ⟨3130334,3448193⟩,
  ⟨3130287,3448152⟩,
  ⟨3130239,3448110⟩,
  ⟨3130192,3448069⟩,
  ⟨3130145,3448027⟩,
  ⟨3130097,3447986⟩,
  ⟨3130050,3447944⟩,
  ⟨3130003,3447903⟩,
  ⟨3129955,3447861⟩,
  ⟨3129908,3447820⟩,
  ⟨3129861,3447778⟩
]

theorem screenA109300Block12992_13024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12992 screenA109300Boundary13024 screenA109300Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12992 screenA109300Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13024_13056 : List CellEndpoint := [
  ⟨3129813,3447737⟩,
  ⟨3129766,3447695⟩,
  ⟨3129719,3447654⟩,
  ⟨3129672,3447612⟩,
  ⟨3129624,3447571⟩,
  ⟨3129577,3447530⟩,
  ⟨3129530,3447488⟩,
  ⟨3129482,3447447⟩,
  ⟨3129435,3447405⟩,
  ⟨3129388,3447364⟩,
  ⟨3129341,3447322⟩,
  ⟨3129293,3447281⟩,
  ⟨3129246,3447239⟩,
  ⟨3129199,3447198⟩,
  ⟨3129151,3447156⟩,
  ⟨3129104,3447115⟩,
  ⟨3129057,3447074⟩,
  ⟨3129010,3447032⟩,
  ⟨3128962,3446991⟩,
  ⟨3128915,3446949⟩,
  ⟨3128868,3446908⟩,
  ⟨3128821,3446866⟩,
  ⟨3128773,3446825⟩,
  ⟨3128726,3446784⟩,
  ⟨3128679,3446742⟩,
  ⟨3128631,3446701⟩,
  ⟨3128584,3446659⟩,
  ⟨3128537,3446618⟩,
  ⟨3128490,3446577⟩,
  ⟨3128442,3446535⟩,
  ⟨3128395,3446494⟩,
  ⟨3128348,3446452⟩
]

theorem screenA109300Block13024_13056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13024 screenA109300Boundary13056 screenA109300Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13024 screenA109300Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13056_13088 : List CellEndpoint := [
  ⟨3128301,3446411⟩,
  ⟨3128254,3446370⟩,
  ⟨3128206,3446328⟩,
  ⟨3128159,3446287⟩,
  ⟨3128112,3446245⟩,
  ⟨3128065,3446204⟩,
  ⟨3128017,3446163⟩,
  ⟨3127970,3446121⟩,
  ⟨3127923,3446080⟩,
  ⟨3127876,3446039⟩,
  ⟨3127829,3445997⟩,
  ⟨3127781,3445956⟩,
  ⟨3127734,3445914⟩,
  ⟨3127687,3445873⟩,
  ⟨3127640,3445832⟩,
  ⟨3127593,3445790⟩,
  ⟨3127545,3445749⟩,
  ⟨3127498,3445708⟩,
  ⟨3127451,3445666⟩,
  ⟨3127404,3445625⟩,
  ⟨3127357,3445584⟩,
  ⟨3127310,3445542⟩,
  ⟨3127262,3445501⟩,
  ⟨3127215,3445460⟩,
  ⟨3127168,3445418⟩,
  ⟨3127121,3445377⟩,
  ⟨3127074,3445336⟩,
  ⟨3127027,3445294⟩,
  ⟨3126979,3445253⟩,
  ⟨3126932,3445212⟩,
  ⟨3126885,3445170⟩,
  ⟨3126838,3445129⟩
]

theorem screenA109300Block13056_13088 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13056 screenA109300Boundary13088 screenA109300Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13056 screenA109300Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13088_13120 : List CellEndpoint := [
  ⟨3126791,3445088⟩,
  ⟨3126744,3445047⟩,
  ⟨3126697,3445005⟩,
  ⟨3126649,3444964⟩,
  ⟨3126602,3444923⟩,
  ⟨3126555,3444881⟩,
  ⟨3126508,3444840⟩,
  ⟨3126461,3444799⟩,
  ⟨3126414,3444757⟩,
  ⟨3126367,3444716⟩,
  ⟨3126319,3444675⟩,
  ⟨3126272,3444634⟩,
  ⟨3126225,3444592⟩,
  ⟨3126178,3444551⟩,
  ⟨3126131,3444510⟩,
  ⟨3126084,3444469⟩,
  ⟨3126037,3444427⟩,
  ⟨3125990,3444386⟩,
  ⟨3125943,3444345⟩,
  ⟨3125896,3444304⟩,
  ⟨3125848,3444262⟩,
  ⟨3125801,3444221⟩,
  ⟨3125754,3444180⟩,
  ⟨3125707,3444139⟩,
  ⟨3125660,3444097⟩,
  ⟨3125613,3444056⟩,
  ⟨3125566,3444015⟩,
  ⟨3125519,3443974⟩,
  ⟨3125472,3443932⟩,
  ⟨3125425,3443891⟩,
  ⟨3125378,3443850⟩,
  ⟨3125331,3443809⟩
]

theorem screenA109300Block13088_13120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13088 screenA109300Boundary13120 screenA109300Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13088 screenA109300Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13120_13152 : List CellEndpoint := [
  ⟨3125283,3443767⟩,
  ⟨3125236,3443726⟩,
  ⟨3125189,3443685⟩,
  ⟨3125142,3443644⟩,
  ⟨3125095,3443603⟩,
  ⟨3125048,3443561⟩,
  ⟨3125001,3443520⟩,
  ⟨3124954,3443479⟩,
  ⟨3124907,3443438⟩,
  ⟨3124860,3443397⟩,
  ⟨3124813,3443355⟩,
  ⟨3124766,3443314⟩,
  ⟨3124719,3443273⟩,
  ⟨3124672,3443232⟩,
  ⟨3124625,3443191⟩,
  ⟨3124578,3443150⟩,
  ⟨3124531,3443108⟩,
  ⟨3124484,3443067⟩,
  ⟨3124437,3443026⟩,
  ⟨3124390,3442985⟩,
  ⟨3124343,3442944⟩,
  ⟨3124296,3442902⟩,
  ⟨3124249,3442861⟩,
  ⟨3124202,3442820⟩,
  ⟨3124155,3442779⟩,
  ⟨3124108,3442738⟩,
  ⟨3124061,3442697⟩,
  ⟨3124014,3442656⟩,
  ⟨3123967,3442614⟩,
  ⟨3123920,3442573⟩,
  ⟨3123873,3442532⟩,
  ⟨3123826,3442491⟩
]

theorem screenA109300Block13120_13152 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13120 screenA109300Boundary13152 screenA109300Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13120 screenA109300Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13152_13184 : List CellEndpoint := [
  ⟨3123779,3442450⟩,
  ⟨3123732,3442409⟩,
  ⟨3123685,3442368⟩,
  ⟨3123638,3442327⟩,
  ⟨3123591,3442285⟩,
  ⟨3123544,3442244⟩,
  ⟨3123497,3442203⟩,
  ⟨3123450,3442162⟩,
  ⟨3123403,3442121⟩,
  ⟨3123356,3442080⟩,
  ⟨3123309,3442039⟩,
  ⟨3123262,3441998⟩,
  ⟨3123215,3441957⟩,
  ⟨3123168,3441915⟩,
  ⟨3123121,3441874⟩,
  ⟨3123074,3441833⟩,
  ⟨3123027,3441792⟩,
  ⟨3122980,3441751⟩,
  ⟨3122934,3441710⟩,
  ⟨3122887,3441669⟩,
  ⟨3122840,3441628⟩,
  ⟨3122793,3441587⟩,
  ⟨3122746,3441546⟩,
  ⟨3122699,3441505⟩,
  ⟨3122652,3441464⟩,
  ⟨3122605,3441422⟩,
  ⟨3122558,3441381⟩,
  ⟨3122511,3441340⟩,
  ⟨3122464,3441299⟩,
  ⟨3122417,3441258⟩,
  ⟨3122370,3441217⟩,
  ⟨3122324,3441176⟩
]

theorem screenA109300Block13152_13184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13152 screenA109300Boundary13184 screenA109300Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13152 screenA109300Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13184_13216 : List CellEndpoint := [
  ⟨3122277,3441135⟩,
  ⟨3122230,3441094⟩,
  ⟨3122183,3441053⟩,
  ⟨3122136,3441012⟩,
  ⟨3122089,3440971⟩,
  ⟨3122042,3440930⟩,
  ⟨3121995,3440889⟩,
  ⟨3121948,3440848⟩,
  ⟨3121902,3440807⟩,
  ⟨3121855,3440766⟩,
  ⟨3121808,3440725⟩,
  ⟨3121761,3440684⟩,
  ⟨3121714,3440643⟩,
  ⟨3121667,3440602⟩,
  ⟨3121620,3440561⟩,
  ⟨3121574,3440520⟩,
  ⟨3121527,3440479⟩,
  ⟨3121480,3440438⟩,
  ⟨3121433,3440397⟩,
  ⟨3121386,3440356⟩,
  ⟨3121339,3440315⟩,
  ⟨3121292,3440274⟩,
  ⟨3121246,3440233⟩,
  ⟨3121199,3440192⟩,
  ⟨3121152,3440151⟩,
  ⟨3121105,3440110⟩,
  ⟨3121058,3440069⟩,
  ⟨3121011,3440028⟩,
  ⟨3120965,3439987⟩,
  ⟨3120918,3439946⟩,
  ⟨3120871,3439905⟩,
  ⟨3120824,3439864⟩
]

theorem screenA109300Block13184_13216 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13184 screenA109300Boundary13216 screenA109300Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13184 screenA109300Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13216_13248 : List CellEndpoint := [
  ⟨3120777,3439823⟩,
  ⟨3120731,3439782⟩,
  ⟨3120684,3439741⟩,
  ⟨3120637,3439700⟩,
  ⟨3120590,3439659⟩,
  ⟨3120543,3439618⟩,
  ⟨3120497,3439577⟩,
  ⟨3120450,3439536⟩,
  ⟨3120403,3439495⟩,
  ⟨3120356,3439454⟩,
  ⟨3120309,3439414⟩,
  ⟨3120263,3439373⟩,
  ⟨3120216,3439332⟩,
  ⟨3120169,3439291⟩,
  ⟨3120122,3439250⟩,
  ⟨3120075,3439209⟩,
  ⟨3120029,3439168⟩,
  ⟨3119982,3439127⟩,
  ⟨3119935,3439086⟩,
  ⟨3119888,3439045⟩,
  ⟨3119842,3439004⟩,
  ⟨3119795,3438963⟩,
  ⟨3119748,3438923⟩,
  ⟨3119701,3438882⟩,
  ⟨3119655,3438841⟩,
  ⟨3119608,3438800⟩,
  ⟨3119561,3438759⟩,
  ⟨3119514,3438718⟩,
  ⟨3119468,3438677⟩,
  ⟨3119421,3438636⟩,
  ⟨3119374,3438595⟩,
  ⟨3119327,3438555⟩
]

theorem screenA109300Block13216_13248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13216 screenA109300Boundary13248 screenA109300Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13216 screenA109300Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13248_13280 : List CellEndpoint := [
  ⟨3119281,3438514⟩,
  ⟨3119234,3438473⟩,
  ⟨3119187,3438432⟩,
  ⟨3119140,3438391⟩,
  ⟨3119094,3438350⟩,
  ⟨3119047,3438309⟩,
  ⟨3119000,3438268⟩,
  ⟨3118954,3438228⟩,
  ⟨3118907,3438187⟩,
  ⟨3118860,3438146⟩,
  ⟨3118813,3438105⟩,
  ⟨3118767,3438064⟩,
  ⟨3118720,3438023⟩,
  ⟨3118673,3437983⟩,
  ⟨3118627,3437942⟩,
  ⟨3118580,3437901⟩,
  ⟨3118533,3437860⟩,
  ⟨3118487,3437819⟩,
  ⟨3118440,3437778⟩,
  ⟨3118393,3437738⟩,
  ⟨3118347,3437697⟩,
  ⟨3118300,3437656⟩,
  ⟨3118253,3437615⟩,
  ⟨3118207,3437574⟩,
  ⟨3118160,3437533⟩,
  ⟨3118113,3437493⟩,
  ⟨3118067,3437452⟩,
  ⟨3118020,3437411⟩,
  ⟨3117973,3437370⟩,
  ⟨3117927,3437329⟩,
  ⟨3117880,3437289⟩,
  ⟨3117833,3437248⟩
]

theorem screenA109300Block13248_13280 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13248 screenA109300Boundary13280 screenA109300Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13248 screenA109300Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows13280_13312 : List CellEndpoint := [
  ⟨3117787,3437207⟩,
  ⟨3117740,3437166⟩,
  ⟨3117693,3437125⟩,
  ⟨3117647,3437085⟩,
  ⟨3117600,3437044⟩,
  ⟨3117553,3437003⟩,
  ⟨3117507,3436962⟩,
  ⟨3117460,3436922⟩,
  ⟨3117413,3436881⟩,
  ⟨3117367,3436840⟩,
  ⟨3117320,3436799⟩,
  ⟨3117274,3436759⟩,
  ⟨3117227,3436718⟩,
  ⟨3117180,3436677⟩,
  ⟨3117134,3436636⟩,
  ⟨3117087,3436596⟩,
  ⟨3117040,3436555⟩,
  ⟨3116994,3436514⟩,
  ⟨3116947,3436473⟩,
  ⟨3116901,3436433⟩,
  ⟨3116854,3436392⟩,
  ⟨3116807,3436351⟩,
  ⟨3116761,3436310⟩,
  ⟨3116714,3436270⟩,
  ⟨3116668,3436229⟩,
  ⟨3116621,3436188⟩,
  ⟨3116574,3436147⟩,
  ⟨3116528,3436107⟩,
  ⟨3116481,3436066⟩,
  ⟨3116435,3436025⟩,
  ⟨3116388,3435985⟩,
  ⟨3116342,3435944⟩
]

theorem screenA109300Block13280_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13280 screenA109300Boundary13312 screenA109300Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 13280 screenA109300Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12800_12864 : List CellEndpoint := screenA109300Rows12800_12832++screenA109300Rows12832_12864
theorem screenA109300Block12800_12864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12800 screenA109300Boundary12864 screenA109300Rows12800_12864 :=
  screenA109300Block12800_12832.append screenA109300Block12832_12864

def screenA109300Rows12864_12928 : List CellEndpoint := screenA109300Rows12864_12896++screenA109300Rows12896_12928
theorem screenA109300Block12864_12928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12864 screenA109300Boundary12928 screenA109300Rows12864_12928 :=
  screenA109300Block12864_12896.append screenA109300Block12896_12928

def screenA109300Rows12800_12928 : List CellEndpoint := screenA109300Rows12800_12864++screenA109300Rows12864_12928
theorem screenA109300Block12800_12928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12800 screenA109300Boundary12928 screenA109300Rows12800_12928 :=
  screenA109300Block12800_12864.append screenA109300Block12864_12928

def screenA109300Rows12928_12992 : List CellEndpoint := screenA109300Rows12928_12960++screenA109300Rows12960_12992
theorem screenA109300Block12928_12992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12928 screenA109300Boundary12992 screenA109300Rows12928_12992 :=
  screenA109300Block12928_12960.append screenA109300Block12960_12992

def screenA109300Rows12992_13056 : List CellEndpoint := screenA109300Rows12992_13024++screenA109300Rows13024_13056
theorem screenA109300Block12992_13056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12992 screenA109300Boundary13056 screenA109300Rows12992_13056 :=
  screenA109300Block12992_13024.append screenA109300Block13024_13056

def screenA109300Rows12928_13056 : List CellEndpoint := screenA109300Rows12928_12992++screenA109300Rows12992_13056
theorem screenA109300Block12928_13056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12928 screenA109300Boundary13056 screenA109300Rows12928_13056 :=
  screenA109300Block12928_12992.append screenA109300Block12992_13056

def screenA109300Rows12800_13056 : List CellEndpoint := screenA109300Rows12800_12928++screenA109300Rows12928_13056
theorem screenA109300Block12800_13056 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12800 screenA109300Boundary13056 screenA109300Rows12800_13056 :=
  screenA109300Block12800_12928.append screenA109300Block12928_13056

def screenA109300Rows13056_13120 : List CellEndpoint := screenA109300Rows13056_13088++screenA109300Rows13088_13120
theorem screenA109300Block13056_13120 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13056 screenA109300Boundary13120 screenA109300Rows13056_13120 :=
  screenA109300Block13056_13088.append screenA109300Block13088_13120

def screenA109300Rows13120_13184 : List CellEndpoint := screenA109300Rows13120_13152++screenA109300Rows13152_13184
theorem screenA109300Block13120_13184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13120 screenA109300Boundary13184 screenA109300Rows13120_13184 :=
  screenA109300Block13120_13152.append screenA109300Block13152_13184

def screenA109300Rows13056_13184 : List CellEndpoint := screenA109300Rows13056_13120++screenA109300Rows13120_13184
theorem screenA109300Block13056_13184 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13056 screenA109300Boundary13184 screenA109300Rows13056_13184 :=
  screenA109300Block13056_13120.append screenA109300Block13120_13184

def screenA109300Rows13184_13248 : List CellEndpoint := screenA109300Rows13184_13216++screenA109300Rows13216_13248
theorem screenA109300Block13184_13248 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13184 screenA109300Boundary13248 screenA109300Rows13184_13248 :=
  screenA109300Block13184_13216.append screenA109300Block13216_13248

def screenA109300Rows13248_13312 : List CellEndpoint := screenA109300Rows13248_13280++screenA109300Rows13280_13312
theorem screenA109300Block13248_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13248 screenA109300Boundary13312 screenA109300Rows13248_13312 :=
  screenA109300Block13248_13280.append screenA109300Block13280_13312

def screenA109300Rows13184_13312 : List CellEndpoint := screenA109300Rows13184_13248++screenA109300Rows13248_13312
theorem screenA109300Block13184_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13184 screenA109300Boundary13312 screenA109300Rows13184_13312 :=
  screenA109300Block13184_13248.append screenA109300Block13248_13312

def screenA109300Rows13056_13312 : List CellEndpoint := screenA109300Rows13056_13184++screenA109300Rows13184_13312
theorem screenA109300Block13056_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary13056 screenA109300Boundary13312 screenA109300Rows13056_13312 :=
  screenA109300Block13056_13184.append screenA109300Block13184_13312

def screenA109300Rows12800_13312 : List CellEndpoint := screenA109300Rows12800_13056++screenA109300Rows13056_13312
theorem screenA109300Block12800_13312 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12800 screenA109300Boundary13312 screenA109300Rows12800_13312 :=
  screenA109300Block12800_13056.append screenA109300Block13056_13312

end V8.RealModel.ScreenGrid
