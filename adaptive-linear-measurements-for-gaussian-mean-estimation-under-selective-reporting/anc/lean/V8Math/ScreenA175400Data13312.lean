import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows13312_13344 : List CellEndpoint := [
  ⟨3263763,3569991⟩,
  ⟨3263719,3569952⟩,
  ⟨3263675,3569912⟩,
  ⟨3263630,3569873⟩,
  ⟨3263586,3569834⟩,
  ⟨3263541,3569794⟩,
  ⟨3263497,3569755⟩,
  ⟨3263453,3569716⟩,
  ⟨3263408,3569676⟩,
  ⟨3263364,3569637⟩,
  ⟨3263320,3569598⟩,
  ⟨3263275,3569558⟩,
  ⟨3263231,3569519⟩,
  ⟨3263187,3569480⟩,
  ⟨3263142,3569440⟩,
  ⟨3263098,3569401⟩,
  ⟨3263054,3569362⟩,
  ⟨3263009,3569322⟩,
  ⟨3262965,3569283⟩,
  ⟨3262921,3569244⟩,
  ⟨3262876,3569204⟩,
  ⟨3262832,3569165⟩,
  ⟨3262788,3569126⟩,
  ⟨3262743,3569086⟩,
  ⟨3262699,3569047⟩,
  ⟨3262655,3569008⟩,
  ⟨3262611,3568969⟩,
  ⟨3262566,3568929⟩,
  ⟨3262522,3568890⟩,
  ⟨3262478,3568851⟩,
  ⟨3262433,3568811⟩,
  ⟨3262389,3568772⟩
]

theorem screenA175400Block13312_13344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary13344 screenA175400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13312 screenA175400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13344_13376 : List CellEndpoint := [
  ⟨3262345,3568733⟩,
  ⟨3262300,3568694⟩,
  ⟨3262256,3568654⟩,
  ⟨3262212,3568615⟩,
  ⟨3262168,3568576⟩,
  ⟨3262123,3568537⟩,
  ⟨3262079,3568497⟩,
  ⟨3262035,3568458⟩,
  ⟨3261991,3568419⟩,
  ⟨3261946,3568380⟩,
  ⟨3261902,3568340⟩,
  ⟨3261858,3568301⟩,
  ⟨3261813,3568262⟩,
  ⟨3261769,3568223⟩,
  ⟨3261725,3568183⟩,
  ⟨3261681,3568144⟩,
  ⟨3261636,3568105⟩,
  ⟨3261592,3568066⟩,
  ⟨3261548,3568026⟩,
  ⟨3261504,3567987⟩,
  ⟨3261459,3567948⟩,
  ⟨3261415,3567909⟩,
  ⟨3261371,3567869⟩,
  ⟨3261327,3567830⟩,
  ⟨3261282,3567791⟩,
  ⟨3261238,3567752⟩,
  ⟨3261194,3567713⟩,
  ⟨3261150,3567673⟩,
  ⟨3261106,3567634⟩,
  ⟨3261061,3567595⟩,
  ⟨3261017,3567556⟩,
  ⟨3260973,3567517⟩
]

theorem screenA175400Block13344_13376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13344 screenA175400Boundary13376 screenA175400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13344 screenA175400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13376_13408 : List CellEndpoint := [
  ⟨3260929,3567477⟩,
  ⟨3260884,3567438⟩,
  ⟨3260840,3567399⟩,
  ⟨3260796,3567360⟩,
  ⟨3260752,3567321⟩,
  ⟨3260708,3567281⟩,
  ⟨3260663,3567242⟩,
  ⟨3260619,3567203⟩,
  ⟨3260575,3567164⟩,
  ⟨3260531,3567125⟩,
  ⟨3260487,3567086⟩,
  ⟨3260443,3567046⟩,
  ⟨3260398,3567007⟩,
  ⟨3260354,3566968⟩,
  ⟨3260310,3566929⟩,
  ⟨3260266,3566890⟩,
  ⟨3260222,3566851⟩,
  ⟨3260177,3566812⟩,
  ⟨3260133,3566772⟩,
  ⟨3260089,3566733⟩,
  ⟨3260045,3566694⟩,
  ⟨3260001,3566655⟩,
  ⟨3259957,3566616⟩,
  ⟨3259912,3566577⟩,
  ⟨3259868,3566538⟩,
  ⟨3259824,3566498⟩,
  ⟨3259780,3566459⟩,
  ⟨3259736,3566420⟩,
  ⟨3259692,3566381⟩,
  ⟨3259648,3566342⟩,
  ⟨3259603,3566303⟩,
  ⟨3259559,3566264⟩
]

theorem screenA175400Block13376_13408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13376 screenA175400Boundary13408 screenA175400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13376 screenA175400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13408_13440 : List CellEndpoint := [
  ⟨3259515,3566225⟩,
  ⟨3259471,3566185⟩,
  ⟨3259427,3566146⟩,
  ⟨3259383,3566107⟩,
  ⟨3259339,3566068⟩,
  ⟨3259295,3566029⟩,
  ⟨3259250,3565990⟩,
  ⟨3259206,3565951⟩,
  ⟨3259162,3565912⟩,
  ⟨3259118,3565873⟩,
  ⟨3259074,3565834⟩,
  ⟨3259030,3565795⟩,
  ⟨3258986,3565755⟩,
  ⟨3258942,3565716⟩,
  ⟨3258898,3565677⟩,
  ⟨3258853,3565638⟩,
  ⟨3258809,3565599⟩,
  ⟨3258765,3565560⟩,
  ⟨3258721,3565521⟩,
  ⟨3258677,3565482⟩,
  ⟨3258633,3565443⟩,
  ⟨3258589,3565404⟩,
  ⟨3258545,3565365⟩,
  ⟨3258501,3565326⟩,
  ⟨3258457,3565287⟩,
  ⟨3258413,3565248⟩,
  ⟨3258368,3565209⟩,
  ⟨3258324,3565169⟩,
  ⟨3258280,3565130⟩,
  ⟨3258236,3565091⟩,
  ⟨3258192,3565052⟩,
  ⟨3258148,3565013⟩
]

theorem screenA175400Block13408_13440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13408 screenA175400Boundary13440 screenA175400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13408 screenA175400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13440_13472 : List CellEndpoint := [
  ⟨3258104,3564974⟩,
  ⟨3258060,3564935⟩,
  ⟨3258016,3564896⟩,
  ⟨3257972,3564857⟩,
  ⟨3257928,3564818⟩,
  ⟨3257884,3564779⟩,
  ⟨3257840,3564740⟩,
  ⟨3257796,3564701⟩,
  ⟨3257752,3564662⟩,
  ⟨3257708,3564623⟩,
  ⟨3257664,3564584⟩,
  ⟨3257620,3564545⟩,
  ⟨3257576,3564506⟩,
  ⟨3257532,3564467⟩,
  ⟨3257488,3564428⟩,
  ⟨3257444,3564389⟩,
  ⟨3257399,3564350⟩,
  ⟨3257355,3564311⟩,
  ⟨3257311,3564272⟩,
  ⟨3257267,3564233⟩,
  ⟨3257223,3564194⟩,
  ⟨3257179,3564155⟩,
  ⟨3257135,3564116⟩,
  ⟨3257091,3564077⟩,
  ⟨3257047,3564038⟩,
  ⟨3257003,3563999⟩,
  ⟨3256959,3563960⟩,
  ⟨3256915,3563921⟩,
  ⟨3256871,3563882⟩,
  ⟨3256828,3563844⟩,
  ⟨3256784,3563805⟩,
  ⟨3256740,3563766⟩
]

theorem screenA175400Block13440_13472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13440 screenA175400Boundary13472 screenA175400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13440 screenA175400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13472_13504 : List CellEndpoint := [
  ⟨3256696,3563727⟩,
  ⟨3256652,3563688⟩,
  ⟨3256608,3563649⟩,
  ⟨3256564,3563610⟩,
  ⟨3256520,3563571⟩,
  ⟨3256476,3563532⟩,
  ⟨3256432,3563493⟩,
  ⟨3256388,3563454⟩,
  ⟨3256344,3563415⟩,
  ⟨3256300,3563376⟩,
  ⟨3256256,3563337⟩,
  ⟨3256212,3563298⟩,
  ⟨3256168,3563259⟩,
  ⟨3256124,3563221⟩,
  ⟨3256080,3563182⟩,
  ⟨3256036,3563143⟩,
  ⟨3255992,3563104⟩,
  ⟨3255948,3563065⟩,
  ⟨3255904,3563026⟩,
  ⟨3255860,3562987⟩,
  ⟨3255816,3562948⟩,
  ⟨3255773,3562909⟩,
  ⟨3255729,3562870⟩,
  ⟨3255685,3562831⟩,
  ⟨3255641,3562793⟩,
  ⟨3255597,3562754⟩,
  ⟨3255553,3562715⟩,
  ⟨3255509,3562676⟩,
  ⟨3255465,3562637⟩,
  ⟨3255421,3562598⟩,
  ⟨3255377,3562559⟩,
  ⟨3255333,3562520⟩
]

theorem screenA175400Block13472_13504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13472 screenA175400Boundary13504 screenA175400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13472 screenA175400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13504_13536 : List CellEndpoint := [
  ⟨3255289,3562482⟩,
  ⟨3255246,3562443⟩,
  ⟨3255202,3562404⟩,
  ⟨3255158,3562365⟩,
  ⟨3255114,3562326⟩,
  ⟨3255070,3562287⟩,
  ⟨3255026,3562248⟩,
  ⟨3254982,3562210⟩,
  ⟨3254938,3562171⟩,
  ⟨3254894,3562132⟩,
  ⟨3254851,3562093⟩,
  ⟨3254807,3562054⟩,
  ⟨3254763,3562015⟩,
  ⟨3254719,3561976⟩,
  ⟨3254675,3561938⟩,
  ⟨3254631,3561899⟩,
  ⟨3254587,3561860⟩,
  ⟨3254544,3561821⟩,
  ⟨3254500,3561782⟩,
  ⟨3254456,3561744⟩,
  ⟨3254412,3561705⟩,
  ⟨3254368,3561666⟩,
  ⟨3254324,3561627⟩,
  ⟨3254280,3561588⟩,
  ⟨3254237,3561549⟩,
  ⟨3254193,3561511⟩,
  ⟨3254149,3561472⟩,
  ⟨3254105,3561433⟩,
  ⟨3254061,3561394⟩,
  ⟨3254017,3561355⟩,
  ⟨3253974,3561317⟩,
  ⟨3253930,3561278⟩
]

theorem screenA175400Block13504_13536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13504 screenA175400Boundary13536 screenA175400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13504 screenA175400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13536_13568 : List CellEndpoint := [
  ⟨3253886,3561239⟩,
  ⟨3253842,3561200⟩,
  ⟨3253798,3561161⟩,
  ⟨3253755,3561123⟩,
  ⟨3253711,3561084⟩,
  ⟨3253667,3561045⟩,
  ⟨3253623,3561006⟩,
  ⟨3253579,3560968⟩,
  ⟨3253535,3560929⟩,
  ⟨3253492,3560890⟩,
  ⟨3253448,3560851⟩,
  ⟨3253404,3560813⟩,
  ⟨3253360,3560774⟩,
  ⟨3253317,3560735⟩,
  ⟨3253273,3560696⟩,
  ⟨3253229,3560657⟩,
  ⟨3253185,3560619⟩,
  ⟨3253141,3560580⟩,
  ⟨3253098,3560541⟩,
  ⟨3253054,3560503⟩,
  ⟨3253010,3560464⟩,
  ⟨3252966,3560425⟩,
  ⟨3252923,3560386⟩,
  ⟨3252879,3560348⟩,
  ⟨3252835,3560309⟩,
  ⟨3252791,3560270⟩,
  ⟨3252747,3560231⟩,
  ⟨3252704,3560193⟩,
  ⟨3252660,3560154⟩,
  ⟨3252616,3560115⟩,
  ⟨3252572,3560076⟩,
  ⟨3252529,3560038⟩
]

theorem screenA175400Block13536_13568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13536 screenA175400Boundary13568 screenA175400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13536 screenA175400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13568_13600 : List CellEndpoint := [
  ⟨3252485,3559999⟩,
  ⟨3252441,3559960⟩,
  ⟨3252397,3559922⟩,
  ⟨3252354,3559883⟩,
  ⟨3252310,3559844⟩,
  ⟨3252266,3559806⟩,
  ⟨3252223,3559767⟩,
  ⟨3252179,3559728⟩,
  ⟨3252135,3559689⟩,
  ⟨3252091,3559651⟩,
  ⟨3252048,3559612⟩,
  ⟨3252004,3559573⟩,
  ⟨3251960,3559535⟩,
  ⟨3251917,3559496⟩,
  ⟨3251873,3559457⟩,
  ⟨3251829,3559419⟩,
  ⟨3251785,3559380⟩,
  ⟨3251742,3559341⟩,
  ⟨3251698,3559303⟩,
  ⟨3251654,3559264⟩,
  ⟨3251611,3559225⟩,
  ⟨3251567,3559187⟩,
  ⟨3251523,3559148⟩,
  ⟨3251479,3559109⟩,
  ⟨3251436,3559071⟩,
  ⟨3251392,3559032⟩,
  ⟨3251348,3558993⟩,
  ⟨3251305,3558955⟩,
  ⟨3251261,3558916⟩,
  ⟨3251217,3558878⟩,
  ⟨3251174,3558839⟩,
  ⟨3251130,3558800⟩
]

theorem screenA175400Block13568_13600 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13568 screenA175400Boundary13600 screenA175400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13568 screenA175400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13600_13632 : List CellEndpoint := [
  ⟨3251086,3558762⟩,
  ⟨3251043,3558723⟩,
  ⟨3250999,3558684⟩,
  ⟨3250955,3558646⟩,
  ⟨3250912,3558607⟩,
  ⟨3250868,3558569⟩,
  ⟨3250824,3558530⟩,
  ⟨3250781,3558491⟩,
  ⟨3250737,3558453⟩,
  ⟨3250693,3558414⟩,
  ⟨3250650,3558375⟩,
  ⟨3250606,3558337⟩,
  ⟨3250562,3558298⟩,
  ⟨3250519,3558260⟩,
  ⟨3250475,3558221⟩,
  ⟨3250432,3558182⟩,
  ⟨3250388,3558144⟩,
  ⟨3250344,3558105⟩,
  ⟨3250301,3558067⟩,
  ⟨3250257,3558028⟩,
  ⟨3250213,3557990⟩,
  ⟨3250170,3557951⟩,
  ⟨3250126,3557912⟩,
  ⟨3250083,3557874⟩,
  ⟨3250039,3557835⟩,
  ⟨3249995,3557797⟩,
  ⟨3249952,3557758⟩,
  ⟨3249908,3557720⟩,
  ⟨3249865,3557681⟩,
  ⟨3249821,3557642⟩,
  ⟨3249777,3557604⟩,
  ⟨3249734,3557565⟩
]

theorem screenA175400Block13600_13632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13600 screenA175400Boundary13632 screenA175400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13600 screenA175400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13632_13664 : List CellEndpoint := [
  ⟨3249690,3557527⟩,
  ⟨3249647,3557488⟩,
  ⟨3249603,3557450⟩,
  ⟨3249559,3557411⟩,
  ⟨3249516,3557373⟩,
  ⟨3249472,3557334⟩,
  ⟨3249429,3557295⟩,
  ⟨3249385,3557257⟩,
  ⟨3249341,3557218⟩,
  ⟨3249298,3557180⟩,
  ⟨3249254,3557141⟩,
  ⟨3249211,3557103⟩,
  ⟨3249167,3557064⟩,
  ⟨3249124,3557026⟩,
  ⟨3249080,3556987⟩,
  ⟨3249037,3556949⟩,
  ⟨3248993,3556910⟩,
  ⟨3248949,3556872⟩,
  ⟨3248906,3556833⟩,
  ⟨3248862,3556795⟩,
  ⟨3248819,3556756⟩,
  ⟨3248775,3556718⟩,
  ⟨3248732,3556679⟩,
  ⟨3248688,3556641⟩,
  ⟨3248645,3556602⟩,
  ⟨3248601,3556564⟩,
  ⟨3248558,3556525⟩,
  ⟨3248514,3556487⟩,
  ⟨3248470,3556448⟩,
  ⟨3248427,3556410⟩,
  ⟨3248383,3556371⟩,
  ⟨3248340,3556333⟩
]

theorem screenA175400Block13632_13664 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13632 screenA175400Boundary13664 screenA175400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13632 screenA175400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13664_13696 : List CellEndpoint := [
  ⟨3248296,3556294⟩,
  ⟨3248253,3556256⟩,
  ⟨3248209,3556217⟩,
  ⟨3248166,3556179⟩,
  ⟨3248122,3556140⟩,
  ⟨3248079,3556102⟩,
  ⟨3248035,3556064⟩,
  ⟨3247992,3556025⟩,
  ⟨3247948,3555987⟩,
  ⟨3247905,3555948⟩,
  ⟨3247861,3555910⟩,
  ⟨3247818,3555871⟩,
  ⟨3247774,3555833⟩,
  ⟨3247731,3555794⟩,
  ⟨3247687,3555756⟩,
  ⟨3247644,3555718⟩,
  ⟨3247601,3555679⟩,
  ⟨3247557,3555641⟩,
  ⟨3247514,3555602⟩,
  ⟨3247470,3555564⟩,
  ⟨3247427,3555525⟩,
  ⟨3247383,3555487⟩,
  ⟨3247340,3555449⟩,
  ⟨3247296,3555410⟩,
  ⟨3247253,3555372⟩,
  ⟨3247209,3555333⟩,
  ⟨3247166,3555295⟩,
  ⟨3247122,3555256⟩,
  ⟨3247079,3555218⟩,
  ⟨3247036,3555180⟩,
  ⟨3246992,3555141⟩,
  ⟨3246949,3555103⟩
]

theorem screenA175400Block13664_13696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13664 screenA175400Boundary13696 screenA175400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13664 screenA175400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13696_13728 : List CellEndpoint := [
  ⟨3246905,3555064⟩,
  ⟨3246862,3555026⟩,
  ⟨3246818,3554988⟩,
  ⟨3246775,3554949⟩,
  ⟨3246731,3554911⟩,
  ⟨3246688,3554873⟩,
  ⟨3246645,3554834⟩,
  ⟨3246601,3554796⟩,
  ⟨3246558,3554757⟩,
  ⟨3246514,3554719⟩,
  ⟨3246471,3554681⟩,
  ⟨3246428,3554642⟩,
  ⟨3246384,3554604⟩,
  ⟨3246341,3554566⟩,
  ⟨3246297,3554527⟩,
  ⟨3246254,3554489⟩,
  ⟨3246210,3554450⟩,
  ⟨3246167,3554412⟩,
  ⟨3246124,3554374⟩,
  ⟨3246080,3554335⟩,
  ⟨3246037,3554297⟩,
  ⟨3245993,3554259⟩,
  ⟨3245950,3554220⟩,
  ⟨3245907,3554182⟩,
  ⟨3245863,3554144⟩,
  ⟨3245820,3554105⟩,
  ⟨3245777,3554067⟩,
  ⟨3245733,3554029⟩,
  ⟨3245690,3553990⟩,
  ⟨3245646,3553952⟩,
  ⟨3245603,3553914⟩,
  ⟨3245560,3553875⟩
]

theorem screenA175400Block13696_13728 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13696 screenA175400Boundary13728 screenA175400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13696 screenA175400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13728_13760 : List CellEndpoint := [
  ⟨3245516,3553837⟩,
  ⟨3245473,3553799⟩,
  ⟨3245430,3553760⟩,
  ⟨3245386,3553722⟩,
  ⟨3245343,3553684⟩,
  ⟨3245299,3553646⟩,
  ⟨3245256,3553607⟩,
  ⟨3245213,3553569⟩,
  ⟨3245169,3553531⟩,
  ⟨3245126,3553492⟩,
  ⟨3245083,3553454⟩,
  ⟨3245039,3553416⟩,
  ⟨3244996,3553377⟩,
  ⟨3244953,3553339⟩,
  ⟨3244909,3553301⟩,
  ⟨3244866,3553263⟩,
  ⟨3244823,3553224⟩,
  ⟨3244779,3553186⟩,
  ⟨3244736,3553148⟩,
  ⟨3244693,3553110⟩,
  ⟨3244649,3553071⟩,
  ⟨3244606,3553033⟩,
  ⟨3244563,3552995⟩,
  ⟨3244519,3552956⟩,
  ⟨3244476,3552918⟩,
  ⟨3244433,3552880⟩,
  ⟨3244390,3552842⟩,
  ⟨3244346,3552803⟩,
  ⟨3244303,3552765⟩,
  ⟨3244260,3552727⟩,
  ⟨3244216,3552689⟩,
  ⟨3244173,3552650⟩
]

theorem screenA175400Block13728_13760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13728 screenA175400Boundary13760 screenA175400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13728 screenA175400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13760_13792 : List CellEndpoint := [
  ⟨3244130,3552612⟩,
  ⟨3244087,3552574⟩,
  ⟨3244043,3552536⟩,
  ⟨3244000,3552498⟩,
  ⟨3243957,3552459⟩,
  ⟨3243913,3552421⟩,
  ⟨3243870,3552383⟩,
  ⟨3243827,3552345⟩,
  ⟨3243784,3552306⟩,
  ⟨3243740,3552268⟩,
  ⟨3243697,3552230⟩,
  ⟨3243654,3552192⟩,
  ⟨3243611,3552154⟩,
  ⟨3243567,3552115⟩,
  ⟨3243524,3552077⟩,
  ⟨3243481,3552039⟩,
  ⟨3243438,3552001⟩,
  ⟨3243394,3551962⟩,
  ⟨3243351,3551924⟩,
  ⟨3243308,3551886⟩,
  ⟨3243265,3551848⟩,
  ⟨3243221,3551810⟩,
  ⟨3243178,3551772⟩,
  ⟨3243135,3551733⟩,
  ⟨3243092,3551695⟩,
  ⟨3243048,3551657⟩,
  ⟨3243005,3551619⟩,
  ⟨3242962,3551581⟩,
  ⟨3242919,3551542⟩,
  ⟨3242876,3551504⟩,
  ⟨3242832,3551466⟩,
  ⟨3242789,3551428⟩
]

theorem screenA175400Block13760_13792 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13760 screenA175400Boundary13792 screenA175400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13760 screenA175400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13792_13824 : List CellEndpoint := [
  ⟨3242746,3551390⟩,
  ⟨3242703,3551352⟩,
  ⟨3242659,3551313⟩,
  ⟨3242616,3551275⟩,
  ⟨3242573,3551237⟩,
  ⟨3242530,3551199⟩,
  ⟨3242487,3551161⟩,
  ⟨3242443,3551123⟩,
  ⟨3242400,3551085⟩,
  ⟨3242357,3551046⟩,
  ⟨3242314,3551008⟩,
  ⟨3242271,3550970⟩,
  ⟨3242227,3550932⟩,
  ⟨3242184,3550894⟩,
  ⟨3242141,3550856⟩,
  ⟨3242098,3550818⟩,
  ⟨3242055,3550780⟩,
  ⟨3242012,3550741⟩,
  ⟨3241968,3550703⟩,
  ⟨3241925,3550665⟩,
  ⟨3241882,3550627⟩,
  ⟨3241839,3550589⟩,
  ⟨3241796,3550551⟩,
  ⟨3241753,3550513⟩,
  ⟨3241709,3550475⟩,
  ⟨3241666,3550436⟩,
  ⟨3241623,3550398⟩,
  ⟨3241580,3550360⟩,
  ⟨3241537,3550322⟩,
  ⟨3241494,3550284⟩,
  ⟨3241451,3550246⟩,
  ⟨3241407,3550208⟩
]

theorem screenA175400Block13792_13824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13792 screenA175400Boundary13824 screenA175400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 13792 screenA175400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows13312_13376 : List CellEndpoint := screenA175400Rows13312_13344++screenA175400Rows13344_13376
theorem screenA175400Block13312_13376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary13376 screenA175400Rows13312_13376 :=
  screenA175400Block13312_13344.append screenA175400Block13344_13376

def screenA175400Rows13376_13440 : List CellEndpoint := screenA175400Rows13376_13408++screenA175400Rows13408_13440
theorem screenA175400Block13376_13440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13376 screenA175400Boundary13440 screenA175400Rows13376_13440 :=
  screenA175400Block13376_13408.append screenA175400Block13408_13440

def screenA175400Rows13312_13440 : List CellEndpoint := screenA175400Rows13312_13376++screenA175400Rows13376_13440
theorem screenA175400Block13312_13440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary13440 screenA175400Rows13312_13440 :=
  screenA175400Block13312_13376.append screenA175400Block13376_13440

def screenA175400Rows13440_13504 : List CellEndpoint := screenA175400Rows13440_13472++screenA175400Rows13472_13504
theorem screenA175400Block13440_13504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13440 screenA175400Boundary13504 screenA175400Rows13440_13504 :=
  screenA175400Block13440_13472.append screenA175400Block13472_13504

def screenA175400Rows13504_13568 : List CellEndpoint := screenA175400Rows13504_13536++screenA175400Rows13536_13568
theorem screenA175400Block13504_13568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13504 screenA175400Boundary13568 screenA175400Rows13504_13568 :=
  screenA175400Block13504_13536.append screenA175400Block13536_13568

def screenA175400Rows13440_13568 : List CellEndpoint := screenA175400Rows13440_13504++screenA175400Rows13504_13568
theorem screenA175400Block13440_13568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13440 screenA175400Boundary13568 screenA175400Rows13440_13568 :=
  screenA175400Block13440_13504.append screenA175400Block13504_13568

def screenA175400Rows13312_13568 : List CellEndpoint := screenA175400Rows13312_13440++screenA175400Rows13440_13568
theorem screenA175400Block13312_13568 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary13568 screenA175400Rows13312_13568 :=
  screenA175400Block13312_13440.append screenA175400Block13440_13568

def screenA175400Rows13568_13632 : List CellEndpoint := screenA175400Rows13568_13600++screenA175400Rows13600_13632
theorem screenA175400Block13568_13632 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13568 screenA175400Boundary13632 screenA175400Rows13568_13632 :=
  screenA175400Block13568_13600.append screenA175400Block13600_13632

def screenA175400Rows13632_13696 : List CellEndpoint := screenA175400Rows13632_13664++screenA175400Rows13664_13696
theorem screenA175400Block13632_13696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13632 screenA175400Boundary13696 screenA175400Rows13632_13696 :=
  screenA175400Block13632_13664.append screenA175400Block13664_13696

def screenA175400Rows13568_13696 : List CellEndpoint := screenA175400Rows13568_13632++screenA175400Rows13632_13696
theorem screenA175400Block13568_13696 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13568 screenA175400Boundary13696 screenA175400Rows13568_13696 :=
  screenA175400Block13568_13632.append screenA175400Block13632_13696

def screenA175400Rows13696_13760 : List CellEndpoint := screenA175400Rows13696_13728++screenA175400Rows13728_13760
theorem screenA175400Block13696_13760 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13696 screenA175400Boundary13760 screenA175400Rows13696_13760 :=
  screenA175400Block13696_13728.append screenA175400Block13728_13760

def screenA175400Rows13760_13824 : List CellEndpoint := screenA175400Rows13760_13792++screenA175400Rows13792_13824
theorem screenA175400Block13760_13824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13760 screenA175400Boundary13824 screenA175400Rows13760_13824 :=
  screenA175400Block13760_13792.append screenA175400Block13792_13824

def screenA175400Rows13696_13824 : List CellEndpoint := screenA175400Rows13696_13760++screenA175400Rows13760_13824
theorem screenA175400Block13696_13824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13696 screenA175400Boundary13824 screenA175400Rows13696_13824 :=
  screenA175400Block13696_13760.append screenA175400Block13760_13824

def screenA175400Rows13568_13824 : List CellEndpoint := screenA175400Rows13568_13696++screenA175400Rows13696_13824
theorem screenA175400Block13568_13824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13568 screenA175400Boundary13824 screenA175400Rows13568_13824 :=
  screenA175400Block13568_13696.append screenA175400Block13696_13824

def screenA175400Rows13312_13824 : List CellEndpoint := screenA175400Rows13312_13568++screenA175400Rows13568_13824
theorem screenA175400Block13312_13824 : GridCertificateBlock screenA175400Parameters screenA175400Boundary13312 screenA175400Boundary13824 screenA175400Rows13312_13824 :=
  screenA175400Block13312_13568.append screenA175400Block13568_13824

end V8.RealModel.ScreenGrid
