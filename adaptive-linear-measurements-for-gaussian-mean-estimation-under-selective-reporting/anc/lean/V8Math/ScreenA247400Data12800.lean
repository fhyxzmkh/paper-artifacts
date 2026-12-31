import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows12800_12832 : List CellEndpoint := [
  ⟨3388558,3684490⟩,
  ⟨3388513,3684450⟩,
  ⟨3388469,3684410⟩,
  ⟨3388424,3684370⟩,
  ⟨3388380,3684331⟩,
  ⟨3388335,3684291⟩,
  ⟨3388291,3684251⟩,
  ⟨3388246,3684211⟩,
  ⟨3388202,3684171⟩,
  ⟨3388158,3684132⟩,
  ⟨3388113,3684092⟩,
  ⟨3388069,3684052⟩,
  ⟨3388024,3684012⟩,
  ⟨3387980,3683973⟩,
  ⟨3387935,3683933⟩,
  ⟨3387891,3683893⟩,
  ⟨3387846,3683853⟩,
  ⟨3387802,3683814⟩,
  ⟨3387757,3683774⟩,
  ⟨3387713,3683734⟩,
  ⟨3387668,3683694⟩,
  ⟨3387624,3683655⟩,
  ⟨3387580,3683615⟩,
  ⟨3387535,3683575⟩,
  ⟨3387491,3683535⟩,
  ⟨3387446,3683496⟩,
  ⟨3387402,3683456⟩,
  ⟨3387357,3683416⟩,
  ⟨3387313,3683376⟩,
  ⟨3387269,3683337⟩,
  ⟨3387224,3683297⟩,
  ⟨3387180,3683257⟩
]

theorem screenA247400Block12800_12832 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12800 screenA247400Boundary12832 screenA247400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12800 screenA247400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12832_12864 : List CellEndpoint := [
  ⟨3387135,3683218⟩,
  ⟨3387091,3683178⟩,
  ⟨3387046,3683138⟩,
  ⟨3387002,3683098⟩,
  ⟨3386958,3683059⟩,
  ⟨3386913,3683019⟩,
  ⟨3386869,3682979⟩,
  ⟨3386824,3682940⟩,
  ⟨3386780,3682900⟩,
  ⟨3386736,3682860⟩,
  ⟨3386691,3682821⟩,
  ⟨3386647,3682781⟩,
  ⟨3386602,3682741⟩,
  ⟨3386558,3682701⟩,
  ⟨3386514,3682662⟩,
  ⟨3386469,3682622⟩,
  ⟨3386425,3682582⟩,
  ⟨3386381,3682543⟩,
  ⟨3386336,3682503⟩,
  ⟨3386292,3682463⟩,
  ⟨3386247,3682424⟩,
  ⟨3386203,3682384⟩,
  ⟨3386159,3682344⟩,
  ⟨3386114,3682305⟩,
  ⟨3386070,3682265⟩,
  ⟨3386026,3682226⟩,
  ⟨3385981,3682186⟩,
  ⟨3385937,3682146⟩,
  ⟨3385893,3682107⟩,
  ⟨3385848,3682067⟩,
  ⟨3385804,3682027⟩,
  ⟨3385760,3681988⟩
]

theorem screenA247400Block12832_12864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12832 screenA247400Boundary12864 screenA247400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12832 screenA247400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12864_12896 : List CellEndpoint := [
  ⟨3385715,3681948⟩,
  ⟨3385671,3681908⟩,
  ⟨3385627,3681869⟩,
  ⟨3385582,3681829⟩,
  ⟨3385538,3681790⟩,
  ⟨3385494,3681750⟩,
  ⟨3385449,3681710⟩,
  ⟨3385405,3681671⟩,
  ⟨3385361,3681631⟩,
  ⟨3385317,3681592⟩,
  ⟨3385272,3681552⟩,
  ⟨3385228,3681512⟩,
  ⟨3385184,3681473⟩,
  ⟨3385139,3681433⟩,
  ⟨3385095,3681394⟩,
  ⟨3385051,3681354⟩,
  ⟨3385006,3681314⟩,
  ⟨3384962,3681275⟩,
  ⟨3384918,3681235⟩,
  ⟨3384874,3681196⟩,
  ⟨3384829,3681156⟩,
  ⟨3384785,3681117⟩,
  ⟨3384741,3681077⟩,
  ⟨3384696,3681037⟩,
  ⟨3384652,3680998⟩,
  ⟨3384608,3680958⟩,
  ⟨3384564,3680919⟩,
  ⟨3384519,3680879⟩,
  ⟨3384475,3680840⟩,
  ⟨3384431,3680800⟩,
  ⟨3384387,3680760⟩,
  ⟨3384342,3680721⟩
]

theorem screenA247400Block12864_12896 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12864 screenA247400Boundary12896 screenA247400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12864 screenA247400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12896_12928 : List CellEndpoint := [
  ⟨3384298,3680681⟩,
  ⟨3384254,3680642⟩,
  ⟨3384210,3680602⟩,
  ⟨3384165,3680563⟩,
  ⟨3384121,3680523⟩,
  ⟨3384077,3680484⟩,
  ⟨3384033,3680444⟩,
  ⟨3383988,3680405⟩,
  ⟨3383944,3680365⟩,
  ⟨3383900,3680326⟩,
  ⟨3383856,3680286⟩,
  ⟨3383812,3680247⟩,
  ⟨3383767,3680207⟩,
  ⟨3383723,3680168⟩,
  ⟨3383679,3680128⟩,
  ⟨3383635,3680089⟩,
  ⟨3383590,3680049⟩,
  ⟨3383546,3680010⟩,
  ⟨3383502,3679970⟩,
  ⟨3383458,3679931⟩,
  ⟨3383414,3679891⟩,
  ⟨3383369,3679852⟩,
  ⟨3383325,3679812⟩,
  ⟨3383281,3679773⟩,
  ⟨3383237,3679733⟩,
  ⟨3383193,3679694⟩,
  ⟨3383148,3679654⟩,
  ⟨3383104,3679615⟩,
  ⟨3383060,3679575⟩,
  ⟨3383016,3679536⟩,
  ⟨3382972,3679496⟩,
  ⟨3382928,3679457⟩
]

theorem screenA247400Block12896_12928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12896 screenA247400Boundary12928 screenA247400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12896 screenA247400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12928_12960 : List CellEndpoint := [
  ⟨3382883,3679417⟩,
  ⟨3382839,3679378⟩,
  ⟨3382795,3679339⟩,
  ⟨3382751,3679299⟩,
  ⟨3382707,3679260⟩,
  ⟨3382663,3679220⟩,
  ⟨3382618,3679181⟩,
  ⟨3382574,3679141⟩,
  ⟨3382530,3679102⟩,
  ⟨3382486,3679062⟩,
  ⟨3382442,3679023⟩,
  ⟨3382398,3678984⟩,
  ⟨3382354,3678944⟩,
  ⟨3382309,3678905⟩,
  ⟨3382265,3678865⟩,
  ⟨3382221,3678826⟩,
  ⟨3382177,3678786⟩,
  ⟨3382133,3678747⟩,
  ⟨3382089,3678708⟩,
  ⟨3382045,3678668⟩,
  ⟨3382001,3678629⟩,
  ⟨3381956,3678589⟩,
  ⟨3381912,3678550⟩,
  ⟨3381868,3678511⟩,
  ⟨3381824,3678471⟩,
  ⟨3381780,3678432⟩,
  ⟨3381736,3678393⟩,
  ⟨3381692,3678353⟩,
  ⟨3381648,3678314⟩,
  ⟨3381604,3678274⟩,
  ⟨3381560,3678235⟩,
  ⟨3381515,3678196⟩
]

theorem screenA247400Block12928_12960 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12928 screenA247400Boundary12960 screenA247400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12928 screenA247400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12960_12992 : List CellEndpoint := [
  ⟨3381471,3678156⟩,
  ⟨3381427,3678117⟩,
  ⟨3381383,3678077⟩,
  ⟨3381339,3678038⟩,
  ⟨3381295,3677999⟩,
  ⟨3381251,3677959⟩,
  ⟨3381207,3677920⟩,
  ⟨3381163,3677881⟩,
  ⟨3381119,3677841⟩,
  ⟨3381075,3677802⟩,
  ⟨3381031,3677763⟩,
  ⟨3380987,3677723⟩,
  ⟨3380943,3677684⟩,
  ⟨3380899,3677645⟩,
  ⟨3380855,3677605⟩,
  ⟨3380810,3677566⟩,
  ⟨3380766,3677527⟩,
  ⟨3380722,3677487⟩,
  ⟨3380678,3677448⟩,
  ⟨3380634,3677409⟩,
  ⟨3380590,3677369⟩,
  ⟨3380546,3677330⟩,
  ⟨3380502,3677291⟩,
  ⟨3380458,3677251⟩,
  ⟨3380414,3677212⟩,
  ⟨3380370,3677173⟩,
  ⟨3380326,3677134⟩,
  ⟨3380282,3677094⟩,
  ⟨3380238,3677055⟩,
  ⟨3380194,3677016⟩,
  ⟨3380150,3676976⟩,
  ⟨3380106,3676937⟩
]

theorem screenA247400Block12960_12992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12960 screenA247400Boundary12992 screenA247400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12960 screenA247400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12992_13024 : List CellEndpoint := [
  ⟨3380062,3676898⟩,
  ⟨3380018,3676858⟩,
  ⟨3379974,3676819⟩,
  ⟨3379930,3676780⟩,
  ⟨3379886,3676741⟩,
  ⟨3379842,3676701⟩,
  ⟨3379798,3676662⟩,
  ⟨3379754,3676623⟩,
  ⟨3379710,3676584⟩,
  ⟨3379666,3676544⟩,
  ⟨3379622,3676505⟩,
  ⟨3379578,3676466⟩,
  ⟨3379534,3676427⟩,
  ⟨3379490,3676387⟩,
  ⟨3379446,3676348⟩,
  ⟨3379402,3676309⟩,
  ⟨3379359,3676270⟩,
  ⟨3379315,3676230⟩,
  ⟨3379271,3676191⟩,
  ⟨3379227,3676152⟩,
  ⟨3379183,3676113⟩,
  ⟨3379139,3676073⟩,
  ⟨3379095,3676034⟩,
  ⟨3379051,3675995⟩,
  ⟨3379007,3675956⟩,
  ⟨3378963,3675916⟩,
  ⟨3378919,3675877⟩,
  ⟨3378875,3675838⟩,
  ⟨3378831,3675799⟩,
  ⟨3378787,3675760⟩,
  ⟨3378743,3675720⟩,
  ⟨3378700,3675681⟩
]

theorem screenA247400Block12992_13024 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12992 screenA247400Boundary13024 screenA247400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 12992 screenA247400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13024_13056 : List CellEndpoint := [
  ⟨3378656,3675642⟩,
  ⟨3378612,3675603⟩,
  ⟨3378568,3675564⟩,
  ⟨3378524,3675524⟩,
  ⟨3378480,3675485⟩,
  ⟨3378436,3675446⟩,
  ⟨3378392,3675407⟩,
  ⟨3378348,3675368⟩,
  ⟨3378304,3675328⟩,
  ⟨3378261,3675289⟩,
  ⟨3378217,3675250⟩,
  ⟨3378173,3675211⟩,
  ⟨3378129,3675172⟩,
  ⟨3378085,3675133⟩,
  ⟨3378041,3675093⟩,
  ⟨3377997,3675054⟩,
  ⟨3377953,3675015⟩,
  ⟨3377909,3674976⟩,
  ⟨3377866,3674937⟩,
  ⟨3377822,3674898⟩,
  ⟨3377778,3674859⟩,
  ⟨3377734,3674819⟩,
  ⟨3377690,3674780⟩,
  ⟨3377646,3674741⟩,
  ⟨3377602,3674702⟩,
  ⟨3377558,3674663⟩,
  ⟨3377515,3674624⟩,
  ⟨3377471,3674585⟩,
  ⟨3377427,3674545⟩,
  ⟨3377383,3674506⟩,
  ⟨3377339,3674467⟩,
  ⟨3377295,3674428⟩
]

theorem screenA247400Block13024_13056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13024 screenA247400Boundary13056 screenA247400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13024 screenA247400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13056_13088 : List CellEndpoint := [
  ⟨3377252,3674389⟩,
  ⟨3377208,3674350⟩,
  ⟨3377164,3674311⟩,
  ⟨3377120,3674272⟩,
  ⟨3377076,3674232⟩,
  ⟨3377032,3674193⟩,
  ⟨3376989,3674154⟩,
  ⟨3376945,3674115⟩,
  ⟨3376901,3674076⟩,
  ⟨3376857,3674037⟩,
  ⟨3376813,3673998⟩,
  ⟨3376769,3673959⟩,
  ⟨3376726,3673920⟩,
  ⟨3376682,3673881⟩,
  ⟨3376638,3673842⟩,
  ⟨3376594,3673802⟩,
  ⟨3376550,3673763⟩,
  ⟨3376507,3673724⟩,
  ⟨3376463,3673685⟩,
  ⟨3376419,3673646⟩,
  ⟨3376375,3673607⟩,
  ⟨3376332,3673568⟩,
  ⟨3376288,3673529⟩,
  ⟨3376244,3673490⟩,
  ⟨3376200,3673451⟩,
  ⟨3376156,3673412⟩,
  ⟨3376113,3673373⟩,
  ⟨3376069,3673334⟩,
  ⟨3376025,3673295⟩,
  ⟨3375981,3673256⟩,
  ⟨3375938,3673217⟩,
  ⟨3375894,3673178⟩
]

theorem screenA247400Block13056_13088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13056 screenA247400Boundary13088 screenA247400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13056 screenA247400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13088_13120 : List CellEndpoint := [
  ⟨3375850,3673139⟩,
  ⟨3375806,3673100⟩,
  ⟨3375763,3673061⟩,
  ⟨3375719,3673021⟩,
  ⟨3375675,3672982⟩,
  ⟨3375631,3672943⟩,
  ⟨3375588,3672904⟩,
  ⟨3375544,3672865⟩,
  ⟨3375500,3672826⟩,
  ⟨3375456,3672787⟩,
  ⟨3375413,3672748⟩,
  ⟨3375369,3672709⟩,
  ⟨3375325,3672670⟩,
  ⟨3375282,3672631⟩,
  ⟨3375238,3672592⟩,
  ⟨3375194,3672553⟩,
  ⟨3375150,3672514⟩,
  ⟨3375107,3672475⟩,
  ⟨3375063,3672436⟩,
  ⟨3375019,3672397⟩,
  ⟨3374976,3672358⟩,
  ⟨3374932,3672319⟩,
  ⟨3374888,3672280⟩,
  ⟨3374844,3672242⟩,
  ⟨3374801,3672203⟩,
  ⟨3374757,3672164⟩,
  ⟨3374713,3672125⟩,
  ⟨3374670,3672086⟩,
  ⟨3374626,3672047⟩,
  ⟨3374582,3672008⟩,
  ⟨3374539,3671969⟩,
  ⟨3374495,3671930⟩
]

theorem screenA247400Block13088_13120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13088 screenA247400Boundary13120 screenA247400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13088 screenA247400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13120_13152 : List CellEndpoint := [
  ⟨3374451,3671891⟩,
  ⟨3374408,3671852⟩,
  ⟨3374364,3671813⟩,
  ⟨3374320,3671774⟩,
  ⟨3374277,3671735⟩,
  ⟨3374233,3671696⟩,
  ⟨3374189,3671657⟩,
  ⟨3374146,3671618⟩,
  ⟨3374102,3671579⟩,
  ⟨3374058,3671540⟩,
  ⟨3374015,3671502⟩,
  ⟨3373971,3671463⟩,
  ⟨3373927,3671424⟩,
  ⟨3373884,3671385⟩,
  ⟨3373840,3671346⟩,
  ⟨3373797,3671307⟩,
  ⟨3373753,3671268⟩,
  ⟨3373709,3671229⟩,
  ⟨3373666,3671190⟩,
  ⟨3373622,3671151⟩,
  ⟨3373578,3671112⟩,
  ⟨3373535,3671074⟩,
  ⟨3373491,3671035⟩,
  ⟨3373448,3670996⟩,
  ⟨3373404,3670957⟩,
  ⟨3373360,3670918⟩,
  ⟨3373317,3670879⟩,
  ⟨3373273,3670840⟩,
  ⟨3373230,3670801⟩,
  ⟨3373186,3670762⟩,
  ⟨3373142,3670724⟩,
  ⟨3373099,3670685⟩
]

theorem screenA247400Block13120_13152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13120 screenA247400Boundary13152 screenA247400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13120 screenA247400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13152_13184 : List CellEndpoint := [
  ⟨3373055,3670646⟩,
  ⟨3373012,3670607⟩,
  ⟨3372968,3670568⟩,
  ⟨3372924,3670529⟩,
  ⟨3372881,3670490⟩,
  ⟨3372837,3670452⟩,
  ⟨3372794,3670413⟩,
  ⟨3372750,3670374⟩,
  ⟨3372707,3670335⟩,
  ⟨3372663,3670296⟩,
  ⟨3372619,3670257⟩,
  ⟨3372576,3670218⟩,
  ⟨3372532,3670180⟩,
  ⟨3372489,3670141⟩,
  ⟨3372445,3670102⟩,
  ⟨3372402,3670063⟩,
  ⟨3372358,3670024⟩,
  ⟨3372315,3669985⟩,
  ⟨3372271,3669947⟩,
  ⟨3372227,3669908⟩,
  ⟨3372184,3669869⟩,
  ⟨3372140,3669830⟩,
  ⟨3372097,3669791⟩,
  ⟨3372053,3669753⟩,
  ⟨3372010,3669714⟩,
  ⟨3371966,3669675⟩,
  ⟨3371923,3669636⟩,
  ⟨3371879,3669597⟩,
  ⟨3371836,3669559⟩,
  ⟨3371792,3669520⟩,
  ⟨3371749,3669481⟩,
  ⟨3371705,3669442⟩
]

theorem screenA247400Block13152_13184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13152 screenA247400Boundary13184 screenA247400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13152 screenA247400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13184_13216 : List CellEndpoint := [
  ⟨3371662,3669403⟩,
  ⟨3371618,3669365⟩,
  ⟨3371575,3669326⟩,
  ⟨3371531,3669287⟩,
  ⟨3371488,3669248⟩,
  ⟨3371444,3669210⟩,
  ⟨3371401,3669171⟩,
  ⟨3371357,3669132⟩,
  ⟨3371314,3669093⟩,
  ⟨3371270,3669055⟩,
  ⟨3371227,3669016⟩,
  ⟨3371183,3668977⟩,
  ⟨3371140,3668938⟩,
  ⟨3371096,3668899⟩,
  ⟨3371053,3668861⟩,
  ⟨3371009,3668822⟩,
  ⟨3370966,3668783⟩,
  ⟨3370922,3668745⟩,
  ⟨3370879,3668706⟩,
  ⟨3370835,3668667⟩,
  ⟨3370792,3668628⟩,
  ⟨3370748,3668590⟩,
  ⟨3370705,3668551⟩,
  ⟨3370661,3668512⟩,
  ⟨3370618,3668473⟩,
  ⟨3370575,3668435⟩,
  ⟨3370531,3668396⟩,
  ⟨3370488,3668357⟩,
  ⟨3370444,3668319⟩,
  ⟨3370401,3668280⟩,
  ⟨3370357,3668241⟩,
  ⟨3370314,3668202⟩
]

theorem screenA247400Block13184_13216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13184 screenA247400Boundary13216 screenA247400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13184 screenA247400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13216_13248 : List CellEndpoint := [
  ⟨3370270,3668164⟩,
  ⟨3370227,3668125⟩,
  ⟨3370184,3668086⟩,
  ⟨3370140,3668048⟩,
  ⟨3370097,3668009⟩,
  ⟨3370053,3667970⟩,
  ⟨3370010,3667932⟩,
  ⟨3369966,3667893⟩,
  ⟨3369923,3667854⟩,
  ⟨3369880,3667816⟩,
  ⟨3369836,3667777⟩,
  ⟨3369793,3667738⟩,
  ⟨3369749,3667699⟩,
  ⟨3369706,3667661⟩,
  ⟨3369663,3667622⟩,
  ⟨3369619,3667583⟩,
  ⟨3369576,3667545⟩,
  ⟨3369532,3667506⟩,
  ⟨3369489,3667468⟩,
  ⟨3369446,3667429⟩,
  ⟨3369402,3667390⟩,
  ⟨3369359,3667352⟩,
  ⟨3369316,3667313⟩,
  ⟨3369272,3667274⟩,
  ⟨3369229,3667236⟩,
  ⟨3369185,3667197⟩,
  ⟨3369142,3667158⟩,
  ⟨3369099,3667120⟩,
  ⟨3369055,3667081⟩,
  ⟨3369012,3667042⟩,
  ⟨3368969,3667004⟩,
  ⟨3368925,3666965⟩
]

theorem screenA247400Block13216_13248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13216 screenA247400Boundary13248 screenA247400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13216 screenA247400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13248_13280 : List CellEndpoint := [
  ⟨3368882,3666927⟩,
  ⟨3368839,3666888⟩,
  ⟨3368795,3666849⟩,
  ⟨3368752,3666811⟩,
  ⟨3368709,3666772⟩,
  ⟨3368665,3666734⟩,
  ⟨3368622,3666695⟩,
  ⟨3368579,3666656⟩,
  ⟨3368535,3666618⟩,
  ⟨3368492,3666579⟩,
  ⟨3368449,3666541⟩,
  ⟨3368405,3666502⟩,
  ⟨3368362,3666463⟩,
  ⟨3368319,3666425⟩,
  ⟨3368275,3666386⟩,
  ⟨3368232,3666348⟩,
  ⟨3368189,3666309⟩,
  ⟨3368145,3666270⟩,
  ⟨3368102,3666232⟩,
  ⟨3368059,3666193⟩,
  ⟨3368016,3666155⟩,
  ⟨3367972,3666116⟩,
  ⟨3367929,3666078⟩,
  ⟨3367886,3666039⟩,
  ⟨3367842,3666000⟩,
  ⟨3367799,3665962⟩,
  ⟨3367756,3665923⟩,
  ⟨3367713,3665885⟩,
  ⟨3367669,3665846⟩,
  ⟨3367626,3665808⟩,
  ⟨3367583,3665769⟩,
  ⟨3367539,3665731⟩
]

theorem screenA247400Block13248_13280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13248 screenA247400Boundary13280 screenA247400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13248 screenA247400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13280_13312 : List CellEndpoint := [
  ⟨3367496,3665692⟩,
  ⟨3367453,3665654⟩,
  ⟨3367410,3665615⟩,
  ⟨3367366,3665576⟩,
  ⟨3367323,3665538⟩,
  ⟨3367280,3665499⟩,
  ⟨3367237,3665461⟩,
  ⟨3367193,3665422⟩,
  ⟨3367150,3665384⟩,
  ⟨3367107,3665345⟩,
  ⟨3367064,3665307⟩,
  ⟨3367020,3665268⟩,
  ⟨3366977,3665230⟩,
  ⟨3366934,3665191⟩,
  ⟨3366891,3665153⟩,
  ⟨3366847,3665114⟩,
  ⟨3366804,3665076⟩,
  ⟨3366761,3665037⟩,
  ⟨3366718,3664999⟩,
  ⟨3366674,3664960⟩,
  ⟨3366631,3664922⟩,
  ⟨3366588,3664883⟩,
  ⟨3366545,3664845⟩,
  ⟨3366502,3664806⟩,
  ⟨3366458,3664768⟩,
  ⟨3366415,3664729⟩,
  ⟨3366372,3664691⟩,
  ⟨3366329,3664653⟩,
  ⟨3366286,3664614⟩,
  ⟨3366242,3664576⟩,
  ⟨3366199,3664537⟩,
  ⟨3366156,3664499⟩
]

theorem screenA247400Block13280_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13280 screenA247400Boundary13312 screenA247400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13280 screenA247400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows12800_12864 : List CellEndpoint := screenA247400Rows12800_12832++screenA247400Rows12832_12864
theorem screenA247400Block12800_12864 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12800 screenA247400Boundary12864 screenA247400Rows12800_12864 :=
  screenA247400Block12800_12832.append screenA247400Block12832_12864

def screenA247400Rows12864_12928 : List CellEndpoint := screenA247400Rows12864_12896++screenA247400Rows12896_12928
theorem screenA247400Block12864_12928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12864 screenA247400Boundary12928 screenA247400Rows12864_12928 :=
  screenA247400Block12864_12896.append screenA247400Block12896_12928

def screenA247400Rows12800_12928 : List CellEndpoint := screenA247400Rows12800_12864++screenA247400Rows12864_12928
theorem screenA247400Block12800_12928 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12800 screenA247400Boundary12928 screenA247400Rows12800_12928 :=
  screenA247400Block12800_12864.append screenA247400Block12864_12928

def screenA247400Rows12928_12992 : List CellEndpoint := screenA247400Rows12928_12960++screenA247400Rows12960_12992
theorem screenA247400Block12928_12992 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12928 screenA247400Boundary12992 screenA247400Rows12928_12992 :=
  screenA247400Block12928_12960.append screenA247400Block12960_12992

def screenA247400Rows12992_13056 : List CellEndpoint := screenA247400Rows12992_13024++screenA247400Rows13024_13056
theorem screenA247400Block12992_13056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12992 screenA247400Boundary13056 screenA247400Rows12992_13056 :=
  screenA247400Block12992_13024.append screenA247400Block13024_13056

def screenA247400Rows12928_13056 : List CellEndpoint := screenA247400Rows12928_12992++screenA247400Rows12992_13056
theorem screenA247400Block12928_13056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12928 screenA247400Boundary13056 screenA247400Rows12928_13056 :=
  screenA247400Block12928_12992.append screenA247400Block12992_13056

def screenA247400Rows12800_13056 : List CellEndpoint := screenA247400Rows12800_12928++screenA247400Rows12928_13056
theorem screenA247400Block12800_13056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12800 screenA247400Boundary13056 screenA247400Rows12800_13056 :=
  screenA247400Block12800_12928.append screenA247400Block12928_13056

def screenA247400Rows13056_13120 : List CellEndpoint := screenA247400Rows13056_13088++screenA247400Rows13088_13120
theorem screenA247400Block13056_13120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13056 screenA247400Boundary13120 screenA247400Rows13056_13120 :=
  screenA247400Block13056_13088.append screenA247400Block13088_13120

def screenA247400Rows13120_13184 : List CellEndpoint := screenA247400Rows13120_13152++screenA247400Rows13152_13184
theorem screenA247400Block13120_13184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13120 screenA247400Boundary13184 screenA247400Rows13120_13184 :=
  screenA247400Block13120_13152.append screenA247400Block13152_13184

def screenA247400Rows13056_13184 : List CellEndpoint := screenA247400Rows13056_13120++screenA247400Rows13120_13184
theorem screenA247400Block13056_13184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13056 screenA247400Boundary13184 screenA247400Rows13056_13184 :=
  screenA247400Block13056_13120.append screenA247400Block13120_13184

def screenA247400Rows13184_13248 : List CellEndpoint := screenA247400Rows13184_13216++screenA247400Rows13216_13248
theorem screenA247400Block13184_13248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13184 screenA247400Boundary13248 screenA247400Rows13184_13248 :=
  screenA247400Block13184_13216.append screenA247400Block13216_13248

def screenA247400Rows13248_13312 : List CellEndpoint := screenA247400Rows13248_13280++screenA247400Rows13280_13312
theorem screenA247400Block13248_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13248 screenA247400Boundary13312 screenA247400Rows13248_13312 :=
  screenA247400Block13248_13280.append screenA247400Block13280_13312

def screenA247400Rows13184_13312 : List CellEndpoint := screenA247400Rows13184_13248++screenA247400Rows13248_13312
theorem screenA247400Block13184_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13184 screenA247400Boundary13312 screenA247400Rows13184_13312 :=
  screenA247400Block13184_13248.append screenA247400Block13248_13312

def screenA247400Rows13056_13312 : List CellEndpoint := screenA247400Rows13056_13184++screenA247400Rows13184_13312
theorem screenA247400Block13056_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13056 screenA247400Boundary13312 screenA247400Rows13056_13312 :=
  screenA247400Block13056_13184.append screenA247400Block13184_13312

def screenA247400Rows12800_13312 : List CellEndpoint := screenA247400Rows12800_13056++screenA247400Rows13056_13312
theorem screenA247400Block12800_13312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary12800 screenA247400Boundary13312 screenA247400Rows12800_13312 :=
  screenA247400Block12800_13056.append screenA247400Block13056_13312

end V8.RealModel.ScreenGrid
