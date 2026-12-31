import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows14336_14368 : List CellEndpoint := [
  ⟨3139029,3458140⟩,
  ⟨3138985,3458102⟩,
  ⟨3138942,3458065⟩,
  ⟨3138899,3458027⟩,
  ⟨3138856,3457989⟩,
  ⟨3138813,3457952⟩,
  ⟨3138770,3457914⟩,
  ⟨3138727,3457877⟩,
  ⟨3138683,3457839⟩,
  ⟨3138640,3457802⟩,
  ⟨3138597,3457764⟩,
  ⟨3138554,3457726⟩,
  ⟨3138511,3457689⟩,
  ⟨3138468,3457651⟩,
  ⟨3138425,3457614⟩,
  ⟨3138381,3457576⟩,
  ⟨3138338,3457539⟩,
  ⟨3138295,3457501⟩,
  ⟨3138252,3457464⟩,
  ⟨3138209,3457426⟩,
  ⟨3138166,3457388⟩,
  ⟨3138123,3457351⟩,
  ⟨3138080,3457313⟩,
  ⟨3138036,3457276⟩,
  ⟨3137993,3457238⟩,
  ⟨3137950,3457201⟩,
  ⟨3137907,3457163⟩,
  ⟨3137864,3457126⟩,
  ⟨3137821,3457088⟩,
  ⟨3137778,3457051⟩,
  ⟨3137735,3457013⟩,
  ⟨3137692,3456976⟩
]

theorem screenA135500Block14336_14368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary14368 screenA135500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14336 screenA135500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14368_14400 : List CellEndpoint := [
  ⟨3137649,3456938⟩,
  ⟨3137605,3456901⟩,
  ⟨3137562,3456863⟩,
  ⟨3137519,3456826⟩,
  ⟨3137476,3456788⟩,
  ⟨3137433,3456751⟩,
  ⟨3137390,3456713⟩,
  ⟨3137347,3456676⟩,
  ⟨3137304,3456638⟩,
  ⟨3137261,3456601⟩,
  ⟨3137218,3456563⟩,
  ⟨3137175,3456526⟩,
  ⟨3137132,3456488⟩,
  ⟨3137088,3456451⟩,
  ⟨3137045,3456413⟩,
  ⟨3137002,3456376⟩,
  ⟨3136959,3456338⟩,
  ⟨3136916,3456301⟩,
  ⟨3136873,3456263⟩,
  ⟨3136830,3456226⟩,
  ⟨3136787,3456188⟩,
  ⟨3136744,3456151⟩,
  ⟨3136701,3456113⟩,
  ⟨3136658,3456076⟩,
  ⟨3136615,3456039⟩,
  ⟨3136572,3456001⟩,
  ⟨3136529,3455964⟩,
  ⟨3136486,3455926⟩,
  ⟨3136443,3455889⟩,
  ⟨3136400,3455851⟩,
  ⟨3136357,3455814⟩,
  ⟨3136314,3455776⟩
]

theorem screenA135500Block14368_14400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14368 screenA135500Boundary14400 screenA135500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14368 screenA135500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14400_14432 : List CellEndpoint := [
  ⟨3136271,3455739⟩,
  ⟨3136228,3455702⟩,
  ⟨3136185,3455664⟩,
  ⟨3136142,3455627⟩,
  ⟨3136099,3455589⟩,
  ⟨3136056,3455552⟩,
  ⟨3136013,3455514⟩,
  ⟨3135970,3455477⟩,
  ⟨3135927,3455440⟩,
  ⟨3135884,3455402⟩,
  ⟨3135841,3455365⟩,
  ⟨3135798,3455327⟩,
  ⟨3135755,3455290⟩,
  ⟨3135712,3455252⟩,
  ⟨3135669,3455215⟩,
  ⟨3135626,3455178⟩,
  ⟨3135583,3455140⟩,
  ⟨3135540,3455103⟩,
  ⟨3135497,3455065⟩,
  ⟨3135454,3455028⟩,
  ⟨3135411,3454991⟩,
  ⟨3135368,3454953⟩,
  ⟨3135325,3454916⟩,
  ⟨3135282,3454878⟩,
  ⟨3135239,3454841⟩,
  ⟨3135196,3454804⟩,
  ⟨3135153,3454766⟩,
  ⟨3135110,3454729⟩,
  ⟨3135067,3454692⟩,
  ⟨3135024,3454654⟩,
  ⟨3134981,3454617⟩,
  ⟨3134938,3454579⟩
]

theorem screenA135500Block14400_14432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14400 screenA135500Boundary14432 screenA135500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14400 screenA135500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14432_14464 : List CellEndpoint := [
  ⟨3134895,3454542⟩,
  ⟨3134852,3454505⟩,
  ⟨3134809,3454467⟩,
  ⟨3134766,3454430⟩,
  ⟨3134723,3454393⟩,
  ⟨3134680,3454355⟩,
  ⟨3134637,3454318⟩,
  ⟨3134594,3454281⟩,
  ⟨3134552,3454243⟩,
  ⟨3134509,3454206⟩,
  ⟨3134466,3454168⟩,
  ⟨3134423,3454131⟩,
  ⟨3134380,3454094⟩,
  ⟨3134337,3454056⟩,
  ⟨3134294,3454019⟩,
  ⟨3134251,3453982⟩,
  ⟨3134208,3453944⟩,
  ⟨3134165,3453907⟩,
  ⟨3134122,3453870⟩,
  ⟨3134079,3453832⟩,
  ⟨3134036,3453795⟩,
  ⟨3133994,3453758⟩,
  ⟨3133951,3453720⟩,
  ⟨3133908,3453683⟩,
  ⟨3133865,3453646⟩,
  ⟨3133822,3453609⟩,
  ⟨3133779,3453571⟩,
  ⟨3133736,3453534⟩,
  ⟨3133693,3453497⟩,
  ⟨3133650,3453459⟩,
  ⟨3133607,3453422⟩,
  ⟨3133565,3453385⟩
]

theorem screenA135500Block14432_14464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14432 screenA135500Boundary14464 screenA135500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14432 screenA135500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14464_14496 : List CellEndpoint := [
  ⟨3133522,3453347⟩,
  ⟨3133479,3453310⟩,
  ⟨3133436,3453273⟩,
  ⟨3133393,3453236⟩,
  ⟨3133350,3453198⟩,
  ⟨3133307,3453161⟩,
  ⟨3133264,3453124⟩,
  ⟨3133222,3453086⟩,
  ⟨3133179,3453049⟩,
  ⟨3133136,3453012⟩,
  ⟨3133093,3452975⟩,
  ⟨3133050,3452937⟩,
  ⟨3133007,3452900⟩,
  ⟨3132964,3452863⟩,
  ⟨3132922,3452825⟩,
  ⟨3132879,3452788⟩,
  ⟨3132836,3452751⟩,
  ⟨3132793,3452714⟩,
  ⟨3132750,3452676⟩,
  ⟨3132707,3452639⟩,
  ⟨3132664,3452602⟩,
  ⟨3132622,3452565⟩,
  ⟨3132579,3452527⟩,
  ⟨3132536,3452490⟩,
  ⟨3132493,3452453⟩,
  ⟨3132450,3452416⟩,
  ⟨3132407,3452378⟩,
  ⟨3132365,3452341⟩,
  ⟨3132322,3452304⟩,
  ⟨3132279,3452267⟩,
  ⟨3132236,3452230⟩,
  ⟨3132193,3452192⟩
]

theorem screenA135500Block14464_14496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14464 screenA135500Boundary14496 screenA135500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14464 screenA135500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14496_14528 : List CellEndpoint := [
  ⟨3132151,3452155⟩,
  ⟨3132108,3452118⟩,
  ⟨3132065,3452081⟩,
  ⟨3132022,3452043⟩,
  ⟨3131979,3452006⟩,
  ⟨3131936,3451969⟩,
  ⟨3131894,3451932⟩,
  ⟨3131851,3451895⟩,
  ⟨3131808,3451857⟩,
  ⟨3131765,3451820⟩,
  ⟨3131722,3451783⟩,
  ⟨3131680,3451746⟩,
  ⟨3131637,3451708⟩,
  ⟨3131594,3451671⟩,
  ⟨3131551,3451634⟩,
  ⟨3131509,3451597⟩,
  ⟨3131466,3451560⟩,
  ⟨3131423,3451523⟩,
  ⟨3131380,3451485⟩,
  ⟨3131337,3451448⟩,
  ⟨3131295,3451411⟩,
  ⟨3131252,3451374⟩,
  ⟨3131209,3451337⟩,
  ⟨3131166,3451299⟩,
  ⟨3131124,3451262⟩,
  ⟨3131081,3451225⟩,
  ⟨3131038,3451188⟩,
  ⟨3130995,3451151⟩,
  ⟨3130953,3451114⟩,
  ⟨3130910,3451076⟩,
  ⟨3130867,3451039⟩,
  ⟨3130824,3451002⟩
]

theorem screenA135500Block14496_14528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14496 screenA135500Boundary14528 screenA135500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14496 screenA135500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14528_14560 : List CellEndpoint := [
  ⟨3130782,3450965⟩,
  ⟨3130739,3450928⟩,
  ⟨3130696,3450891⟩,
  ⟨3130653,3450854⟩,
  ⟨3130611,3450816⟩,
  ⟨3130568,3450779⟩,
  ⟨3130525,3450742⟩,
  ⟨3130482,3450705⟩,
  ⟨3130440,3450668⟩,
  ⟨3130397,3450631⟩,
  ⟨3130354,3450594⟩,
  ⟨3130311,3450556⟩,
  ⟨3130269,3450519⟩,
  ⟨3130226,3450482⟩,
  ⟨3130183,3450445⟩,
  ⟨3130141,3450408⟩,
  ⟨3130098,3450371⟩,
  ⟨3130055,3450334⟩,
  ⟨3130012,3450297⟩,
  ⟨3129970,3450259⟩,
  ⟨3129927,3450222⟩,
  ⟨3129884,3450185⟩,
  ⟨3129842,3450148⟩,
  ⟨3129799,3450111⟩,
  ⟨3129756,3450074⟩,
  ⟨3129713,3450037⟩,
  ⟨3129671,3450000⟩,
  ⟨3129628,3449963⟩,
  ⟨3129585,3449925⟩,
  ⟨3129543,3449888⟩,
  ⟨3129500,3449851⟩,
  ⟨3129457,3449814⟩
]

theorem screenA135500Block14528_14560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14528 screenA135500Boundary14560 screenA135500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14528 screenA135500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14560_14592 : List CellEndpoint := [
  ⟨3129415,3449777⟩,
  ⟨3129372,3449740⟩,
  ⟨3129329,3449703⟩,
  ⟨3129287,3449666⟩,
  ⟨3129244,3449629⟩,
  ⟨3129201,3449592⟩,
  ⟨3129159,3449555⟩,
  ⟨3129116,3449518⟩,
  ⟨3129073,3449481⟩,
  ⟨3129031,3449443⟩,
  ⟨3128988,3449406⟩,
  ⟨3128945,3449369⟩,
  ⟨3128903,3449332⟩,
  ⟨3128860,3449295⟩,
  ⟨3128817,3449258⟩,
  ⟨3128775,3449221⟩,
  ⟨3128732,3449184⟩,
  ⟨3128689,3449147⟩,
  ⟨3128647,3449110⟩,
  ⟨3128604,3449073⟩,
  ⟨3128561,3449036⟩,
  ⟨3128519,3448999⟩,
  ⟨3128476,3448962⟩,
  ⟨3128434,3448925⟩,
  ⟨3128391,3448888⟩,
  ⟨3128348,3448851⟩,
  ⟨3128306,3448814⟩,
  ⟨3128263,3448777⟩,
  ⟨3128220,3448740⟩,
  ⟨3128178,3448703⟩,
  ⟨3128135,3448666⟩,
  ⟨3128093,3448629⟩
]

theorem screenA135500Block14560_14592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14560 screenA135500Boundary14592 screenA135500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14560 screenA135500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14592_14624 : List CellEndpoint := [
  ⟨3128050,3448592⟩,
  ⟨3128007,3448555⟩,
  ⟨3127965,3448518⟩,
  ⟨3127922,3448481⟩,
  ⟨3127880,3448444⟩,
  ⟨3127837,3448407⟩,
  ⟨3127794,3448370⟩,
  ⟨3127752,3448333⟩,
  ⟨3127709,3448296⟩,
  ⟨3127667,3448259⟩,
  ⟨3127624,3448222⟩,
  ⟨3127581,3448185⟩,
  ⟨3127539,3448148⟩,
  ⟨3127496,3448111⟩,
  ⟨3127454,3448074⟩,
  ⟨3127411,3448037⟩,
  ⟨3127368,3448000⟩,
  ⟨3127326,3447963⟩,
  ⟨3127283,3447926⟩,
  ⟨3127241,3447889⟩,
  ⟨3127198,3447852⟩,
  ⟨3127156,3447815⟩,
  ⟨3127113,3447778⟩,
  ⟨3127070,3447741⟩,
  ⟨3127028,3447704⟩,
  ⟨3126985,3447667⟩,
  ⟨3126943,3447630⟩,
  ⟨3126900,3447593⟩,
  ⟨3126858,3447556⟩,
  ⟨3126815,3447519⟩,
  ⟨3126772,3447482⟩,
  ⟨3126730,3447445⟩
]

theorem screenA135500Block14592_14624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14592 screenA135500Boundary14624 screenA135500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14592 screenA135500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14624_14656 : List CellEndpoint := [
  ⟨3126687,3447408⟩,
  ⟨3126645,3447371⟩,
  ⟨3126602,3447334⟩,
  ⟨3126560,3447297⟩,
  ⟨3126517,3447260⟩,
  ⟨3126475,3447224⟩,
  ⟨3126432,3447187⟩,
  ⟨3126390,3447150⟩,
  ⟨3126347,3447113⟩,
  ⟨3126305,3447076⟩,
  ⟨3126262,3447039⟩,
  ⟨3126219,3447002⟩,
  ⟨3126177,3446965⟩,
  ⟨3126134,3446928⟩,
  ⟨3126092,3446891⟩,
  ⟨3126049,3446854⟩,
  ⟨3126007,3446817⟩,
  ⟨3125964,3446780⟩,
  ⟨3125922,3446744⟩,
  ⟨3125879,3446707⟩,
  ⟨3125837,3446670⟩,
  ⟨3125794,3446633⟩,
  ⟨3125752,3446596⟩,
  ⟨3125709,3446559⟩,
  ⟨3125667,3446522⟩,
  ⟨3125624,3446485⟩,
  ⟨3125582,3446448⟩,
  ⟨3125539,3446412⟩,
  ⟨3125497,3446375⟩,
  ⟨3125454,3446338⟩,
  ⟨3125412,3446301⟩,
  ⟨3125369,3446264⟩
]

theorem screenA135500Block14624_14656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14624 screenA135500Boundary14656 screenA135500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14624 screenA135500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14656_14688 : List CellEndpoint := [
  ⟨3125327,3446227⟩,
  ⟨3125285,3446190⟩,
  ⟨3125242,3446153⟩,
  ⟨3125200,3446117⟩,
  ⟨3125157,3446080⟩,
  ⟨3125115,3446043⟩,
  ⟨3125072,3446006⟩,
  ⟨3125030,3445969⟩,
  ⟨3124987,3445932⟩,
  ⟨3124945,3445895⟩,
  ⟨3124902,3445858⟩,
  ⟨3124860,3445822⟩,
  ⟨3124817,3445785⟩,
  ⟨3124775,3445748⟩,
  ⟨3124733,3445711⟩,
  ⟨3124690,3445674⟩,
  ⟨3124648,3445637⟩,
  ⟨3124605,3445601⟩,
  ⟨3124563,3445564⟩,
  ⟨3124520,3445527⟩,
  ⟨3124478,3445490⟩,
  ⟨3124435,3445453⟩,
  ⟨3124393,3445416⟩,
  ⟨3124351,3445380⟩,
  ⟨3124308,3445343⟩,
  ⟨3124266,3445306⟩,
  ⟨3124223,3445269⟩,
  ⟨3124181,3445232⟩,
  ⟨3124138,3445195⟩,
  ⟨3124096,3445159⟩,
  ⟨3124054,3445122⟩,
  ⟨3124011,3445085⟩
]

theorem screenA135500Block14656_14688 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14656 screenA135500Boundary14688 screenA135500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14656 screenA135500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14688_14720 : List CellEndpoint := [
  ⟨3123969,3445048⟩,
  ⟨3123926,3445011⟩,
  ⟨3123884,3444975⟩,
  ⟨3123842,3444938⟩,
  ⟨3123799,3444901⟩,
  ⟨3123757,3444864⟩,
  ⟨3123714,3444827⟩,
  ⟨3123672,3444791⟩,
  ⟨3123630,3444754⟩,
  ⟨3123587,3444717⟩,
  ⟨3123545,3444680⟩,
  ⟨3123502,3444644⟩,
  ⟨3123460,3444607⟩,
  ⟨3123418,3444570⟩,
  ⟨3123375,3444533⟩,
  ⟨3123333,3444496⟩,
  ⟨3123291,3444460⟩,
  ⟨3123248,3444423⟩,
  ⟨3123206,3444386⟩,
  ⟨3123163,3444349⟩,
  ⟨3123121,3444313⟩,
  ⟨3123079,3444276⟩,
  ⟨3123036,3444239⟩,
  ⟨3122994,3444202⟩,
  ⟨3122952,3444166⟩,
  ⟨3122909,3444129⟩,
  ⟨3122867,3444092⟩,
  ⟨3122825,3444055⟩,
  ⟨3122782,3444019⟩,
  ⟨3122740,3443982⟩,
  ⟨3122697,3443945⟩,
  ⟨3122655,3443908⟩
]

theorem screenA135500Block14688_14720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14688 screenA135500Boundary14720 screenA135500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14688 screenA135500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14720_14752 : List CellEndpoint := [
  ⟨3122613,3443872⟩,
  ⟨3122570,3443835⟩,
  ⟨3122528,3443798⟩,
  ⟨3122486,3443761⟩,
  ⟨3122443,3443725⟩,
  ⟨3122401,3443688⟩,
  ⟨3122359,3443651⟩,
  ⟨3122316,3443614⟩,
  ⟨3122274,3443578⟩,
  ⟨3122232,3443541⟩,
  ⟨3122189,3443504⟩,
  ⟨3122147,3443468⟩,
  ⟨3122105,3443431⟩,
  ⟨3122062,3443394⟩,
  ⟨3122020,3443357⟩,
  ⟨3121978,3443321⟩,
  ⟨3121935,3443284⟩,
  ⟨3121893,3443247⟩,
  ⟨3121851,3443211⟩,
  ⟨3121808,3443174⟩,
  ⟨3121766,3443137⟩,
  ⟨3121724,3443101⟩,
  ⟨3121682,3443064⟩,
  ⟨3121639,3443027⟩,
  ⟨3121597,3442991⟩,
  ⟨3121555,3442954⟩,
  ⟨3121512,3442917⟩,
  ⟨3121470,3442880⟩,
  ⟨3121428,3442844⟩,
  ⟨3121385,3442807⟩,
  ⟨3121343,3442770⟩,
  ⟨3121301,3442734⟩
]

theorem screenA135500Block14720_14752 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14720 screenA135500Boundary14752 screenA135500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14720 screenA135500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14752_14784 : List CellEndpoint := [
  ⟨3121259,3442697⟩,
  ⟨3121216,3442660⟩,
  ⟨3121174,3442624⟩,
  ⟨3121132,3442587⟩,
  ⟨3121090,3442550⟩,
  ⟨3121047,3442514⟩,
  ⟨3121005,3442477⟩,
  ⟨3120963,3442440⟩,
  ⟨3120920,3442404⟩,
  ⟨3120878,3442367⟩,
  ⟨3120836,3442331⟩,
  ⟨3120794,3442294⟩,
  ⟨3120751,3442257⟩,
  ⟨3120709,3442221⟩,
  ⟨3120667,3442184⟩,
  ⟨3120625,3442147⟩,
  ⟨3120582,3442111⟩,
  ⟨3120540,3442074⟩,
  ⟨3120498,3442037⟩,
  ⟨3120456,3442001⟩,
  ⟨3120413,3441964⟩,
  ⟨3120371,3441928⟩,
  ⟨3120329,3441891⟩,
  ⟨3120287,3441854⟩,
  ⟨3120244,3441818⟩,
  ⟨3120202,3441781⟩,
  ⟨3120160,3441744⟩,
  ⟨3120118,3441708⟩,
  ⟨3120076,3441671⟩,
  ⟨3120033,3441635⟩,
  ⟨3119991,3441598⟩,
  ⟨3119949,3441561⟩
]

theorem screenA135500Block14752_14784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14752 screenA135500Boundary14784 screenA135500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14752 screenA135500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14784_14816 : List CellEndpoint := [
  ⟨3119907,3441525⟩,
  ⟨3119864,3441488⟩,
  ⟨3119822,3441452⟩,
  ⟨3119780,3441415⟩,
  ⟨3119738,3441378⟩,
  ⟨3119696,3441342⟩,
  ⟨3119653,3441305⟩,
  ⟨3119611,3441269⟩,
  ⟨3119569,3441232⟩,
  ⟨3119527,3441196⟩,
  ⟨3119485,3441159⟩,
  ⟨3119442,3441122⟩,
  ⟨3119400,3441086⟩,
  ⟨3119358,3441049⟩,
  ⟨3119316,3441013⟩,
  ⟨3119274,3440976⟩,
  ⟨3119232,3440940⟩,
  ⟨3119189,3440903⟩,
  ⟨3119147,3440866⟩,
  ⟨3119105,3440830⟩,
  ⟨3119063,3440793⟩,
  ⟨3119021,3440757⟩,
  ⟨3118978,3440720⟩,
  ⟨3118936,3440684⟩,
  ⟨3118894,3440647⟩,
  ⟨3118852,3440611⟩,
  ⟨3118810,3440574⟩,
  ⟨3118768,3440537⟩,
  ⟨3118726,3440501⟩,
  ⟨3118683,3440464⟩,
  ⟨3118641,3440428⟩,
  ⟨3118599,3440391⟩
]

theorem screenA135500Block14784_14816 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14784 screenA135500Boundary14816 screenA135500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14784 screenA135500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14816_14848 : List CellEndpoint := [
  ⟨3118557,3440355⟩,
  ⟨3118515,3440318⟩,
  ⟨3118473,3440282⟩,
  ⟨3118430,3440245⟩,
  ⟨3118388,3440209⟩,
  ⟨3118346,3440172⟩,
  ⟨3118304,3440136⟩,
  ⟨3118262,3440099⟩,
  ⟨3118220,3440063⟩,
  ⟨3118178,3440026⟩,
  ⟨3118136,3439990⟩,
  ⟨3118093,3439953⟩,
  ⟨3118051,3439917⟩,
  ⟨3118009,3439880⟩,
  ⟨3117967,3439844⟩,
  ⟨3117925,3439807⟩,
  ⟨3117883,3439771⟩,
  ⟨3117841,3439734⟩,
  ⟨3117799,3439698⟩,
  ⟨3117757,3439661⟩,
  ⟨3117714,3439625⟩,
  ⟨3117672,3439588⟩,
  ⟨3117630,3439552⟩,
  ⟨3117588,3439515⟩,
  ⟨3117546,3439479⟩,
  ⟨3117504,3439442⟩,
  ⟨3117462,3439406⟩,
  ⟨3117420,3439369⟩,
  ⟨3117378,3439333⟩,
  ⟨3117336,3439296⟩,
  ⟨3117293,3439260⟩,
  ⟨3117251,3439223⟩
]

theorem screenA135500Block14816_14848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14816 screenA135500Boundary14848 screenA135500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 14816 screenA135500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows14336_14400 : List CellEndpoint := screenA135500Rows14336_14368++screenA135500Rows14368_14400
theorem screenA135500Block14336_14400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary14400 screenA135500Rows14336_14400 :=
  screenA135500Block14336_14368.append screenA135500Block14368_14400

def screenA135500Rows14400_14464 : List CellEndpoint := screenA135500Rows14400_14432++screenA135500Rows14432_14464
theorem screenA135500Block14400_14464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14400 screenA135500Boundary14464 screenA135500Rows14400_14464 :=
  screenA135500Block14400_14432.append screenA135500Block14432_14464

def screenA135500Rows14336_14464 : List CellEndpoint := screenA135500Rows14336_14400++screenA135500Rows14400_14464
theorem screenA135500Block14336_14464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary14464 screenA135500Rows14336_14464 :=
  screenA135500Block14336_14400.append screenA135500Block14400_14464

def screenA135500Rows14464_14528 : List CellEndpoint := screenA135500Rows14464_14496++screenA135500Rows14496_14528
theorem screenA135500Block14464_14528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14464 screenA135500Boundary14528 screenA135500Rows14464_14528 :=
  screenA135500Block14464_14496.append screenA135500Block14496_14528

def screenA135500Rows14528_14592 : List CellEndpoint := screenA135500Rows14528_14560++screenA135500Rows14560_14592
theorem screenA135500Block14528_14592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14528 screenA135500Boundary14592 screenA135500Rows14528_14592 :=
  screenA135500Block14528_14560.append screenA135500Block14560_14592

def screenA135500Rows14464_14592 : List CellEndpoint := screenA135500Rows14464_14528++screenA135500Rows14528_14592
theorem screenA135500Block14464_14592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14464 screenA135500Boundary14592 screenA135500Rows14464_14592 :=
  screenA135500Block14464_14528.append screenA135500Block14528_14592

def screenA135500Rows14336_14592 : List CellEndpoint := screenA135500Rows14336_14464++screenA135500Rows14464_14592
theorem screenA135500Block14336_14592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary14592 screenA135500Rows14336_14592 :=
  screenA135500Block14336_14464.append screenA135500Block14464_14592

def screenA135500Rows14592_14656 : List CellEndpoint := screenA135500Rows14592_14624++screenA135500Rows14624_14656
theorem screenA135500Block14592_14656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14592 screenA135500Boundary14656 screenA135500Rows14592_14656 :=
  screenA135500Block14592_14624.append screenA135500Block14624_14656

def screenA135500Rows14656_14720 : List CellEndpoint := screenA135500Rows14656_14688++screenA135500Rows14688_14720
theorem screenA135500Block14656_14720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14656 screenA135500Boundary14720 screenA135500Rows14656_14720 :=
  screenA135500Block14656_14688.append screenA135500Block14688_14720

def screenA135500Rows14592_14720 : List CellEndpoint := screenA135500Rows14592_14656++screenA135500Rows14656_14720
theorem screenA135500Block14592_14720 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14592 screenA135500Boundary14720 screenA135500Rows14592_14720 :=
  screenA135500Block14592_14656.append screenA135500Block14656_14720

def screenA135500Rows14720_14784 : List CellEndpoint := screenA135500Rows14720_14752++screenA135500Rows14752_14784
theorem screenA135500Block14720_14784 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14720 screenA135500Boundary14784 screenA135500Rows14720_14784 :=
  screenA135500Block14720_14752.append screenA135500Block14752_14784

def screenA135500Rows14784_14848 : List CellEndpoint := screenA135500Rows14784_14816++screenA135500Rows14816_14848
theorem screenA135500Block14784_14848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14784 screenA135500Boundary14848 screenA135500Rows14784_14848 :=
  screenA135500Block14784_14816.append screenA135500Block14816_14848

def screenA135500Rows14720_14848 : List CellEndpoint := screenA135500Rows14720_14784++screenA135500Rows14784_14848
theorem screenA135500Block14720_14848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14720 screenA135500Boundary14848 screenA135500Rows14720_14848 :=
  screenA135500Block14720_14784.append screenA135500Block14784_14848

def screenA135500Rows14592_14848 : List CellEndpoint := screenA135500Rows14592_14720++screenA135500Rows14720_14848
theorem screenA135500Block14592_14848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14592 screenA135500Boundary14848 screenA135500Rows14592_14848 :=
  screenA135500Block14592_14720.append screenA135500Block14720_14848

def screenA135500Rows14336_14848 : List CellEndpoint := screenA135500Rows14336_14592++screenA135500Rows14592_14848
theorem screenA135500Block14336_14848 : GridCertificateBlock screenA135500Parameters screenA135500Boundary14336 screenA135500Boundary14848 screenA135500Rows14336_14848 :=
  screenA135500Block14336_14592.append screenA135500Block14592_14848

end V8.RealModel.ScreenGrid
