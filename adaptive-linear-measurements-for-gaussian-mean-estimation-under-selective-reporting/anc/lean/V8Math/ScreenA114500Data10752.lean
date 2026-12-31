import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows10752_10784 : List CellEndpoint := [
  ⟨3259124,3562639⟩,
  ⟨3259070,3562590⟩,
  ⟨3259015,3562541⟩,
  ⟨3258961,3562493⟩,
  ⟨3258907,3562444⟩,
  ⟨3258853,3562395⟩,
  ⟨3258798,3562346⟩,
  ⟨3258744,3562297⟩,
  ⟨3258690,3562249⟩,
  ⟨3258636,3562200⟩,
  ⟨3258581,3562151⟩,
  ⟨3258527,3562102⟩,
  ⟨3258473,3562053⟩,
  ⟨3258419,3562005⟩,
  ⟨3258365,3561956⟩,
  ⟨3258310,3561907⟩,
  ⟨3258256,3561858⟩,
  ⟨3258202,3561810⟩,
  ⟨3258148,3561761⟩,
  ⟨3258094,3561712⟩,
  ⟨3258039,3561663⟩,
  ⟨3257985,3561615⟩,
  ⟨3257931,3561566⟩,
  ⟨3257877,3561517⟩,
  ⟨3257823,3561469⟩,
  ⟨3257769,3561420⟩,
  ⟨3257714,3561371⟩,
  ⟨3257660,3561322⟩,
  ⟨3257606,3561274⟩,
  ⟨3257552,3561225⟩,
  ⟨3257498,3561176⟩,
  ⟨3257444,3561128⟩
]

theorem screenA114500Block10752_10784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10752 screenA114500Boundary10784 screenA114500Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10752 screenA114500Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10784_10816 : List CellEndpoint := [
  ⟨3257390,3561079⟩,
  ⟨3257336,3561030⟩,
  ⟨3257281,3560982⟩,
  ⟨3257227,3560933⟩,
  ⟨3257173,3560884⟩,
  ⟨3257119,3560835⟩,
  ⟨3257065,3560787⟩,
  ⟨3257011,3560738⟩,
  ⟨3256957,3560690⟩,
  ⟨3256903,3560641⟩,
  ⟨3256849,3560592⟩,
  ⟨3256794,3560544⟩,
  ⟨3256740,3560495⟩,
  ⟨3256686,3560446⟩,
  ⟨3256632,3560398⟩,
  ⟨3256578,3560349⟩,
  ⟨3256524,3560300⟩,
  ⟨3256470,3560252⟩,
  ⟨3256416,3560203⟩,
  ⟨3256362,3560154⟩,
  ⟨3256308,3560106⟩,
  ⟨3256254,3560057⟩,
  ⟨3256200,3560009⟩,
  ⟨3256146,3559960⟩,
  ⟨3256092,3559911⟩,
  ⟨3256038,3559863⟩,
  ⟨3255984,3559814⟩,
  ⟨3255930,3559766⟩,
  ⟨3255876,3559717⟩,
  ⟨3255822,3559669⟩,
  ⟨3255768,3559620⟩,
  ⟨3255714,3559571⟩
]

theorem screenA114500Block10784_10816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10784 screenA114500Boundary10816 screenA114500Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10784 screenA114500Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10816_10848 : List CellEndpoint := [
  ⟨3255660,3559523⟩,
  ⟨3255606,3559474⟩,
  ⟨3255552,3559426⟩,
  ⟨3255498,3559377⟩,
  ⟨3255444,3559329⟩,
  ⟨3255390,3559280⟩,
  ⟨3255336,3559232⟩,
  ⟨3255282,3559183⟩,
  ⟨3255228,3559134⟩,
  ⟨3255174,3559086⟩,
  ⟨3255120,3559037⟩,
  ⟨3255066,3558989⟩,
  ⟨3255012,3558940⟩,
  ⟨3254958,3558892⟩,
  ⟨3254904,3558843⟩,
  ⟨3254850,3558795⟩,
  ⟨3254796,3558746⟩,
  ⟨3254742,3558698⟩,
  ⟨3254688,3558649⟩,
  ⟨3254634,3558601⟩,
  ⟨3254580,3558552⟩,
  ⟨3254526,3558504⟩,
  ⟨3254473,3558455⟩,
  ⟨3254419,3558407⟩,
  ⟨3254365,3558358⟩,
  ⟨3254311,3558310⟩,
  ⟨3254257,3558261⟩,
  ⟨3254203,3558213⟩,
  ⟨3254149,3558165⟩,
  ⟨3254095,3558116⟩,
  ⟨3254041,3558068⟩,
  ⟨3253987,3558019⟩
]

theorem screenA114500Block10816_10848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10816 screenA114500Boundary10848 screenA114500Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10816 screenA114500Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10848_10880 : List CellEndpoint := [
  ⟨3253934,3557971⟩,
  ⟨3253880,3557922⟩,
  ⟨3253826,3557874⟩,
  ⟨3253772,3557825⟩,
  ⟨3253718,3557777⟩,
  ⟨3253664,3557729⟩,
  ⟨3253610,3557680⟩,
  ⟨3253557,3557632⟩,
  ⟨3253503,3557583⟩,
  ⟨3253449,3557535⟩,
  ⟨3253395,3557487⟩,
  ⟨3253341,3557438⟩,
  ⟨3253287,3557390⟩,
  ⟨3253234,3557341⟩,
  ⟨3253180,3557293⟩,
  ⟨3253126,3557245⟩,
  ⟨3253072,3557196⟩,
  ⟨3253018,3557148⟩,
  ⟨3252964,3557099⟩,
  ⟨3252911,3557051⟩,
  ⟨3252857,3557003⟩,
  ⟨3252803,3556954⟩,
  ⟨3252749,3556906⟩,
  ⟨3252695,3556858⟩,
  ⟨3252642,3556809⟩,
  ⟨3252588,3556761⟩,
  ⟨3252534,3556713⟩,
  ⟨3252480,3556664⟩,
  ⟨3252426,3556616⟩,
  ⟨3252373,3556568⟩,
  ⟨3252319,3556519⟩,
  ⟨3252265,3556471⟩
]

theorem screenA114500Block10848_10880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10848 screenA114500Boundary10880 screenA114500Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10848 screenA114500Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10880_10912 : List CellEndpoint := [
  ⟨3252211,3556423⟩,
  ⟨3252158,3556374⟩,
  ⟨3252104,3556326⟩,
  ⟨3252050,3556278⟩,
  ⟨3251996,3556229⟩,
  ⟨3251943,3556181⟩,
  ⟨3251889,3556133⟩,
  ⟨3251835,3556085⟩,
  ⟨3251781,3556036⟩,
  ⟨3251728,3555988⟩,
  ⟨3251674,3555940⟩,
  ⟨3251620,3555891⟩,
  ⟨3251566,3555843⟩,
  ⟨3251513,3555795⟩,
  ⟨3251459,3555747⟩,
  ⟨3251405,3555698⟩,
  ⟨3251352,3555650⟩,
  ⟨3251298,3555602⟩,
  ⟨3251244,3555554⟩,
  ⟨3251190,3555505⟩,
  ⟨3251137,3555457⟩,
  ⟨3251083,3555409⟩,
  ⟨3251029,3555361⟩,
  ⟨3250976,3555312⟩,
  ⟨3250922,3555264⟩,
  ⟨3250868,3555216⟩,
  ⟨3250815,3555168⟩,
  ⟨3250761,3555120⟩,
  ⟨3250707,3555071⟩,
  ⟨3250654,3555023⟩,
  ⟨3250600,3554975⟩,
  ⟨3250546,3554927⟩
]

theorem screenA114500Block10880_10912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10880 screenA114500Boundary10912 screenA114500Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10880 screenA114500Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10912_10944 : List CellEndpoint := [
  ⟨3250493,3554879⟩,
  ⟨3250439,3554830⟩,
  ⟨3250386,3554782⟩,
  ⟨3250332,3554734⟩,
  ⟨3250278,3554686⟩,
  ⟨3250225,3554638⟩,
  ⟨3250171,3554589⟩,
  ⟨3250117,3554541⟩,
  ⟨3250064,3554493⟩,
  ⟨3250010,3554445⟩,
  ⟨3249957,3554397⟩,
  ⟨3249903,3554349⟩,
  ⟨3249849,3554301⟩,
  ⟨3249796,3554252⟩,
  ⟨3249742,3554204⟩,
  ⟨3249689,3554156⟩,
  ⟨3249635,3554108⟩,
  ⟨3249581,3554060⟩,
  ⟨3249528,3554012⟩,
  ⟨3249474,3553964⟩,
  ⟨3249421,3553915⟩,
  ⟨3249367,3553867⟩,
  ⟨3249314,3553819⟩,
  ⟨3249260,3553771⟩,
  ⟨3249206,3553723⟩,
  ⟨3249153,3553675⟩,
  ⟨3249099,3553627⟩,
  ⟨3249046,3553579⟩,
  ⟨3248992,3553531⟩,
  ⟨3248939,3553483⟩,
  ⟨3248885,3553435⟩,
  ⟨3248832,3553386⟩
]

theorem screenA114500Block10912_10944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10912 screenA114500Boundary10944 screenA114500Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10912 screenA114500Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10944_10976 : List CellEndpoint := [
  ⟨3248778,3553338⟩,
  ⟨3248725,3553290⟩,
  ⟨3248671,3553242⟩,
  ⟨3248618,3553194⟩,
  ⟨3248564,3553146⟩,
  ⟨3248511,3553098⟩,
  ⟨3248457,3553050⟩,
  ⟨3248404,3553002⟩,
  ⟨3248350,3552954⟩,
  ⟨3248297,3552906⟩,
  ⟨3248243,3552858⟩,
  ⟨3248190,3552810⟩,
  ⟨3248136,3552762⟩,
  ⟨3248083,3552714⟩,
  ⟨3248029,3552666⟩,
  ⟨3247976,3552618⟩,
  ⟨3247922,3552570⟩,
  ⟨3247869,3552522⟩,
  ⟨3247816,3552474⟩,
  ⟨3247762,3552426⟩,
  ⟨3247709,3552378⟩,
  ⟨3247655,3552330⟩,
  ⟨3247602,3552282⟩,
  ⟨3247548,3552234⟩,
  ⟨3247495,3552186⟩,
  ⟨3247441,3552138⟩,
  ⟨3247388,3552090⟩,
  ⟨3247335,3552042⟩,
  ⟨3247281,3551994⟩,
  ⟨3247228,3551946⟩,
  ⟨3247174,3551898⟩,
  ⟨3247121,3551850⟩
]

theorem screenA114500Block10944_10976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10944 screenA114500Boundary10976 screenA114500Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10944 screenA114500Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10976_11008 : List CellEndpoint := [
  ⟨3247068,3551802⟩,
  ⟨3247014,3551754⟩,
  ⟨3246961,3551706⟩,
  ⟨3246907,3551658⟩,
  ⟨3246854,3551610⟩,
  ⟨3246801,3551562⟩,
  ⟨3246747,3551514⟩,
  ⟨3246694,3551467⟩,
  ⟨3246640,3551419⟩,
  ⟨3246587,3551371⟩,
  ⟨3246534,3551323⟩,
  ⟨3246480,3551275⟩,
  ⟨3246427,3551227⟩,
  ⟨3246374,3551179⟩,
  ⟨3246320,3551131⟩,
  ⟨3246267,3551083⟩,
  ⟨3246214,3551035⟩,
  ⟨3246160,3550988⟩,
  ⟨3246107,3550940⟩,
  ⟨3246054,3550892⟩,
  ⟨3246000,3550844⟩,
  ⟨3245947,3550796⟩,
  ⟨3245894,3550748⟩,
  ⟨3245840,3550700⟩,
  ⟨3245787,3550652⟩,
  ⟨3245734,3550605⟩,
  ⟨3245680,3550557⟩,
  ⟨3245627,3550509⟩,
  ⟨3245574,3550461⟩,
  ⟨3245520,3550413⟩,
  ⟨3245467,3550365⟩,
  ⟨3245414,3550318⟩
]

theorem screenA114500Block10976_11008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10976 screenA114500Boundary11008 screenA114500Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 10976 screenA114500Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11008_11040 : List CellEndpoint := [
  ⟨3245361,3550270⟩,
  ⟨3245307,3550222⟩,
  ⟨3245254,3550174⟩,
  ⟨3245201,3550126⟩,
  ⟨3245147,3550078⟩,
  ⟨3245094,3550031⟩,
  ⟨3245041,3549983⟩,
  ⟨3244988,3549935⟩,
  ⟨3244934,3549887⟩,
  ⟨3244881,3549839⟩,
  ⟨3244828,3549792⟩,
  ⟨3244775,3549744⟩,
  ⟨3244721,3549696⟩,
  ⟨3244668,3549648⟩,
  ⟨3244615,3549600⟩,
  ⟨3244562,3549553⟩,
  ⟨3244508,3549505⟩,
  ⟨3244455,3549457⟩,
  ⟨3244402,3549409⟩,
  ⟨3244349,3549362⟩,
  ⟨3244296,3549314⟩,
  ⟨3244242,3549266⟩,
  ⟨3244189,3549218⟩,
  ⟨3244136,3549171⟩,
  ⟨3244083,3549123⟩,
  ⟨3244029,3549075⟩,
  ⟨3243976,3549027⟩,
  ⟨3243923,3548980⟩,
  ⟨3243870,3548932⟩,
  ⟨3243817,3548884⟩,
  ⟨3243764,3548837⟩,
  ⟨3243710,3548789⟩
]

theorem screenA114500Block11008_11040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11008 screenA114500Boundary11040 screenA114500Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11008 screenA114500Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11040_11072 : List CellEndpoint := [
  ⟨3243657,3548741⟩,
  ⟨3243604,3548693⟩,
  ⟨3243551,3548646⟩,
  ⟨3243498,3548598⟩,
  ⟨3243445,3548550⟩,
  ⟨3243391,3548503⟩,
  ⟨3243338,3548455⟩,
  ⟨3243285,3548407⟩,
  ⟨3243232,3548360⟩,
  ⟨3243179,3548312⟩,
  ⟨3243126,3548264⟩,
  ⟨3243073,3548217⟩,
  ⟨3243020,3548169⟩,
  ⟨3242966,3548121⟩,
  ⟨3242913,3548074⟩,
  ⟨3242860,3548026⟩,
  ⟨3242807,3547978⟩,
  ⟨3242754,3547931⟩,
  ⟨3242701,3547883⟩,
  ⟨3242648,3547835⟩,
  ⟨3242595,3547788⟩,
  ⟨3242542,3547740⟩,
  ⟨3242489,3547693⟩,
  ⟨3242435,3547645⟩,
  ⟨3242382,3547597⟩,
  ⟨3242329,3547550⟩,
  ⟨3242276,3547502⟩,
  ⟨3242223,3547454⟩,
  ⟨3242170,3547407⟩,
  ⟨3242117,3547359⟩,
  ⟨3242064,3547312⟩,
  ⟨3242011,3547264⟩
]

theorem screenA114500Block11040_11072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11040 screenA114500Boundary11072 screenA114500Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11040 screenA114500Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11072_11104 : List CellEndpoint := [
  ⟨3241958,3547216⟩,
  ⟨3241905,3547169⟩,
  ⟨3241852,3547121⟩,
  ⟨3241799,3547074⟩,
  ⟨3241746,3547026⟩,
  ⟨3241693,3546979⟩,
  ⟨3241640,3546931⟩,
  ⟨3241587,3546883⟩,
  ⟨3241534,3546836⟩,
  ⟨3241481,3546788⟩,
  ⟨3241428,3546741⟩,
  ⟨3241375,3546693⟩,
  ⟨3241322,3546646⟩,
  ⟨3241269,3546598⟩,
  ⟨3241216,3546551⟩,
  ⟨3241163,3546503⟩,
  ⟨3241110,3546456⟩,
  ⟨3241057,3546408⟩,
  ⟨3241004,3546361⟩,
  ⟨3240951,3546313⟩,
  ⟨3240898,3546265⟩,
  ⟨3240845,3546218⟩,
  ⟨3240792,3546170⟩,
  ⟨3240739,3546123⟩,
  ⟨3240686,3546075⟩,
  ⟨3240633,3546028⟩,
  ⟨3240580,3545980⟩,
  ⟨3240527,3545933⟩,
  ⟨3240474,3545886⟩,
  ⟨3240421,3545838⟩,
  ⟨3240368,3545791⟩,
  ⟨3240315,3545743⟩
]

theorem screenA114500Block11072_11104 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11072 screenA114500Boundary11104 screenA114500Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11072 screenA114500Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11104_11136 : List CellEndpoint := [
  ⟨3240262,3545696⟩,
  ⟨3240209,3545648⟩,
  ⟨3240156,3545601⟩,
  ⟨3240103,3545553⟩,
  ⟨3240050,3545506⟩,
  ⟨3239998,3545458⟩,
  ⟨3239945,3545411⟩,
  ⟨3239892,3545363⟩,
  ⟨3239839,3545316⟩,
  ⟨3239786,3545269⟩,
  ⟨3239733,3545221⟩,
  ⟨3239680,3545174⟩,
  ⟨3239627,3545126⟩,
  ⟨3239574,3545079⟩,
  ⟨3239521,3545031⟩,
  ⟨3239469,3544984⟩,
  ⟨3239416,3544937⟩,
  ⟨3239363,3544889⟩,
  ⟨3239310,3544842⟩,
  ⟨3239257,3544794⟩,
  ⟨3239204,3544747⟩,
  ⟨3239151,3544700⟩,
  ⟨3239098,3544652⟩,
  ⟨3239046,3544605⟩,
  ⟨3238993,3544557⟩,
  ⟨3238940,3544510⟩,
  ⟨3238887,3544463⟩,
  ⟨3238834,3544415⟩,
  ⟨3238781,3544368⟩,
  ⟨3238729,3544321⟩,
  ⟨3238676,3544273⟩,
  ⟨3238623,3544226⟩
]

theorem screenA114500Block11104_11136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11104 screenA114500Boundary11136 screenA114500Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11104 screenA114500Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11136_11168 : List CellEndpoint := [
  ⟨3238570,3544179⟩,
  ⟨3238517,3544131⟩,
  ⟨3238464,3544084⟩,
  ⟨3238412,3544037⟩,
  ⟨3238359,3543989⟩,
  ⟨3238306,3543942⟩,
  ⟨3238253,3543895⟩,
  ⟨3238200,3543847⟩,
  ⟨3238148,3543800⟩,
  ⟨3238095,3543753⟩,
  ⟨3238042,3543705⟩,
  ⟨3237989,3543658⟩,
  ⟨3237936,3543611⟩,
  ⟨3237884,3543563⟩,
  ⟨3237831,3543516⟩,
  ⟨3237778,3543469⟩,
  ⟨3237725,3543421⟩,
  ⟨3237673,3543374⟩,
  ⟨3237620,3543327⟩,
  ⟨3237567,3543280⟩,
  ⟨3237514,3543232⟩,
  ⟨3237462,3543185⟩,
  ⟨3237409,3543138⟩,
  ⟨3237356,3543091⟩,
  ⟨3237303,3543043⟩,
  ⟨3237251,3542996⟩,
  ⟨3237198,3542949⟩,
  ⟨3237145,3542901⟩,
  ⟨3237093,3542854⟩,
  ⟨3237040,3542807⟩,
  ⟨3236987,3542760⟩,
  ⟨3236934,3542713⟩
]

theorem screenA114500Block11136_11168 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11136 screenA114500Boundary11168 screenA114500Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11136 screenA114500Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11168_11200 : List CellEndpoint := [
  ⟨3236882,3542665⟩,
  ⟨3236829,3542618⟩,
  ⟨3236776,3542571⟩,
  ⟨3236724,3542524⟩,
  ⟨3236671,3542476⟩,
  ⟨3236618,3542429⟩,
  ⟨3236566,3542382⟩,
  ⟨3236513,3542335⟩,
  ⟨3236460,3542288⟩,
  ⟨3236407,3542240⟩,
  ⟨3236355,3542193⟩,
  ⟨3236302,3542146⟩,
  ⟨3236249,3542099⟩,
  ⟨3236197,3542052⟩,
  ⟨3236144,3542004⟩,
  ⟨3236092,3541957⟩,
  ⟨3236039,3541910⟩,
  ⟨3235986,3541863⟩,
  ⟨3235934,3541816⟩,
  ⟨3235881,3541769⟩,
  ⟨3235828,3541721⟩,
  ⟨3235776,3541674⟩,
  ⟨3235723,3541627⟩,
  ⟨3235670,3541580⟩,
  ⟨3235618,3541533⟩,
  ⟨3235565,3541486⟩,
  ⟨3235513,3541439⟩,
  ⟨3235460,3541391⟩,
  ⟨3235407,3541344⟩,
  ⟨3235355,3541297⟩,
  ⟨3235302,3541250⟩,
  ⟨3235250,3541203⟩
]

theorem screenA114500Block11168_11200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11168 screenA114500Boundary11200 screenA114500Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11168 screenA114500Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11200_11232 : List CellEndpoint := [
  ⟨3235197,3541156⟩,
  ⟨3235144,3541109⟩,
  ⟨3235092,3541062⟩,
  ⟨3235039,3541014⟩,
  ⟨3234987,3540967⟩,
  ⟨3234934,3540920⟩,
  ⟨3234881,3540873⟩,
  ⟨3234829,3540826⟩,
  ⟨3234776,3540779⟩,
  ⟨3234724,3540732⟩,
  ⟨3234671,3540685⟩,
  ⟨3234619,3540638⟩,
  ⟨3234566,3540591⟩,
  ⟨3234514,3540544⟩,
  ⟨3234461,3540497⟩,
  ⟨3234409,3540449⟩,
  ⟨3234356,3540402⟩,
  ⟨3234303,3540355⟩,
  ⟨3234251,3540308⟩,
  ⟨3234198,3540261⟩,
  ⟨3234146,3540214⟩,
  ⟨3234093,3540167⟩,
  ⟨3234041,3540120⟩,
  ⟨3233988,3540073⟩,
  ⟨3233936,3540026⟩,
  ⟨3233883,3539979⟩,
  ⟨3233831,3539932⟩,
  ⟨3233778,3539885⟩,
  ⟨3233726,3539838⟩,
  ⟨3233673,3539791⟩,
  ⟨3233621,3539744⟩,
  ⟨3233568,3539697⟩
]

theorem screenA114500Block11200_11232 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11200 screenA114500Boundary11232 screenA114500Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11200 screenA114500Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11232_11264 : List CellEndpoint := [
  ⟨3233516,3539650⟩,
  ⟨3233463,3539603⟩,
  ⟨3233411,3539556⟩,
  ⟨3233359,3539509⟩,
  ⟨3233306,3539462⟩,
  ⟨3233254,3539415⟩,
  ⟨3233201,3539368⟩,
  ⟨3233149,3539321⟩,
  ⟨3233096,3539274⟩,
  ⟨3233044,3539227⟩,
  ⟨3232991,3539180⟩,
  ⟨3232939,3539133⟩,
  ⟨3232886,3539086⟩,
  ⟨3232834,3539039⟩,
  ⟨3232782,3538992⟩,
  ⟨3232729,3538945⟩,
  ⟨3232677,3538899⟩,
  ⟨3232624,3538852⟩,
  ⟨3232572,3538805⟩,
  ⟨3232520,3538758⟩,
  ⟨3232467,3538711⟩,
  ⟨3232415,3538664⟩,
  ⟨3232362,3538617⟩,
  ⟨3232310,3538570⟩,
  ⟨3232258,3538523⟩,
  ⟨3232205,3538476⟩,
  ⟨3232153,3538429⟩,
  ⟨3232100,3538382⟩,
  ⟨3232048,3538336⟩,
  ⟨3231996,3538289⟩,
  ⟨3231943,3538242⟩,
  ⟨3231891,3538195⟩
]

theorem screenA114500Block11232_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11232 screenA114500Boundary11264 screenA114500Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11232 screenA114500Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows10752_10816 : List CellEndpoint := screenA114500Rows10752_10784++screenA114500Rows10784_10816
theorem screenA114500Block10752_10816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10752 screenA114500Boundary10816 screenA114500Rows10752_10816 :=
  screenA114500Block10752_10784.append screenA114500Block10784_10816

def screenA114500Rows10816_10880 : List CellEndpoint := screenA114500Rows10816_10848++screenA114500Rows10848_10880
theorem screenA114500Block10816_10880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10816 screenA114500Boundary10880 screenA114500Rows10816_10880 :=
  screenA114500Block10816_10848.append screenA114500Block10848_10880

def screenA114500Rows10752_10880 : List CellEndpoint := screenA114500Rows10752_10816++screenA114500Rows10816_10880
theorem screenA114500Block10752_10880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10752 screenA114500Boundary10880 screenA114500Rows10752_10880 :=
  screenA114500Block10752_10816.append screenA114500Block10816_10880

def screenA114500Rows10880_10944 : List CellEndpoint := screenA114500Rows10880_10912++screenA114500Rows10912_10944
theorem screenA114500Block10880_10944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10880 screenA114500Boundary10944 screenA114500Rows10880_10944 :=
  screenA114500Block10880_10912.append screenA114500Block10912_10944

def screenA114500Rows10944_11008 : List CellEndpoint := screenA114500Rows10944_10976++screenA114500Rows10976_11008
theorem screenA114500Block10944_11008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10944 screenA114500Boundary11008 screenA114500Rows10944_11008 :=
  screenA114500Block10944_10976.append screenA114500Block10976_11008

def screenA114500Rows10880_11008 : List CellEndpoint := screenA114500Rows10880_10944++screenA114500Rows10944_11008
theorem screenA114500Block10880_11008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10880 screenA114500Boundary11008 screenA114500Rows10880_11008 :=
  screenA114500Block10880_10944.append screenA114500Block10944_11008

def screenA114500Rows10752_11008 : List CellEndpoint := screenA114500Rows10752_10880++screenA114500Rows10880_11008
theorem screenA114500Block10752_11008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10752 screenA114500Boundary11008 screenA114500Rows10752_11008 :=
  screenA114500Block10752_10880.append screenA114500Block10880_11008

def screenA114500Rows11008_11072 : List CellEndpoint := screenA114500Rows11008_11040++screenA114500Rows11040_11072
theorem screenA114500Block11008_11072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11008 screenA114500Boundary11072 screenA114500Rows11008_11072 :=
  screenA114500Block11008_11040.append screenA114500Block11040_11072

def screenA114500Rows11072_11136 : List CellEndpoint := screenA114500Rows11072_11104++screenA114500Rows11104_11136
theorem screenA114500Block11072_11136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11072 screenA114500Boundary11136 screenA114500Rows11072_11136 :=
  screenA114500Block11072_11104.append screenA114500Block11104_11136

def screenA114500Rows11008_11136 : List CellEndpoint := screenA114500Rows11008_11072++screenA114500Rows11072_11136
theorem screenA114500Block11008_11136 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11008 screenA114500Boundary11136 screenA114500Rows11008_11136 :=
  screenA114500Block11008_11072.append screenA114500Block11072_11136

def screenA114500Rows11136_11200 : List CellEndpoint := screenA114500Rows11136_11168++screenA114500Rows11168_11200
theorem screenA114500Block11136_11200 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11136 screenA114500Boundary11200 screenA114500Rows11136_11200 :=
  screenA114500Block11136_11168.append screenA114500Block11168_11200

def screenA114500Rows11200_11264 : List CellEndpoint := screenA114500Rows11200_11232++screenA114500Rows11232_11264
theorem screenA114500Block11200_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11200 screenA114500Boundary11264 screenA114500Rows11200_11264 :=
  screenA114500Block11200_11232.append screenA114500Block11232_11264

def screenA114500Rows11136_11264 : List CellEndpoint := screenA114500Rows11136_11200++screenA114500Rows11200_11264
theorem screenA114500Block11136_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11136 screenA114500Boundary11264 screenA114500Rows11136_11264 :=
  screenA114500Block11136_11200.append screenA114500Block11200_11264

def screenA114500Rows11008_11264 : List CellEndpoint := screenA114500Rows11008_11136++screenA114500Rows11136_11264
theorem screenA114500Block11008_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11008 screenA114500Boundary11264 screenA114500Rows11008_11264 :=
  screenA114500Block11008_11136.append screenA114500Block11136_11264

def screenA114500Rows10752_11264 : List CellEndpoint := screenA114500Rows10752_11008++screenA114500Rows11008_11264
theorem screenA114500Block10752_11264 : GridCertificateBlock screenA114500Parameters screenA114500Boundary10752 screenA114500Boundary11264 screenA114500Rows10752_11264 :=
  screenA114500Block10752_11008.append screenA114500Block11008_11264

end V8.RealModel.ScreenGrid
