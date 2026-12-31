import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows11264_11296 : List CellEndpoint := [
  ⟨3250186,3556117⟩,
  ⟨3250133,3556070⟩,
  ⟨3250081,3556024⟩,
  ⟨3250029,3555977⟩,
  ⟨3249976,3555930⟩,
  ⟨3249924,3555884⟩,
  ⟨3249872,3555837⟩,
  ⟨3249819,3555790⟩,
  ⟨3249767,3555744⟩,
  ⟨3249715,3555697⟩,
  ⟨3249662,3555650⟩,
  ⟨3249610,3555604⟩,
  ⟨3249558,3555557⟩,
  ⟨3249505,3555511⟩,
  ⟨3249453,3555464⟩,
  ⟨3249401,3555417⟩,
  ⟨3249349,3555371⟩,
  ⟨3249296,3555324⟩,
  ⟨3249244,3555278⟩,
  ⟨3249192,3555231⟩,
  ⟨3249139,3555184⟩,
  ⟨3249087,3555138⟩,
  ⟨3249035,3555091⟩,
  ⟨3248983,3555045⟩,
  ⟨3248930,3554998⟩,
  ⟨3248878,3554951⟩,
  ⟨3248826,3554905⟩,
  ⟨3248774,3554858⟩,
  ⟨3248721,3554812⟩,
  ⟨3248669,3554765⟩,
  ⟨3248617,3554718⟩,
  ⟨3248565,3554672⟩
]

theorem screenA121100Block11264_11296 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary11296 screenA121100Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11264 screenA121100Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11296_11328 : List CellEndpoint := [
  ⟨3248512,3554625⟩,
  ⟨3248460,3554579⟩,
  ⟨3248408,3554532⟩,
  ⟨3248356,3554486⟩,
  ⟨3248304,3554439⟩,
  ⟨3248251,3554393⟩,
  ⟨3248199,3554346⟩,
  ⟨3248147,3554300⟩,
  ⟨3248095,3554253⟩,
  ⟨3248043,3554207⟩,
  ⟨3247990,3554160⟩,
  ⟨3247938,3554113⟩,
  ⟨3247886,3554067⟩,
  ⟨3247834,3554020⟩,
  ⟨3247782,3553974⟩,
  ⟨3247729,3553927⟩,
  ⟨3247677,3553881⟩,
  ⟨3247625,3553834⟩,
  ⟨3247573,3553788⟩,
  ⟨3247521,3553741⟩,
  ⟨3247469,3553695⟩,
  ⟨3247416,3553648⟩,
  ⟨3247364,3553602⟩,
  ⟨3247312,3553556⟩,
  ⟨3247260,3553509⟩,
  ⟨3247208,3553463⟩,
  ⟨3247156,3553416⟩,
  ⟨3247103,3553370⟩,
  ⟨3247051,3553323⟩,
  ⟨3246999,3553277⟩,
  ⟨3246947,3553230⟩,
  ⟨3246895,3553184⟩
]

theorem screenA121100Block11296_11328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11296 screenA121100Boundary11328 screenA121100Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11296 screenA121100Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11328_11360 : List CellEndpoint := [
  ⟨3246843,3553137⟩,
  ⟨3246791,3553091⟩,
  ⟨3246739,3553045⟩,
  ⟨3246686,3552998⟩,
  ⟨3246634,3552952⟩,
  ⟨3246582,3552905⟩,
  ⟨3246530,3552859⟩,
  ⟨3246478,3552812⟩,
  ⟨3246426,3552766⟩,
  ⟨3246374,3552720⟩,
  ⟨3246322,3552673⟩,
  ⟨3246270,3552627⟩,
  ⟨3246218,3552580⟩,
  ⟨3246166,3552534⟩,
  ⟨3246113,3552488⟩,
  ⟨3246061,3552441⟩,
  ⟨3246009,3552395⟩,
  ⟨3245957,3552348⟩,
  ⟨3245905,3552302⟩,
  ⟨3245853,3552256⟩,
  ⟨3245801,3552209⟩,
  ⟨3245749,3552163⟩,
  ⟨3245697,3552117⟩,
  ⟨3245645,3552070⟩,
  ⟨3245593,3552024⟩,
  ⟨3245541,3551977⟩,
  ⟨3245489,3551931⟩,
  ⟨3245437,3551885⟩,
  ⟨3245385,3551838⟩,
  ⟨3245333,3551792⟩,
  ⟨3245281,3551746⟩,
  ⟨3245229,3551699⟩
]

theorem screenA121100Block11328_11360 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11328 screenA121100Boundary11360 screenA121100Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11328 screenA121100Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11360_11392 : List CellEndpoint := [
  ⟨3245177,3551653⟩,
  ⟨3245125,3551607⟩,
  ⟨3245073,3551560⟩,
  ⟨3245021,3551514⟩,
  ⟨3244969,3551468⟩,
  ⟨3244917,3551421⟩,
  ⟨3244865,3551375⟩,
  ⟨3244813,3551329⟩,
  ⟨3244761,3551283⟩,
  ⟨3244709,3551236⟩,
  ⟨3244657,3551190⟩,
  ⟨3244605,3551144⟩,
  ⟨3244553,3551097⟩,
  ⟨3244501,3551051⟩,
  ⟨3244449,3551005⟩,
  ⟨3244397,3550958⟩,
  ⟨3244345,3550912⟩,
  ⟨3244293,3550866⟩,
  ⟨3244241,3550820⟩,
  ⟨3244189,3550773⟩,
  ⟨3244137,3550727⟩,
  ⟨3244085,3550681⟩,
  ⟨3244033,3550635⟩,
  ⟨3243981,3550588⟩,
  ⟨3243929,3550542⟩,
  ⟨3243877,3550496⟩,
  ⟨3243826,3550450⟩,
  ⟨3243774,3550403⟩,
  ⟨3243722,3550357⟩,
  ⟨3243670,3550311⟩,
  ⟨3243618,3550265⟩,
  ⟨3243566,3550219⟩
]

theorem screenA121100Block11360_11392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11360 screenA121100Boundary11392 screenA121100Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11360 screenA121100Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11392_11424 : List CellEndpoint := [
  ⟨3243514,3550172⟩,
  ⟨3243462,3550126⟩,
  ⟨3243410,3550080⟩,
  ⟨3243358,3550034⟩,
  ⟨3243306,3549987⟩,
  ⟨3243255,3549941⟩,
  ⟨3243203,3549895⟩,
  ⟨3243151,3549849⟩,
  ⟨3243099,3549803⟩,
  ⟨3243047,3549757⟩,
  ⟨3242995,3549710⟩,
  ⟨3242943,3549664⟩,
  ⟨3242891,3549618⟩,
  ⟨3242840,3549572⟩,
  ⟨3242788,3549526⟩,
  ⟨3242736,3549479⟩,
  ⟨3242684,3549433⟩,
  ⟨3242632,3549387⟩,
  ⟨3242580,3549341⟩,
  ⟨3242529,3549295⟩,
  ⟨3242477,3549249⟩,
  ⟨3242425,3549203⟩,
  ⟨3242373,3549156⟩,
  ⟨3242321,3549110⟩,
  ⟨3242269,3549064⟩,
  ⟨3242218,3549018⟩,
  ⟨3242166,3548972⟩,
  ⟨3242114,3548926⟩,
  ⟨3242062,3548880⟩,
  ⟨3242010,3548834⟩,
  ⟨3241959,3548787⟩,
  ⟨3241907,3548741⟩
]

theorem screenA121100Block11392_11424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11392 screenA121100Boundary11424 screenA121100Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11392 screenA121100Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11424_11456 : List CellEndpoint := [
  ⟨3241855,3548695⟩,
  ⟨3241803,3548649⟩,
  ⟨3241751,3548603⟩,
  ⟨3241700,3548557⟩,
  ⟨3241648,3548511⟩,
  ⟨3241596,3548465⟩,
  ⟨3241544,3548419⟩,
  ⟨3241493,3548373⟩,
  ⟨3241441,3548326⟩,
  ⟨3241389,3548280⟩,
  ⟨3241337,3548234⟩,
  ⟨3241286,3548188⟩,
  ⟨3241234,3548142⟩,
  ⟨3241182,3548096⟩,
  ⟨3241130,3548050⟩,
  ⟨3241079,3548004⟩,
  ⟨3241027,3547958⟩,
  ⟨3240975,3547912⟩,
  ⟨3240923,3547866⟩,
  ⟨3240872,3547820⟩,
  ⟨3240820,3547774⟩,
  ⟨3240768,3547728⟩,
  ⟨3240716,3547682⟩,
  ⟨3240665,3547636⟩,
  ⟨3240613,3547590⟩,
  ⟨3240561,3547544⟩,
  ⟨3240510,3547498⟩,
  ⟨3240458,3547452⟩,
  ⟨3240406,3547406⟩,
  ⟨3240354,3547360⟩,
  ⟨3240303,3547314⟩,
  ⟨3240251,3547268⟩
]

theorem screenA121100Block11424_11456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11424 screenA121100Boundary11456 screenA121100Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11424 screenA121100Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11456_11488 : List CellEndpoint := [
  ⟨3240199,3547222⟩,
  ⟨3240148,3547176⟩,
  ⟨3240096,3547130⟩,
  ⟨3240044,3547084⟩,
  ⟨3239993,3547038⟩,
  ⟨3239941,3546992⟩,
  ⟨3239889,3546946⟩,
  ⟨3239838,3546900⟩,
  ⟨3239786,3546854⟩,
  ⟨3239734,3546808⟩,
  ⟨3239683,3546762⟩,
  ⟨3239631,3546716⟩,
  ⟨3239579,3546670⟩,
  ⟨3239528,3546624⟩,
  ⟨3239476,3546578⟩,
  ⟨3239424,3546532⟩,
  ⟨3239373,3546486⟩,
  ⟨3239321,3546440⟩,
  ⟨3239270,3546394⟩,
  ⟨3239218,3546348⟩,
  ⟨3239166,3546303⟩,
  ⟨3239115,3546257⟩,
  ⟨3239063,3546211⟩,
  ⟨3239012,3546165⟩,
  ⟨3238960,3546119⟩,
  ⟨3238908,3546073⟩,
  ⟨3238857,3546027⟩,
  ⟨3238805,3545981⟩,
  ⟨3238754,3545935⟩,
  ⟨3238702,3545889⟩,
  ⟨3238650,3545844⟩,
  ⟨3238599,3545798⟩
]

theorem screenA121100Block11456_11488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11456 screenA121100Boundary11488 screenA121100Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11456 screenA121100Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11488_11520 : List CellEndpoint := [
  ⟨3238547,3545752⟩,
  ⟨3238496,3545706⟩,
  ⟨3238444,3545660⟩,
  ⟨3238392,3545614⟩,
  ⟨3238341,3545568⟩,
  ⟨3238289,3545522⟩,
  ⟨3238238,3545477⟩,
  ⟨3238186,3545431⟩,
  ⟨3238135,3545385⟩,
  ⟨3238083,3545339⟩,
  ⟨3238032,3545293⟩,
  ⟨3237980,3545247⟩,
  ⟨3237929,3545201⟩,
  ⟨3237877,3545156⟩,
  ⟨3237825,3545110⟩,
  ⟨3237774,3545064⟩,
  ⟨3237722,3545018⟩,
  ⟨3237671,3544972⟩,
  ⟨3237619,3544926⟩,
  ⟨3237568,3544881⟩,
  ⟨3237516,3544835⟩,
  ⟨3237465,3544789⟩,
  ⟨3237413,3544743⟩,
  ⟨3237362,3544697⟩,
  ⟨3237310,3544652⟩,
  ⟨3237259,3544606⟩,
  ⟨3237207,3544560⟩,
  ⟨3237156,3544514⟩,
  ⟨3237104,3544468⟩,
  ⟨3237053,3544423⟩,
  ⟨3237001,3544377⟩,
  ⟨3236950,3544331⟩
]

theorem screenA121100Block11488_11520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11488 screenA121100Boundary11520 screenA121100Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11488 screenA121100Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11520_11552 : List CellEndpoint := [
  ⟨3236898,3544285⟩,
  ⟨3236847,3544240⟩,
  ⟨3236796,3544194⟩,
  ⟨3236744,3544148⟩,
  ⟨3236693,3544102⟩,
  ⟨3236641,3544057⟩,
  ⟨3236590,3544011⟩,
  ⟨3236538,3543965⟩,
  ⟨3236487,3543919⟩,
  ⟨3236435,3543874⟩,
  ⟨3236384,3543828⟩,
  ⟨3236333,3543782⟩,
  ⟨3236281,3543736⟩,
  ⟨3236230,3543691⟩,
  ⟨3236178,3543645⟩,
  ⟨3236127,3543599⟩,
  ⟨3236075,3543553⟩,
  ⟨3236024,3543508⟩,
  ⟨3235973,3543462⟩,
  ⟨3235921,3543416⟩,
  ⟨3235870,3543371⟩,
  ⟨3235818,3543325⟩,
  ⟨3235767,3543279⟩,
  ⟨3235716,3543234⟩,
  ⟨3235664,3543188⟩,
  ⟨3235613,3543142⟩,
  ⟨3235562,3543097⟩,
  ⟨3235510,3543051⟩,
  ⟨3235459,3543005⟩,
  ⟨3235407,3542960⟩,
  ⟨3235356,3542914⟩,
  ⟨3235305,3542868⟩
]

theorem screenA121100Block11520_11552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11520 screenA121100Boundary11552 screenA121100Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11520 screenA121100Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11552_11584 : List CellEndpoint := [
  ⟨3235253,3542823⟩,
  ⟨3235202,3542777⟩,
  ⟨3235151,3542731⟩,
  ⟨3235099,3542686⟩,
  ⟨3235048,3542640⟩,
  ⟨3234997,3542594⟩,
  ⟨3234945,3542549⟩,
  ⟨3234894,3542503⟩,
  ⟨3234843,3542457⟩,
  ⟨3234791,3542412⟩,
  ⟨3234740,3542366⟩,
  ⟨3234689,3542320⟩,
  ⟨3234637,3542275⟩,
  ⟨3234586,3542229⟩,
  ⟨3234535,3542184⟩,
  ⟨3234483,3542138⟩,
  ⟨3234432,3542092⟩,
  ⟨3234381,3542047⟩,
  ⟨3234329,3542001⟩,
  ⟨3234278,3541956⟩,
  ⟨3234227,3541910⟩,
  ⟨3234175,3541864⟩,
  ⟨3234124,3541819⟩,
  ⟨3234073,3541773⟩,
  ⟨3234022,3541728⟩,
  ⟨3233970,3541682⟩,
  ⟨3233919,3541637⟩,
  ⟨3233868,3541591⟩,
  ⟨3233817,3541545⟩,
  ⟨3233765,3541500⟩,
  ⟨3233714,3541454⟩,
  ⟨3233663,3541409⟩
]

theorem screenA121100Block11552_11584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11552 screenA121100Boundary11584 screenA121100Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11552 screenA121100Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11584_11616 : List CellEndpoint := [
  ⟨3233611,3541363⟩,
  ⟨3233560,3541318⟩,
  ⟨3233509,3541272⟩,
  ⟨3233458,3541227⟩,
  ⟨3233406,3541181⟩,
  ⟨3233355,3541135⟩,
  ⟨3233304,3541090⟩,
  ⟨3233253,3541044⟩,
  ⟨3233201,3540999⟩,
  ⟨3233150,3540953⟩,
  ⟨3233099,3540908⟩,
  ⟨3233048,3540862⟩,
  ⟨3232997,3540817⟩,
  ⟨3232945,3540771⟩,
  ⟨3232894,3540726⟩,
  ⟨3232843,3540680⟩,
  ⟨3232792,3540635⟩,
  ⟨3232741,3540589⟩,
  ⟨3232689,3540544⟩,
  ⟨3232638,3540498⟩,
  ⟨3232587,3540453⟩,
  ⟨3232536,3540407⟩,
  ⟨3232485,3540362⟩,
  ⟨3232433,3540316⟩,
  ⟨3232382,3540271⟩,
  ⟨3232331,3540226⟩,
  ⟨3232280,3540180⟩,
  ⟨3232229,3540135⟩,
  ⟨3232177,3540089⟩,
  ⟨3232126,3540044⟩,
  ⟨3232075,3539998⟩,
  ⟨3232024,3539953⟩
]

theorem screenA121100Block11584_11616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11584 screenA121100Boundary11616 screenA121100Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11584 screenA121100Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11616_11648 : List CellEndpoint := [
  ⟨3231973,3539907⟩,
  ⟨3231922,3539862⟩,
  ⟨3231871,3539816⟩,
  ⟨3231819,3539771⟩,
  ⟨3231768,3539726⟩,
  ⟨3231717,3539680⟩,
  ⟨3231666,3539635⟩,
  ⟨3231615,3539589⟩,
  ⟨3231564,3539544⟩,
  ⟨3231513,3539499⟩,
  ⟨3231461,3539453⟩,
  ⟨3231410,3539408⟩,
  ⟨3231359,3539362⟩,
  ⟨3231308,3539317⟩,
  ⟨3231257,3539271⟩,
  ⟨3231206,3539226⟩,
  ⟨3231155,3539181⟩,
  ⟨3231104,3539135⟩,
  ⟨3231053,3539090⟩,
  ⟨3231002,3539045⟩,
  ⟨3230951,3538999⟩,
  ⟨3230899,3538954⟩,
  ⟨3230848,3538908⟩,
  ⟨3230797,3538863⟩,
  ⟨3230746,3538818⟩,
  ⟨3230695,3538772⟩,
  ⟨3230644,3538727⟩,
  ⟨3230593,3538682⟩,
  ⟨3230542,3538636⟩,
  ⟨3230491,3538591⟩,
  ⟨3230440,3538546⟩,
  ⟨3230389,3538500⟩
]

theorem screenA121100Block11616_11648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11616 screenA121100Boundary11648 screenA121100Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11616 screenA121100Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11648_11680 : List CellEndpoint := [
  ⟨3230338,3538455⟩,
  ⟨3230287,3538410⟩,
  ⟨3230236,3538364⟩,
  ⟨3230185,3538319⟩,
  ⟨3230134,3538274⟩,
  ⟨3230083,3538228⟩,
  ⟨3230032,3538183⟩,
  ⟨3229981,3538138⟩,
  ⟨3229930,3538092⟩,
  ⟨3229878,3538047⟩,
  ⟨3229827,3538002⟩,
  ⟨3229776,3537957⟩,
  ⟨3229725,3537911⟩,
  ⟨3229674,3537866⟩,
  ⟨3229623,3537821⟩,
  ⟨3229572,3537775⟩,
  ⟨3229521,3537730⟩,
  ⟨3229471,3537685⟩,
  ⟨3229420,3537640⟩,
  ⟨3229369,3537594⟩,
  ⟨3229318,3537549⟩,
  ⟨3229267,3537504⟩,
  ⟨3229216,3537458⟩,
  ⟨3229165,3537413⟩,
  ⟨3229114,3537368⟩,
  ⟨3229063,3537323⟩,
  ⟨3229012,3537277⟩,
  ⟨3228961,3537232⟩,
  ⟨3228910,3537187⟩,
  ⟨3228859,3537142⟩,
  ⟨3228808,3537097⟩,
  ⟨3228757,3537051⟩
]

theorem screenA121100Block11648_11680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11648 screenA121100Boundary11680 screenA121100Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11648 screenA121100Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11680_11712 : List CellEndpoint := [
  ⟨3228706,3537006⟩,
  ⟨3228655,3536961⟩,
  ⟨3228604,3536916⟩,
  ⟨3228553,3536870⟩,
  ⟨3228502,3536825⟩,
  ⟨3228452,3536780⟩,
  ⟨3228401,3536735⟩,
  ⟨3228350,3536690⟩,
  ⟨3228299,3536644⟩,
  ⟨3228248,3536599⟩,
  ⟨3228197,3536554⟩,
  ⟨3228146,3536509⟩,
  ⟨3228095,3536464⟩,
  ⟨3228044,3536418⟩,
  ⟨3227993,3536373⟩,
  ⟨3227942,3536328⟩,
  ⟨3227892,3536283⟩,
  ⟨3227841,3536238⟩,
  ⟨3227790,3536193⟩,
  ⟨3227739,3536147⟩,
  ⟨3227688,3536102⟩,
  ⟨3227637,3536057⟩,
  ⟨3227586,3536012⟩,
  ⟨3227535,3535967⟩,
  ⟨3227484,3535922⟩,
  ⟨3227434,3535877⟩,
  ⟨3227383,3535831⟩,
  ⟨3227332,3535786⟩,
  ⟨3227281,3535741⟩,
  ⟨3227230,3535696⟩,
  ⟨3227179,3535651⟩,
  ⟨3227129,3535606⟩
]

theorem screenA121100Block11680_11712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11680 screenA121100Boundary11712 screenA121100Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11680 screenA121100Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11712_11744 : List CellEndpoint := [
  ⟨3227078,3535561⟩,
  ⟨3227027,3535515⟩,
  ⟨3226976,3535470⟩,
  ⟨3226925,3535425⟩,
  ⟨3226874,3535380⟩,
  ⟨3226824,3535335⟩,
  ⟨3226773,3535290⟩,
  ⟨3226722,3535245⟩,
  ⟨3226671,3535200⟩,
  ⟨3226620,3535155⟩,
  ⟨3226569,3535110⟩,
  ⟨3226519,3535065⟩,
  ⟨3226468,3535019⟩,
  ⟨3226417,3534974⟩,
  ⟨3226366,3534929⟩,
  ⟨3226315,3534884⟩,
  ⟨3226265,3534839⟩,
  ⟨3226214,3534794⟩,
  ⟨3226163,3534749⟩,
  ⟨3226112,3534704⟩,
  ⟨3226062,3534659⟩,
  ⟨3226011,3534614⟩,
  ⟨3225960,3534569⟩,
  ⟨3225909,3534524⟩,
  ⟨3225859,3534479⟩,
  ⟨3225808,3534434⟩,
  ⟨3225757,3534389⟩,
  ⟨3225706,3534344⟩,
  ⟨3225655,3534299⟩,
  ⟨3225605,3534254⟩,
  ⟨3225554,3534209⟩,
  ⟨3225503,3534164⟩
]

theorem screenA121100Block11712_11744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11712 screenA121100Boundary11744 screenA121100Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11712 screenA121100Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11744_11776 : List CellEndpoint := [
  ⟨3225453,3534119⟩,
  ⟨3225402,3534074⟩,
  ⟨3225351,3534029⟩,
  ⟨3225300,3533984⟩,
  ⟨3225250,3533939⟩,
  ⟨3225199,3533894⟩,
  ⟨3225148,3533849⟩,
  ⟨3225097,3533804⟩,
  ⟨3225047,3533759⟩,
  ⟨3224996,3533714⟩,
  ⟨3224945,3533669⟩,
  ⟨3224895,3533624⟩,
  ⟨3224844,3533579⟩,
  ⟨3224793,3533534⟩,
  ⟨3224743,3533489⟩,
  ⟨3224692,3533444⟩,
  ⟨3224641,3533399⟩,
  ⟨3224591,3533354⟩,
  ⟨3224540,3533309⟩,
  ⟨3224489,3533264⟩,
  ⟨3224439,3533219⟩,
  ⟨3224388,3533174⟩,
  ⟨3224337,3533129⟩,
  ⟨3224287,3533084⟩,
  ⟨3224236,3533039⟩,
  ⟨3224185,3532994⟩,
  ⟨3224135,3532949⟩,
  ⟨3224084,3532905⟩,
  ⟨3224033,3532860⟩,
  ⟨3223983,3532815⟩,
  ⟨3223932,3532770⟩,
  ⟨3223881,3532725⟩
]

theorem screenA121100Block11744_11776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11744 screenA121100Boundary11776 screenA121100Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 11744 screenA121100Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows11264_11328 : List CellEndpoint := screenA121100Rows11264_11296++screenA121100Rows11296_11328
theorem screenA121100Block11264_11328 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary11328 screenA121100Rows11264_11328 :=
  screenA121100Block11264_11296.append screenA121100Block11296_11328

def screenA121100Rows11328_11392 : List CellEndpoint := screenA121100Rows11328_11360++screenA121100Rows11360_11392
theorem screenA121100Block11328_11392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11328 screenA121100Boundary11392 screenA121100Rows11328_11392 :=
  screenA121100Block11328_11360.append screenA121100Block11360_11392

def screenA121100Rows11264_11392 : List CellEndpoint := screenA121100Rows11264_11328++screenA121100Rows11328_11392
theorem screenA121100Block11264_11392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary11392 screenA121100Rows11264_11392 :=
  screenA121100Block11264_11328.append screenA121100Block11328_11392

def screenA121100Rows11392_11456 : List CellEndpoint := screenA121100Rows11392_11424++screenA121100Rows11424_11456
theorem screenA121100Block11392_11456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11392 screenA121100Boundary11456 screenA121100Rows11392_11456 :=
  screenA121100Block11392_11424.append screenA121100Block11424_11456

def screenA121100Rows11456_11520 : List CellEndpoint := screenA121100Rows11456_11488++screenA121100Rows11488_11520
theorem screenA121100Block11456_11520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11456 screenA121100Boundary11520 screenA121100Rows11456_11520 :=
  screenA121100Block11456_11488.append screenA121100Block11488_11520

def screenA121100Rows11392_11520 : List CellEndpoint := screenA121100Rows11392_11456++screenA121100Rows11456_11520
theorem screenA121100Block11392_11520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11392 screenA121100Boundary11520 screenA121100Rows11392_11520 :=
  screenA121100Block11392_11456.append screenA121100Block11456_11520

def screenA121100Rows11264_11520 : List CellEndpoint := screenA121100Rows11264_11392++screenA121100Rows11392_11520
theorem screenA121100Block11264_11520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary11520 screenA121100Rows11264_11520 :=
  screenA121100Block11264_11392.append screenA121100Block11392_11520

def screenA121100Rows11520_11584 : List CellEndpoint := screenA121100Rows11520_11552++screenA121100Rows11552_11584
theorem screenA121100Block11520_11584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11520 screenA121100Boundary11584 screenA121100Rows11520_11584 :=
  screenA121100Block11520_11552.append screenA121100Block11552_11584

def screenA121100Rows11584_11648 : List CellEndpoint := screenA121100Rows11584_11616++screenA121100Rows11616_11648
theorem screenA121100Block11584_11648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11584 screenA121100Boundary11648 screenA121100Rows11584_11648 :=
  screenA121100Block11584_11616.append screenA121100Block11616_11648

def screenA121100Rows11520_11648 : List CellEndpoint := screenA121100Rows11520_11584++screenA121100Rows11584_11648
theorem screenA121100Block11520_11648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11520 screenA121100Boundary11648 screenA121100Rows11520_11648 :=
  screenA121100Block11520_11584.append screenA121100Block11584_11648

def screenA121100Rows11648_11712 : List CellEndpoint := screenA121100Rows11648_11680++screenA121100Rows11680_11712
theorem screenA121100Block11648_11712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11648 screenA121100Boundary11712 screenA121100Rows11648_11712 :=
  screenA121100Block11648_11680.append screenA121100Block11680_11712

def screenA121100Rows11712_11776 : List CellEndpoint := screenA121100Rows11712_11744++screenA121100Rows11744_11776
theorem screenA121100Block11712_11776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11712 screenA121100Boundary11776 screenA121100Rows11712_11776 :=
  screenA121100Block11712_11744.append screenA121100Block11744_11776

def screenA121100Rows11648_11776 : List CellEndpoint := screenA121100Rows11648_11712++screenA121100Rows11712_11776
theorem screenA121100Block11648_11776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11648 screenA121100Boundary11776 screenA121100Rows11648_11776 :=
  screenA121100Block11648_11712.append screenA121100Block11712_11776

def screenA121100Rows11520_11776 : List CellEndpoint := screenA121100Rows11520_11648++screenA121100Rows11648_11776
theorem screenA121100Block11520_11776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11520 screenA121100Boundary11776 screenA121100Rows11520_11776 :=
  screenA121100Block11520_11648.append screenA121100Block11648_11776

def screenA121100Rows11264_11776 : List CellEndpoint := screenA121100Rows11264_11520++screenA121100Rows11520_11776
theorem screenA121100Block11264_11776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary11264 screenA121100Boundary11776 screenA121100Rows11264_11776 :=
  screenA121100Block11264_11520.append screenA121100Block11520_11776

end V8.RealModel.ScreenGrid
