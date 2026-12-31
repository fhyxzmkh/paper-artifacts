import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows11264_11296 : List CellEndpoint := [
  ⟨3560385,3841425⟩,
  ⟨3560337,3841381⟩,
  ⟨3560290,3841337⟩,
  ⟨3560242,3841294⟩,
  ⟨3560195,3841250⟩,
  ⟨3560147,3841207⟩,
  ⟨3560100,3841163⟩,
  ⟨3560052,3841120⟩,
  ⟨3560005,3841076⟩,
  ⟨3559957,3841033⟩,
  ⟨3559909,3840989⟩,
  ⟨3559862,3840945⟩,
  ⟨3559814,3840902⟩,
  ⟨3559767,3840858⟩,
  ⟨3559719,3840815⟩,
  ⟨3559672,3840771⟩,
  ⟨3559624,3840728⟩,
  ⟨3559577,3840684⟩,
  ⟨3559529,3840641⟩,
  ⟨3559482,3840597⟩,
  ⟨3559434,3840554⟩,
  ⟨3559387,3840510⟩,
  ⟨3559339,3840467⟩,
  ⟨3559292,3840423⟩,
  ⟨3559244,3840380⟩,
  ⟨3559197,3840336⟩,
  ⟨3559149,3840293⟩,
  ⟨3559102,3840249⟩,
  ⟨3559054,3840206⟩,
  ⟨3559007,3840162⟩,
  ⟨3558959,3840119⟩,
  ⟨3558912,3840075⟩
]

theorem screenA353500Block11264_11296 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary11296 screenA353500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11264 screenA353500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11296_11328 : List CellEndpoint := [
  ⟨3558864,3840032⟩,
  ⟨3558817,3839988⟩,
  ⟨3558770,3839945⟩,
  ⟨3558722,3839902⟩,
  ⟨3558675,3839858⟩,
  ⟨3558627,3839815⟩,
  ⟨3558580,3839771⟩,
  ⟨3558532,3839728⟩,
  ⟨3558485,3839684⟩,
  ⟨3558437,3839641⟩,
  ⟨3558390,3839597⟩,
  ⟨3558343,3839554⟩,
  ⟨3558295,3839511⟩,
  ⟨3558248,3839467⟩,
  ⟨3558200,3839424⟩,
  ⟨3558153,3839380⟩,
  ⟨3558106,3839337⟩,
  ⟨3558058,3839294⟩,
  ⟨3558011,3839250⟩,
  ⟨3557963,3839207⟩,
  ⟨3557916,3839163⟩,
  ⟨3557869,3839120⟩,
  ⟨3557821,3839077⟩,
  ⟨3557774,3839033⟩,
  ⟨3557726,3838990⟩,
  ⟨3557679,3838946⟩,
  ⟨3557632,3838903⟩,
  ⟨3557584,3838860⟩,
  ⟨3557537,3838816⟩,
  ⟨3557490,3838773⟩,
  ⟨3557442,3838729⟩,
  ⟨3557395,3838686⟩
]

theorem screenA353500Block11296_11328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11296 screenA353500Boundary11328 screenA353500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11296 screenA353500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11328_11360 : List CellEndpoint := [
  ⟨3557347,3838643⟩,
  ⟨3557300,3838599⟩,
  ⟨3557253,3838556⟩,
  ⟨3557205,3838513⟩,
  ⟨3557158,3838469⟩,
  ⟨3557111,3838426⟩,
  ⟨3557063,3838383⟩,
  ⟨3557016,3838339⟩,
  ⟨3556969,3838296⟩,
  ⟨3556921,3838253⟩,
  ⟨3556874,3838209⟩,
  ⟨3556827,3838166⟩,
  ⟨3556779,3838123⟩,
  ⟨3556732,3838079⟩,
  ⟨3556685,3838036⟩,
  ⟨3556638,3837993⟩,
  ⟨3556590,3837949⟩,
  ⟨3556543,3837906⟩,
  ⟨3556496,3837863⟩,
  ⟨3556448,3837820⟩,
  ⟨3556401,3837776⟩,
  ⟨3556354,3837733⟩,
  ⟨3556307,3837690⟩,
  ⟨3556259,3837646⟩,
  ⟨3556212,3837603⟩,
  ⟨3556165,3837560⟩,
  ⟨3556117,3837517⟩,
  ⟨3556070,3837473⟩,
  ⟨3556023,3837430⟩,
  ⟨3555976,3837387⟩,
  ⟨3555928,3837344⟩,
  ⟨3555881,3837300⟩
]

theorem screenA353500Block11328_11360 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11328 screenA353500Boundary11360 screenA353500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11328 screenA353500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11360_11392 : List CellEndpoint := [
  ⟨3555834,3837257⟩,
  ⟨3555787,3837214⟩,
  ⟨3555739,3837171⟩,
  ⟨3555692,3837127⟩,
  ⟨3555645,3837084⟩,
  ⟨3555598,3837041⟩,
  ⟨3555551,3836998⟩,
  ⟨3555503,3836954⟩,
  ⟨3555456,3836911⟩,
  ⟨3555409,3836868⟩,
  ⟨3555362,3836825⟩,
  ⟨3555314,3836782⟩,
  ⟨3555267,3836738⟩,
  ⟨3555220,3836695⟩,
  ⟨3555173,3836652⟩,
  ⟨3555126,3836609⟩,
  ⟨3555078,3836565⟩,
  ⟨3555031,3836522⟩,
  ⟨3554984,3836479⟩,
  ⟨3554937,3836436⟩,
  ⟨3554890,3836393⟩,
  ⟨3554842,3836350⟩,
  ⟨3554795,3836306⟩,
  ⟨3554748,3836263⟩,
  ⟨3554701,3836220⟩,
  ⟨3554654,3836177⟩,
  ⟨3554607,3836134⟩,
  ⟨3554559,3836091⟩,
  ⟨3554512,3836047⟩,
  ⟨3554465,3836004⟩,
  ⟨3554418,3835961⟩,
  ⟨3554371,3835918⟩
]

theorem screenA353500Block11360_11392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11360 screenA353500Boundary11392 screenA353500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11360 screenA353500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11392_11424 : List CellEndpoint := [
  ⟨3554324,3835875⟩,
  ⟨3554277,3835832⟩,
  ⟨3554229,3835789⟩,
  ⟨3554182,3835745⟩,
  ⟨3554135,3835702⟩,
  ⟨3554088,3835659⟩,
  ⟨3554041,3835616⟩,
  ⟨3553994,3835573⟩,
  ⟨3553947,3835530⟩,
  ⟨3553900,3835487⟩,
  ⟨3553852,3835444⟩,
  ⟨3553805,3835400⟩,
  ⟨3553758,3835357⟩,
  ⟨3553711,3835314⟩,
  ⟨3553664,3835271⟩,
  ⟨3553617,3835228⟩,
  ⟨3553570,3835185⟩,
  ⟨3553523,3835142⟩,
  ⟨3553476,3835099⟩,
  ⟨3553429,3835056⟩,
  ⟨3553381,3835013⟩,
  ⟨3553334,3834970⟩,
  ⟨3553287,3834926⟩,
  ⟨3553240,3834883⟩,
  ⟨3553193,3834840⟩,
  ⟨3553146,3834797⟩,
  ⟨3553099,3834754⟩,
  ⟨3553052,3834711⟩,
  ⟨3553005,3834668⟩,
  ⟨3552958,3834625⟩,
  ⟨3552911,3834582⟩,
  ⟨3552864,3834539⟩
]

theorem screenA353500Block11392_11424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11392 screenA353500Boundary11424 screenA353500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11392 screenA353500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11424_11456 : List CellEndpoint := [
  ⟨3552817,3834496⟩,
  ⟨3552770,3834453⟩,
  ⟨3552723,3834410⟩,
  ⟨3552676,3834367⟩,
  ⟨3552629,3834324⟩,
  ⟨3552582,3834281⟩,
  ⟨3552535,3834238⟩,
  ⟨3552487,3834195⟩,
  ⟨3552440,3834152⟩,
  ⟨3552393,3834109⟩,
  ⟨3552346,3834066⟩,
  ⟨3552299,3834023⟩,
  ⟨3552252,3833980⟩,
  ⟨3552205,3833937⟩,
  ⟨3552158,3833894⟩,
  ⟨3552111,3833851⟩,
  ⟨3552064,3833808⟩,
  ⟨3552018,3833765⟩,
  ⟨3551971,3833722⟩,
  ⟨3551924,3833679⟩,
  ⟨3551877,3833636⟩,
  ⟨3551830,3833593⟩,
  ⟨3551783,3833550⟩,
  ⟨3551736,3833507⟩,
  ⟨3551689,3833464⟩,
  ⟨3551642,3833421⟩,
  ⟨3551595,3833378⟩,
  ⟨3551548,3833335⟩,
  ⟨3551501,3833292⟩,
  ⟨3551454,3833249⟩,
  ⟨3551407,3833206⟩,
  ⟨3551360,3833163⟩
]

theorem screenA353500Block11424_11456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11424 screenA353500Boundary11456 screenA353500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11424 screenA353500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11456_11488 : List CellEndpoint := [
  ⟨3551313,3833121⟩,
  ⟨3551266,3833078⟩,
  ⟨3551219,3833035⟩,
  ⟨3551172,3832992⟩,
  ⟨3551125,3832949⟩,
  ⟨3551079,3832906⟩,
  ⟨3551032,3832863⟩,
  ⟨3550985,3832820⟩,
  ⟨3550938,3832777⟩,
  ⟨3550891,3832734⟩,
  ⟨3550844,3832691⟩,
  ⟨3550797,3832649⟩,
  ⟨3550750,3832606⟩,
  ⟨3550703,3832563⟩,
  ⟨3550656,3832520⟩,
  ⟨3550610,3832477⟩,
  ⟨3550563,3832434⟩,
  ⟨3550516,3832391⟩,
  ⟨3550469,3832348⟩,
  ⟨3550422,3832305⟩,
  ⟨3550375,3832263⟩,
  ⟨3550328,3832220⟩,
  ⟨3550281,3832177⟩,
  ⟨3550235,3832134⟩,
  ⟨3550188,3832091⟩,
  ⟨3550141,3832048⟩,
  ⟨3550094,3832006⟩,
  ⟨3550047,3831963⟩,
  ⟨3550000,3831920⟩,
  ⟨3549954,3831877⟩,
  ⟨3549907,3831834⟩,
  ⟨3549860,3831791⟩
]

theorem screenA353500Block11456_11488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11456 screenA353500Boundary11488 screenA353500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11456 screenA353500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11488_11520 : List CellEndpoint := [
  ⟨3549813,3831749⟩,
  ⟨3549766,3831706⟩,
  ⟨3549719,3831663⟩,
  ⟨3549673,3831620⟩,
  ⟨3549626,3831577⟩,
  ⟨3549579,3831534⟩,
  ⟨3549532,3831492⟩,
  ⟨3549485,3831449⟩,
  ⟨3549439,3831406⟩,
  ⟨3549392,3831363⟩,
  ⟨3549345,3831320⟩,
  ⟨3549298,3831278⟩,
  ⟨3549251,3831235⟩,
  ⟨3549205,3831192⟩,
  ⟨3549158,3831149⟩,
  ⟨3549111,3831107⟩,
  ⟨3549064,3831064⟩,
  ⟨3549018,3831021⟩,
  ⟨3548971,3830978⟩,
  ⟨3548924,3830935⟩,
  ⟨3548877,3830893⟩,
  ⟨3548831,3830850⟩,
  ⟨3548784,3830807⟩,
  ⟨3548737,3830764⟩,
  ⟨3548690,3830722⟩,
  ⟨3548644,3830679⟩,
  ⟨3548597,3830636⟩,
  ⟨3548550,3830593⟩,
  ⟨3548503,3830551⟩,
  ⟨3548457,3830508⟩,
  ⟨3548410,3830465⟩,
  ⟨3548363,3830423⟩
]

theorem screenA353500Block11488_11520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11488 screenA353500Boundary11520 screenA353500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11488 screenA353500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11520_11552 : List CellEndpoint := [
  ⟨3548316,3830380⟩,
  ⟨3548270,3830337⟩,
  ⟨3548223,3830294⟩,
  ⟨3548176,3830252⟩,
  ⟨3548130,3830209⟩,
  ⟨3548083,3830166⟩,
  ⟨3548036,3830124⟩,
  ⟨3547989,3830081⟩,
  ⟨3547943,3830038⟩,
  ⟨3547896,3829996⟩,
  ⟨3547849,3829953⟩,
  ⟨3547803,3829910⟩,
  ⟨3547756,3829867⟩,
  ⟨3547709,3829825⟩,
  ⟨3547663,3829782⟩,
  ⟨3547616,3829739⟩,
  ⟨3547569,3829697⟩,
  ⟨3547522,3829654⟩,
  ⟨3547476,3829611⟩,
  ⟨3547429,3829569⟩,
  ⟨3547382,3829526⟩,
  ⟨3547336,3829484⟩,
  ⟨3547289,3829441⟩,
  ⟨3547242,3829398⟩,
  ⟨3547196,3829356⟩,
  ⟨3547149,3829313⟩,
  ⟨3547103,3829270⟩,
  ⟨3547056,3829228⟩,
  ⟨3547009,3829185⟩,
  ⟨3546963,3829142⟩,
  ⟨3546916,3829100⟩,
  ⟨3546869,3829057⟩
]

theorem screenA353500Block11520_11552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11520 screenA353500Boundary11552 screenA353500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11520 screenA353500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11552_11584 : List CellEndpoint := [
  ⟨3546823,3829015⟩,
  ⟨3546776,3828972⟩,
  ⟨3546729,3828929⟩,
  ⟨3546683,3828887⟩,
  ⟨3546636,3828844⟩,
  ⟨3546590,3828802⟩,
  ⟨3546543,3828759⟩,
  ⟨3546496,3828716⟩,
  ⟨3546450,3828674⟩,
  ⟨3546403,3828631⟩,
  ⟨3546357,3828589⟩,
  ⟨3546310,3828546⟩,
  ⟨3546263,3828503⟩,
  ⟨3546217,3828461⟩,
  ⟨3546170,3828418⟩,
  ⟨3546124,3828376⟩,
  ⟨3546077,3828333⟩,
  ⟨3546031,3828291⟩,
  ⟨3545984,3828248⟩,
  ⟨3545937,3828206⟩,
  ⟨3545891,3828163⟩,
  ⟨3545844,3828120⟩,
  ⟨3545798,3828078⟩,
  ⟨3545751,3828035⟩,
  ⟨3545705,3827993⟩,
  ⟨3545658,3827950⟩,
  ⟨3545612,3827908⟩,
  ⟨3545565,3827865⟩,
  ⟨3545518,3827823⟩,
  ⟨3545472,3827780⟩,
  ⟨3545425,3827738⟩,
  ⟨3545379,3827695⟩
]

theorem screenA353500Block11552_11584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11552 screenA353500Boundary11584 screenA353500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11552 screenA353500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11584_11616 : List CellEndpoint := [
  ⟨3545332,3827653⟩,
  ⟨3545286,3827610⟩,
  ⟨3545239,3827568⟩,
  ⟨3545193,3827525⟩,
  ⟨3545146,3827483⟩,
  ⟨3545100,3827440⟩,
  ⟨3545053,3827398⟩,
  ⟨3545007,3827355⟩,
  ⟨3544960,3827313⟩,
  ⟨3544914,3827270⟩,
  ⟨3544867,3827228⟩,
  ⟨3544821,3827185⟩,
  ⟨3544774,3827143⟩,
  ⟨3544728,3827100⟩,
  ⟨3544681,3827058⟩,
  ⟨3544635,3827015⟩,
  ⟨3544588,3826973⟩,
  ⟨3544542,3826930⟩,
  ⟨3544496,3826888⟩,
  ⟨3544449,3826846⟩,
  ⟨3544403,3826803⟩,
  ⟨3544356,3826761⟩,
  ⟨3544310,3826718⟩,
  ⟨3544263,3826676⟩,
  ⟨3544217,3826633⟩,
  ⟨3544170,3826591⟩,
  ⟨3544124,3826549⟩,
  ⟨3544078,3826506⟩,
  ⟨3544031,3826464⟩,
  ⟨3543985,3826421⟩,
  ⟨3543938,3826379⟩,
  ⟨3543892,3826336⟩
]

theorem screenA353500Block11584_11616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11584 screenA353500Boundary11616 screenA353500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11584 screenA353500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11616_11648 : List CellEndpoint := [
  ⟨3543845,3826294⟩,
  ⟨3543799,3826252⟩,
  ⟨3543753,3826209⟩,
  ⟨3543706,3826167⟩,
  ⟨3543660,3826124⟩,
  ⟨3543613,3826082⟩,
  ⟨3543567,3826040⟩,
  ⟨3543521,3825997⟩,
  ⟨3543474,3825955⟩,
  ⟨3543428,3825913⟩,
  ⟨3543381,3825870⟩,
  ⟨3543335,3825828⟩,
  ⟨3543289,3825785⟩,
  ⟨3543242,3825743⟩,
  ⟨3543196,3825701⟩,
  ⟨3543150,3825658⟩,
  ⟨3543103,3825616⟩,
  ⟨3543057,3825574⟩,
  ⟨3543011,3825531⟩,
  ⟨3542964,3825489⟩,
  ⟨3542918,3825447⟩,
  ⟨3542871,3825404⟩,
  ⟨3542825,3825362⟩,
  ⟨3542779,3825320⟩,
  ⟨3542732,3825277⟩,
  ⟨3542686,3825235⟩,
  ⟨3542640,3825193⟩,
  ⟨3542593,3825150⟩,
  ⟨3542547,3825108⟩,
  ⟨3542501,3825066⟩,
  ⟨3542454,3825023⟩,
  ⟨3542408,3824981⟩
]

theorem screenA353500Block11616_11648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11616 screenA353500Boundary11648 screenA353500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11616 screenA353500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11648_11680 : List CellEndpoint := [
  ⟨3542362,3824939⟩,
  ⟨3542315,3824896⟩,
  ⟨3542269,3824854⟩,
  ⟨3542223,3824812⟩,
  ⟨3542177,3824770⟩,
  ⟨3542130,3824727⟩,
  ⟨3542084,3824685⟩,
  ⟨3542038,3824643⟩,
  ⟨3541991,3824600⟩,
  ⟨3541945,3824558⟩,
  ⟨3541899,3824516⟩,
  ⟨3541853,3824474⟩,
  ⟨3541806,3824431⟩,
  ⟨3541760,3824389⟩,
  ⟨3541714,3824347⟩,
  ⟨3541667,3824305⟩,
  ⟨3541621,3824262⟩,
  ⟨3541575,3824220⟩,
  ⟨3541529,3824178⟩,
  ⟨3541482,3824136⟩,
  ⟨3541436,3824093⟩,
  ⟨3541390,3824051⟩,
  ⟨3541344,3824009⟩,
  ⟨3541297,3823967⟩,
  ⟨3541251,3823924⟩,
  ⟨3541205,3823882⟩,
  ⟨3541159,3823840⟩,
  ⟨3541112,3823798⟩,
  ⟨3541066,3823756⟩,
  ⟨3541020,3823713⟩,
  ⟨3540974,3823671⟩,
  ⟨3540928,3823629⟩
]

theorem screenA353500Block11648_11680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11648 screenA353500Boundary11680 screenA353500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11648 screenA353500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11680_11712 : List CellEndpoint := [
  ⟨3540881,3823587⟩,
  ⟨3540835,3823545⟩,
  ⟨3540789,3823502⟩,
  ⟨3540743,3823460⟩,
  ⟨3540696,3823418⟩,
  ⟨3540650,3823376⟩,
  ⟨3540604,3823334⟩,
  ⟨3540558,3823291⟩,
  ⟨3540512,3823249⟩,
  ⟨3540465,3823207⟩,
  ⟨3540419,3823165⟩,
  ⟨3540373,3823123⟩,
  ⟨3540327,3823081⟩,
  ⟨3540281,3823038⟩,
  ⟨3540235,3822996⟩,
  ⟨3540188,3822954⟩,
  ⟨3540142,3822912⟩,
  ⟨3540096,3822870⟩,
  ⟨3540050,3822828⟩,
  ⟨3540004,3822785⟩,
  ⟨3539958,3822743⟩,
  ⟨3539911,3822701⟩,
  ⟨3539865,3822659⟩,
  ⟨3539819,3822617⟩,
  ⟨3539773,3822575⟩,
  ⟨3539727,3822533⟩,
  ⟨3539681,3822491⟩,
  ⟨3539634,3822448⟩,
  ⟨3539588,3822406⟩,
  ⟨3539542,3822364⟩,
  ⟨3539496,3822322⟩,
  ⟨3539450,3822280⟩
]

theorem screenA353500Block11680_11712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11680 screenA353500Boundary11712 screenA353500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11680 screenA353500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11712_11744 : List CellEndpoint := [
  ⟨3539404,3822238⟩,
  ⟨3539358,3822196⟩,
  ⟨3539312,3822154⟩,
  ⟨3539266,3822112⟩,
  ⟨3539219,3822070⟩,
  ⟨3539173,3822028⟩,
  ⟨3539127,3821985⟩,
  ⟨3539081,3821943⟩,
  ⟨3539035,3821901⟩,
  ⟨3538989,3821859⟩,
  ⟨3538943,3821817⟩,
  ⟨3538897,3821775⟩,
  ⟨3538851,3821733⟩,
  ⟨3538805,3821691⟩,
  ⟨3538759,3821649⟩,
  ⟨3538712,3821607⟩,
  ⟨3538666,3821565⟩,
  ⟨3538620,3821523⟩,
  ⟨3538574,3821481⟩,
  ⟨3538528,3821439⟩,
  ⟨3538482,3821397⟩,
  ⟨3538436,3821355⟩,
  ⟨3538390,3821313⟩,
  ⟨3538344,3821271⟩,
  ⟨3538298,3821229⟩,
  ⟨3538252,3821187⟩,
  ⟨3538206,3821144⟩,
  ⟨3538160,3821102⟩,
  ⟨3538114,3821060⟩,
  ⟨3538068,3821018⟩,
  ⟨3538022,3820976⟩,
  ⟨3537976,3820934⟩
]

theorem screenA353500Block11712_11744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11712 screenA353500Boundary11744 screenA353500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11712 screenA353500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11744_11776 : List CellEndpoint := [
  ⟨3537930,3820892⟩,
  ⟨3537884,3820850⟩,
  ⟨3537838,3820808⟩,
  ⟨3537792,3820766⟩,
  ⟨3537746,3820725⟩,
  ⟨3537700,3820683⟩,
  ⟨3537654,3820641⟩,
  ⟨3537608,3820599⟩,
  ⟨3537562,3820557⟩,
  ⟨3537516,3820515⟩,
  ⟨3537470,3820473⟩,
  ⟨3537424,3820431⟩,
  ⟨3537378,3820389⟩,
  ⟨3537332,3820347⟩,
  ⟨3537286,3820305⟩,
  ⟨3537240,3820263⟩,
  ⟨3537194,3820221⟩,
  ⟨3537148,3820179⟩,
  ⟨3537102,3820137⟩,
  ⟨3537056,3820095⟩,
  ⟨3537010,3820053⟩,
  ⟨3536964,3820011⟩,
  ⟨3536918,3819969⟩,
  ⟨3536872,3819927⟩,
  ⟨3536826,3819885⟩,
  ⟨3536780,3819844⟩,
  ⟨3536734,3819802⟩,
  ⟨3536688,3819760⟩,
  ⟨3536643,3819718⟩,
  ⟨3536597,3819676⟩,
  ⟨3536551,3819634⟩,
  ⟨3536505,3819592⟩
]

theorem screenA353500Block11744_11776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11744 screenA353500Boundary11776 screenA353500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 11744 screenA353500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows11264_11328 : List CellEndpoint := screenA353500Rows11264_11296++screenA353500Rows11296_11328
theorem screenA353500Block11264_11328 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary11328 screenA353500Rows11264_11328 :=
  screenA353500Block11264_11296.append screenA353500Block11296_11328

def screenA353500Rows11328_11392 : List CellEndpoint := screenA353500Rows11328_11360++screenA353500Rows11360_11392
theorem screenA353500Block11328_11392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11328 screenA353500Boundary11392 screenA353500Rows11328_11392 :=
  screenA353500Block11328_11360.append screenA353500Block11360_11392

def screenA353500Rows11264_11392 : List CellEndpoint := screenA353500Rows11264_11328++screenA353500Rows11328_11392
theorem screenA353500Block11264_11392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary11392 screenA353500Rows11264_11392 :=
  screenA353500Block11264_11328.append screenA353500Block11328_11392

def screenA353500Rows11392_11456 : List CellEndpoint := screenA353500Rows11392_11424++screenA353500Rows11424_11456
theorem screenA353500Block11392_11456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11392 screenA353500Boundary11456 screenA353500Rows11392_11456 :=
  screenA353500Block11392_11424.append screenA353500Block11424_11456

def screenA353500Rows11456_11520 : List CellEndpoint := screenA353500Rows11456_11488++screenA353500Rows11488_11520
theorem screenA353500Block11456_11520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11456 screenA353500Boundary11520 screenA353500Rows11456_11520 :=
  screenA353500Block11456_11488.append screenA353500Block11488_11520

def screenA353500Rows11392_11520 : List CellEndpoint := screenA353500Rows11392_11456++screenA353500Rows11456_11520
theorem screenA353500Block11392_11520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11392 screenA353500Boundary11520 screenA353500Rows11392_11520 :=
  screenA353500Block11392_11456.append screenA353500Block11456_11520

def screenA353500Rows11264_11520 : List CellEndpoint := screenA353500Rows11264_11392++screenA353500Rows11392_11520
theorem screenA353500Block11264_11520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary11520 screenA353500Rows11264_11520 :=
  screenA353500Block11264_11392.append screenA353500Block11392_11520

def screenA353500Rows11520_11584 : List CellEndpoint := screenA353500Rows11520_11552++screenA353500Rows11552_11584
theorem screenA353500Block11520_11584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11520 screenA353500Boundary11584 screenA353500Rows11520_11584 :=
  screenA353500Block11520_11552.append screenA353500Block11552_11584

def screenA353500Rows11584_11648 : List CellEndpoint := screenA353500Rows11584_11616++screenA353500Rows11616_11648
theorem screenA353500Block11584_11648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11584 screenA353500Boundary11648 screenA353500Rows11584_11648 :=
  screenA353500Block11584_11616.append screenA353500Block11616_11648

def screenA353500Rows11520_11648 : List CellEndpoint := screenA353500Rows11520_11584++screenA353500Rows11584_11648
theorem screenA353500Block11520_11648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11520 screenA353500Boundary11648 screenA353500Rows11520_11648 :=
  screenA353500Block11520_11584.append screenA353500Block11584_11648

def screenA353500Rows11648_11712 : List CellEndpoint := screenA353500Rows11648_11680++screenA353500Rows11680_11712
theorem screenA353500Block11648_11712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11648 screenA353500Boundary11712 screenA353500Rows11648_11712 :=
  screenA353500Block11648_11680.append screenA353500Block11680_11712

def screenA353500Rows11712_11776 : List CellEndpoint := screenA353500Rows11712_11744++screenA353500Rows11744_11776
theorem screenA353500Block11712_11776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11712 screenA353500Boundary11776 screenA353500Rows11712_11776 :=
  screenA353500Block11712_11744.append screenA353500Block11744_11776

def screenA353500Rows11648_11776 : List CellEndpoint := screenA353500Rows11648_11712++screenA353500Rows11712_11776
theorem screenA353500Block11648_11776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11648 screenA353500Boundary11776 screenA353500Rows11648_11776 :=
  screenA353500Block11648_11712.append screenA353500Block11712_11776

def screenA353500Rows11520_11776 : List CellEndpoint := screenA353500Rows11520_11648++screenA353500Rows11648_11776
theorem screenA353500Block11520_11776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11520 screenA353500Boundary11776 screenA353500Rows11520_11776 :=
  screenA353500Block11520_11648.append screenA353500Block11648_11776

def screenA353500Rows11264_11776 : List CellEndpoint := screenA353500Rows11264_11520++screenA353500Rows11520_11776
theorem screenA353500Block11264_11776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary11264 screenA353500Boundary11776 screenA353500Rows11264_11776 :=
  screenA353500Block11264_11520.append screenA353500Block11520_11776

end V8.RealModel.ScreenGrid
