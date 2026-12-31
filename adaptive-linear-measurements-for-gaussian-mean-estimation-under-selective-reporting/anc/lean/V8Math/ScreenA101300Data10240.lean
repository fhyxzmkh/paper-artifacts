import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows10240_10272 : List CellEndpoint := [
  ⟨3251063,3555394⟩,
  ⟨3251006,3555342⟩,
  ⟨3250949,3555291⟩,
  ⟨3250891,3555240⟩,
  ⟨3250834,3555188⟩,
  ⟨3250777,3555137⟩,
  ⟨3250720,3555086⟩,
  ⟨3250663,3555035⟩,
  ⟨3250606,3554983⟩,
  ⟨3250549,3554932⟩,
  ⟨3250492,3554881⟩,
  ⟨3250434,3554829⟩,
  ⟨3250377,3554778⟩,
  ⟨3250320,3554727⟩,
  ⟨3250263,3554675⟩,
  ⟨3250206,3554624⟩,
  ⟨3250149,3554573⟩,
  ⟨3250092,3554522⟩,
  ⟨3250035,3554470⟩,
  ⟨3249978,3554419⟩,
  ⟨3249921,3554368⟩,
  ⟨3249864,3554316⟩,
  ⟨3249807,3554265⟩,
  ⟨3249750,3554214⟩,
  ⟨3249693,3554163⟩,
  ⟨3249635,3554111⟩,
  ⟨3249578,3554060⟩,
  ⟨3249521,3554009⟩,
  ⟨3249464,3553958⟩,
  ⟨3249407,3553907⟩,
  ⟨3249350,3553855⟩,
  ⟨3249293,3553804⟩
]

theorem screenA101300Block10240_10272 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10240 screenA101300Boundary10272 screenA101300Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10240 screenA101300Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10272_10304 : List CellEndpoint := [
  ⟨3249236,3553753⟩,
  ⟨3249179,3553702⟩,
  ⟨3249122,3553651⟩,
  ⟨3249065,3553599⟩,
  ⟨3249008,3553548⟩,
  ⟨3248951,3553497⟩,
  ⟨3248894,3553446⟩,
  ⟨3248837,3553395⟩,
  ⟨3248780,3553343⟩,
  ⟨3248723,3553292⟩,
  ⟨3248666,3553241⟩,
  ⟨3248609,3553190⟩,
  ⟨3248553,3553139⟩,
  ⟨3248496,3553088⟩,
  ⟨3248439,3553036⟩,
  ⟨3248382,3552985⟩,
  ⟨3248325,3552934⟩,
  ⟨3248268,3552883⟩,
  ⟨3248211,3552832⟩,
  ⟨3248154,3552781⟩,
  ⟨3248097,3552730⟩,
  ⟨3248040,3552678⟩,
  ⟨3247983,3552627⟩,
  ⟨3247926,3552576⟩,
  ⟨3247869,3552525⟩,
  ⟨3247812,3552474⟩,
  ⟨3247756,3552423⟩,
  ⟨3247699,3552372⟩,
  ⟨3247642,3552321⟩,
  ⟨3247585,3552270⟩,
  ⟨3247528,3552219⟩,
  ⟨3247471,3552168⟩
]

theorem screenA101300Block10272_10304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10272 screenA101300Boundary10304 screenA101300Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10272 screenA101300Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10304_10336 : List CellEndpoint := [
  ⟨3247414,3552116⟩,
  ⟨3247357,3552065⟩,
  ⟨3247300,3552014⟩,
  ⟨3247244,3551963⟩,
  ⟨3247187,3551912⟩,
  ⟨3247130,3551861⟩,
  ⟨3247073,3551810⟩,
  ⟨3247016,3551759⟩,
  ⟨3246959,3551708⟩,
  ⟨3246903,3551657⟩,
  ⟨3246846,3551606⟩,
  ⟨3246789,3551555⟩,
  ⟨3246732,3551504⟩,
  ⟨3246675,3551453⟩,
  ⟨3246618,3551402⟩,
  ⟨3246562,3551351⟩,
  ⟨3246505,3551300⟩,
  ⟨3246448,3551249⟩,
  ⟨3246391,3551198⟩,
  ⟨3246334,3551147⟩,
  ⟨3246278,3551096⟩,
  ⟨3246221,3551045⟩,
  ⟨3246164,3550994⟩,
  ⟨3246107,3550943⟩,
  ⟨3246050,3550892⟩,
  ⟨3245994,3550841⟩,
  ⟨3245937,3550790⟩,
  ⟨3245880,3550739⟩,
  ⟨3245823,3550688⟩,
  ⟨3245767,3550637⟩,
  ⟨3245710,3550586⟩,
  ⟨3245653,3550535⟩
]

theorem screenA101300Block10304_10336 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10304 screenA101300Boundary10336 screenA101300Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10304 screenA101300Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10336_10368 : List CellEndpoint := [
  ⟨3245596,3550484⟩,
  ⟨3245540,3550433⟩,
  ⟨3245483,3550383⟩,
  ⟨3245426,3550332⟩,
  ⟨3245369,3550281⟩,
  ⟨3245313,3550230⟩,
  ⟨3245256,3550179⟩,
  ⟨3245199,3550128⟩,
  ⟨3245142,3550077⟩,
  ⟨3245086,3550026⟩,
  ⟨3245029,3549975⟩,
  ⟨3244972,3549924⟩,
  ⟨3244916,3549873⟩,
  ⟨3244859,3549823⟩,
  ⟨3244802,3549772⟩,
  ⟨3244746,3549721⟩,
  ⟨3244689,3549670⟩,
  ⟨3244632,3549619⟩,
  ⟨3244575,3549568⟩,
  ⟨3244519,3549517⟩,
  ⟨3244462,3549467⟩,
  ⟨3244405,3549416⟩,
  ⟨3244349,3549365⟩,
  ⟨3244292,3549314⟩,
  ⟨3244236,3549263⟩,
  ⟨3244179,3549212⟩,
  ⟨3244122,3549162⟩,
  ⟨3244066,3549111⟩,
  ⟨3244009,3549060⟩,
  ⟨3243952,3549009⟩,
  ⟨3243896,3548958⟩,
  ⟨3243839,3548907⟩
]

theorem screenA101300Block10336_10368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10336 screenA101300Boundary10368 screenA101300Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10336 screenA101300Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10368_10400 : List CellEndpoint := [
  ⟨3243783,3548857⟩,
  ⟨3243726,3548806⟩,
  ⟨3243669,3548755⟩,
  ⟨3243613,3548704⟩,
  ⟨3243556,3548654⟩,
  ⟨3243500,3548603⟩,
  ⟨3243443,3548552⟩,
  ⟨3243386,3548501⟩,
  ⟨3243330,3548450⟩,
  ⟨3243273,3548400⟩,
  ⟨3243217,3548349⟩,
  ⟨3243160,3548298⟩,
  ⟨3243104,3548247⟩,
  ⟨3243047,3548197⟩,
  ⟨3242990,3548146⟩,
  ⟨3242934,3548095⟩,
  ⟨3242877,3548044⟩,
  ⟨3242821,3547994⟩,
  ⟨3242764,3547943⟩,
  ⟨3242708,3547892⟩,
  ⟨3242651,3547842⟩,
  ⟨3242595,3547791⟩,
  ⟨3242538,3547740⟩,
  ⟨3242482,3547689⟩,
  ⟨3242425,3547639⟩,
  ⟨3242369,3547588⟩,
  ⟨3242312,3547537⟩,
  ⟨3242256,3547487⟩,
  ⟨3242199,3547436⟩,
  ⟨3242143,3547385⟩,
  ⟨3242086,3547335⟩,
  ⟨3242030,3547284⟩
]

theorem screenA101300Block10368_10400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10368 screenA101300Boundary10400 screenA101300Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10368 screenA101300Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10400_10432 : List CellEndpoint := [
  ⟨3241973,3547233⟩,
  ⟨3241917,3547183⟩,
  ⟨3241860,3547132⟩,
  ⟨3241804,3547081⟩,
  ⟨3241747,3547031⟩,
  ⟨3241691,3546980⟩,
  ⟨3241634,3546929⟩,
  ⟨3241578,3546879⟩,
  ⟨3241522,3546828⟩,
  ⟨3241465,3546778⟩,
  ⟨3241409,3546727⟩,
  ⟨3241352,3546676⟩,
  ⟨3241296,3546626⟩,
  ⟨3241239,3546575⟩,
  ⟨3241183,3546525⟩,
  ⟨3241127,3546474⟩,
  ⟨3241070,3546423⟩,
  ⟨3241014,3546373⟩,
  ⟨3240957,3546322⟩,
  ⟨3240901,3546272⟩,
  ⟨3240845,3546221⟩,
  ⟨3240788,3546170⟩,
  ⟨3240732,3546120⟩,
  ⟨3240675,3546069⟩,
  ⟨3240619,3546019⟩,
  ⟨3240563,3545968⟩,
  ⟨3240506,3545918⟩,
  ⟨3240450,3545867⟩,
  ⟨3240394,3545816⟩,
  ⟨3240337,3545766⟩,
  ⟨3240281,3545715⟩,
  ⟨3240224,3545665⟩
]

theorem screenA101300Block10400_10432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10400 screenA101300Boundary10432 screenA101300Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10400 screenA101300Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10432_10464 : List CellEndpoint := [
  ⟨3240168,3545614⟩,
  ⟨3240112,3545564⟩,
  ⟨3240055,3545513⟩,
  ⟨3239999,3545463⟩,
  ⟨3239943,3545412⟩,
  ⟨3239886,3545362⟩,
  ⟨3239830,3545311⟩,
  ⟨3239774,3545261⟩,
  ⟨3239717,3545210⟩,
  ⟨3239661,3545160⟩,
  ⟨3239605,3545109⟩,
  ⟨3239549,3545059⟩,
  ⟨3239492,3545008⟩,
  ⟨3239436,3544958⟩,
  ⟨3239380,3544907⟩,
  ⟨3239323,3544857⟩,
  ⟨3239267,3544806⟩,
  ⟨3239211,3544756⟩,
  ⟨3239155,3544706⟩,
  ⟨3239098,3544655⟩,
  ⟨3239042,3544605⟩,
  ⟨3238986,3544554⟩,
  ⟨3238929,3544504⟩,
  ⟨3238873,3544453⟩,
  ⟨3238817,3544403⟩,
  ⟨3238761,3544353⟩,
  ⟨3238704,3544302⟩,
  ⟨3238648,3544252⟩,
  ⟨3238592,3544201⟩,
  ⟨3238536,3544151⟩,
  ⟨3238480,3544100⟩,
  ⟨3238423,3544050⟩
]

theorem screenA101300Block10432_10464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10432 screenA101300Boundary10464 screenA101300Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10432 screenA101300Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10464_10496 : List CellEndpoint := [
  ⟨3238367,3544000⟩,
  ⟨3238311,3543949⟩,
  ⟨3238255,3543899⟩,
  ⟨3238198,3543849⟩,
  ⟨3238142,3543798⟩,
  ⟨3238086,3543748⟩,
  ⟨3238030,3543697⟩,
  ⟨3237974,3543647⟩,
  ⟨3237918,3543597⟩,
  ⟨3237861,3543546⟩,
  ⟨3237805,3543496⟩,
  ⟨3237749,3543446⟩,
  ⟨3237693,3543395⟩,
  ⟨3237637,3543345⟩,
  ⟨3237580,3543295⟩,
  ⟨3237524,3543244⟩,
  ⟨3237468,3543194⟩,
  ⟨3237412,3543144⟩,
  ⟨3237356,3543093⟩,
  ⟨3237300,3543043⟩,
  ⟨3237244,3542993⟩,
  ⟨3237187,3542942⟩,
  ⟨3237131,3542892⟩,
  ⟨3237075,3542842⟩,
  ⟨3237019,3542791⟩,
  ⟨3236963,3542741⟩,
  ⟨3236907,3542691⟩,
  ⟨3236851,3542641⟩,
  ⟨3236795,3542590⟩,
  ⟨3236739,3542540⟩,
  ⟨3236682,3542490⟩,
  ⟨3236626,3542440⟩
]

theorem screenA101300Block10464_10496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10464 screenA101300Boundary10496 screenA101300Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10464 screenA101300Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10496_10528 : List CellEndpoint := [
  ⟨3236570,3542389⟩,
  ⟨3236514,3542339⟩,
  ⟨3236458,3542289⟩,
  ⟨3236402,3542239⟩,
  ⟨3236346,3542188⟩,
  ⟨3236290,3542138⟩,
  ⟨3236234,3542088⟩,
  ⟨3236178,3542038⟩,
  ⟨3236122,3541987⟩,
  ⟨3236066,3541937⟩,
  ⟨3236010,3541887⟩,
  ⟨3235954,3541837⟩,
  ⟨3235898,3541786⟩,
  ⟨3235842,3541736⟩,
  ⟨3235785,3541686⟩,
  ⟨3235729,3541636⟩,
  ⟨3235673,3541586⟩,
  ⟨3235617,3541535⟩,
  ⟨3235561,3541485⟩,
  ⟨3235505,3541435⟩,
  ⟨3235449,3541385⟩,
  ⟨3235393,3541335⟩,
  ⟨3235337,3541285⟩,
  ⟨3235281,3541234⟩,
  ⟨3235225,3541184⟩,
  ⟨3235169,3541134⟩,
  ⟨3235113,3541084⟩,
  ⟨3235057,3541034⟩,
  ⟨3235001,3540984⟩,
  ⟨3234945,3540934⟩,
  ⟨3234890,3540883⟩,
  ⟨3234834,3540833⟩
]

theorem screenA101300Block10496_10528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10496 screenA101300Boundary10528 screenA101300Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10496 screenA101300Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10528_10560 : List CellEndpoint := [
  ⟨3234778,3540783⟩,
  ⟨3234722,3540733⟩,
  ⟨3234666,3540683⟩,
  ⟨3234610,3540633⟩,
  ⟨3234554,3540583⟩,
  ⟨3234498,3540533⟩,
  ⟨3234442,3540482⟩,
  ⟨3234386,3540432⟩,
  ⟨3234330,3540382⟩,
  ⟨3234274,3540332⟩,
  ⟨3234218,3540282⟩,
  ⟨3234162,3540232⟩,
  ⟨3234106,3540182⟩,
  ⟨3234050,3540132⟩,
  ⟨3233995,3540082⟩,
  ⟨3233939,3540032⟩,
  ⟨3233883,3539982⟩,
  ⟨3233827,3539932⟩,
  ⟨3233771,3539882⟩,
  ⟨3233715,3539831⟩,
  ⟨3233659,3539781⟩,
  ⟨3233603,3539731⟩,
  ⟨3233548,3539681⟩,
  ⟨3233492,3539631⟩,
  ⟨3233436,3539581⟩,
  ⟨3233380,3539531⟩,
  ⟨3233324,3539481⟩,
  ⟨3233268,3539431⟩,
  ⟨3233212,3539381⟩,
  ⟨3233157,3539331⟩,
  ⟨3233101,3539281⟩,
  ⟨3233045,3539231⟩
]

theorem screenA101300Block10528_10560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10528 screenA101300Boundary10560 screenA101300Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10528 screenA101300Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10560_10592 : List CellEndpoint := [
  ⟨3232989,3539181⟩,
  ⟨3232933,3539131⟩,
  ⟨3232877,3539081⟩,
  ⟨3232822,3539031⟩,
  ⟨3232766,3538981⟩,
  ⟨3232710,3538931⟩,
  ⟨3232654,3538881⟩,
  ⟨3232598,3538831⟩,
  ⟨3232543,3538781⟩,
  ⟨3232487,3538731⟩,
  ⟨3232431,3538681⟩,
  ⟨3232375,3538632⟩,
  ⟨3232320,3538582⟩,
  ⟨3232264,3538532⟩,
  ⟨3232208,3538482⟩,
  ⟨3232152,3538432⟩,
  ⟨3232096,3538382⟩,
  ⟨3232041,3538332⟩,
  ⟨3231985,3538282⟩,
  ⟨3231929,3538232⟩,
  ⟨3231873,3538182⟩,
  ⟨3231818,3538132⟩,
  ⟨3231762,3538082⟩,
  ⟨3231706,3538032⟩,
  ⟨3231650,3537983⟩,
  ⟨3231595,3537933⟩,
  ⟨3231539,3537883⟩,
  ⟨3231483,3537833⟩,
  ⟨3231428,3537783⟩,
  ⟨3231372,3537733⟩,
  ⟨3231316,3537683⟩,
  ⟨3231260,3537633⟩
]

theorem screenA101300Block10560_10592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10560 screenA101300Boundary10592 screenA101300Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10560 screenA101300Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10592_10624 : List CellEndpoint := [
  ⟨3231205,3537584⟩,
  ⟨3231149,3537534⟩,
  ⟨3231093,3537484⟩,
  ⟨3231038,3537434⟩,
  ⟨3230982,3537384⟩,
  ⟨3230926,3537334⟩,
  ⟨3230871,3537284⟩,
  ⟨3230815,3537235⟩,
  ⟨3230759,3537185⟩,
  ⟨3230704,3537135⟩,
  ⟨3230648,3537085⟩,
  ⟨3230592,3537035⟩,
  ⟨3230537,3536985⟩,
  ⟨3230481,3536936⟩,
  ⟨3230425,3536886⟩,
  ⟨3230370,3536836⟩,
  ⟨3230314,3536786⟩,
  ⟨3230258,3536736⟩,
  ⟨3230203,3536687⟩,
  ⟨3230147,3536637⟩,
  ⟨3230091,3536587⟩,
  ⟨3230036,3536537⟩,
  ⟨3229980,3536488⟩,
  ⟨3229925,3536438⟩,
  ⟨3229869,3536388⟩,
  ⟨3229813,3536338⟩,
  ⟨3229758,3536288⟩,
  ⟨3229702,3536239⟩,
  ⟨3229647,3536189⟩,
  ⟨3229591,3536139⟩,
  ⟨3229535,3536089⟩,
  ⟨3229480,3536040⟩
]

theorem screenA101300Block10592_10624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10592 screenA101300Boundary10624 screenA101300Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10592 screenA101300Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10624_10656 : List CellEndpoint := [
  ⟨3229424,3535990⟩,
  ⟨3229369,3535940⟩,
  ⟨3229313,3535891⟩,
  ⟨3229258,3535841⟩,
  ⟨3229202,3535791⟩,
  ⟨3229146,3535741⟩,
  ⟨3229091,3535692⟩,
  ⟨3229035,3535642⟩,
  ⟨3228980,3535592⟩,
  ⟨3228924,3535543⟩,
  ⟨3228869,3535493⟩,
  ⟨3228813,3535443⟩,
  ⟨3228758,3535394⟩,
  ⟨3228702,3535344⟩,
  ⟨3228647,3535294⟩,
  ⟨3228591,3535244⟩,
  ⟨3228536,3535195⟩,
  ⟨3228480,3535145⟩,
  ⟨3228425,3535095⟩,
  ⟨3228369,3535046⟩,
  ⟨3228314,3534996⟩,
  ⟨3228258,3534947⟩,
  ⟨3228203,3534897⟩,
  ⟨3228147,3534847⟩,
  ⟨3228092,3534798⟩,
  ⟨3228036,3534748⟩,
  ⟨3227981,3534698⟩,
  ⟨3227925,3534649⟩,
  ⟨3227870,3534599⟩,
  ⟨3227814,3534549⟩,
  ⟨3227759,3534500⟩,
  ⟨3227703,3534450⟩
]

theorem screenA101300Block10624_10656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10624 screenA101300Boundary10656 screenA101300Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10624 screenA101300Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10656_10688 : List CellEndpoint := [
  ⟨3227648,3534401⟩,
  ⟨3227592,3534351⟩,
  ⟨3227537,3534301⟩,
  ⟨3227482,3534252⟩,
  ⟨3227426,3534202⟩,
  ⟨3227371,3534153⟩,
  ⟨3227315,3534103⟩,
  ⟨3227260,3534054⟩,
  ⟨3227204,3534004⟩,
  ⟨3227149,3533954⟩,
  ⟨3227094,3533905⟩,
  ⟨3227038,3533855⟩,
  ⟨3226983,3533806⟩,
  ⟨3226927,3533756⟩,
  ⟨3226872,3533707⟩,
  ⟨3226817,3533657⟩,
  ⟨3226761,3533608⟩,
  ⟨3226706,3533558⟩,
  ⟨3226651,3533508⟩,
  ⟨3226595,3533459⟩,
  ⟨3226540,3533409⟩,
  ⟨3226484,3533360⟩,
  ⟨3226429,3533310⟩,
  ⟨3226374,3533261⟩,
  ⟨3226318,3533211⟩,
  ⟨3226263,3533162⟩,
  ⟨3226208,3533112⟩,
  ⟨3226152,3533063⟩,
  ⟨3226097,3533013⟩,
  ⟨3226042,3532964⟩,
  ⟨3225986,3532914⟩,
  ⟨3225931,3532865⟩
]

theorem screenA101300Block10656_10688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10656 screenA101300Boundary10688 screenA101300Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10656 screenA101300Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10688_10720 : List CellEndpoint := [
  ⟨3225876,3532815⟩,
  ⟨3225820,3532766⟩,
  ⟨3225765,3532717⟩,
  ⟨3225710,3532667⟩,
  ⟨3225654,3532618⟩,
  ⟨3225599,3532568⟩,
  ⟨3225544,3532519⟩,
  ⟨3225488,3532469⟩,
  ⟨3225433,3532420⟩,
  ⟨3225378,3532370⟩,
  ⟨3225323,3532321⟩,
  ⟨3225267,3532271⟩,
  ⟨3225212,3532222⟩,
  ⟨3225157,3532173⟩,
  ⟨3225102,3532123⟩,
  ⟨3225046,3532074⟩,
  ⟨3224991,3532024⟩,
  ⟨3224936,3531975⟩,
  ⟨3224881,3531926⟩,
  ⟨3224825,3531876⟩,
  ⟨3224770,3531827⟩,
  ⟨3224715,3531777⟩,
  ⟨3224660,3531728⟩,
  ⟨3224604,3531679⟩,
  ⟨3224549,3531629⟩,
  ⟨3224494,3531580⟩,
  ⟨3224439,3531531⟩,
  ⟨3224383,3531481⟩,
  ⟨3224328,3531432⟩,
  ⟨3224273,3531382⟩,
  ⟨3224218,3531333⟩,
  ⟨3224163,3531284⟩
]

theorem screenA101300Block10688_10720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10688 screenA101300Boundary10720 screenA101300Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10688 screenA101300Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10720_10752 : List CellEndpoint := [
  ⟨3224107,3531234⟩,
  ⟨3224052,3531185⟩,
  ⟨3223997,3531136⟩,
  ⟨3223942,3531086⟩,
  ⟨3223887,3531037⟩,
  ⟨3223831,3530988⟩,
  ⟨3223776,3530938⟩,
  ⟨3223721,3530889⟩,
  ⟨3223666,3530840⟩,
  ⟨3223611,3530790⟩,
  ⟨3223556,3530741⟩,
  ⟨3223500,3530692⟩,
  ⟨3223445,3530643⟩,
  ⟨3223390,3530593⟩,
  ⟨3223335,3530544⟩,
  ⟨3223280,3530495⟩,
  ⟨3223225,3530445⟩,
  ⟨3223170,3530396⟩,
  ⟨3223114,3530347⟩,
  ⟨3223059,3530298⟩,
  ⟨3223004,3530248⟩,
  ⟨3222949,3530199⟩,
  ⟨3222894,3530150⟩,
  ⟨3222839,3530100⟩,
  ⟨3222784,3530051⟩,
  ⟨3222729,3530002⟩,
  ⟨3222674,3529953⟩,
  ⟨3222618,3529903⟩,
  ⟨3222563,3529854⟩,
  ⟨3222508,3529805⟩,
  ⟨3222453,3529756⟩,
  ⟨3222398,3529707⟩
]

theorem screenA101300Block10720_10752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10720 screenA101300Boundary10752 screenA101300Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 10720 screenA101300Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows10240_10304 : List CellEndpoint := screenA101300Rows10240_10272++screenA101300Rows10272_10304
theorem screenA101300Block10240_10304 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10240 screenA101300Boundary10304 screenA101300Rows10240_10304 :=
  screenA101300Block10240_10272.append screenA101300Block10272_10304

def screenA101300Rows10304_10368 : List CellEndpoint := screenA101300Rows10304_10336++screenA101300Rows10336_10368
theorem screenA101300Block10304_10368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10304 screenA101300Boundary10368 screenA101300Rows10304_10368 :=
  screenA101300Block10304_10336.append screenA101300Block10336_10368

def screenA101300Rows10240_10368 : List CellEndpoint := screenA101300Rows10240_10304++screenA101300Rows10304_10368
theorem screenA101300Block10240_10368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10240 screenA101300Boundary10368 screenA101300Rows10240_10368 :=
  screenA101300Block10240_10304.append screenA101300Block10304_10368

def screenA101300Rows10368_10432 : List CellEndpoint := screenA101300Rows10368_10400++screenA101300Rows10400_10432
theorem screenA101300Block10368_10432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10368 screenA101300Boundary10432 screenA101300Rows10368_10432 :=
  screenA101300Block10368_10400.append screenA101300Block10400_10432

def screenA101300Rows10432_10496 : List CellEndpoint := screenA101300Rows10432_10464++screenA101300Rows10464_10496
theorem screenA101300Block10432_10496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10432 screenA101300Boundary10496 screenA101300Rows10432_10496 :=
  screenA101300Block10432_10464.append screenA101300Block10464_10496

def screenA101300Rows10368_10496 : List CellEndpoint := screenA101300Rows10368_10432++screenA101300Rows10432_10496
theorem screenA101300Block10368_10496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10368 screenA101300Boundary10496 screenA101300Rows10368_10496 :=
  screenA101300Block10368_10432.append screenA101300Block10432_10496

def screenA101300Rows10240_10496 : List CellEndpoint := screenA101300Rows10240_10368++screenA101300Rows10368_10496
theorem screenA101300Block10240_10496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10240 screenA101300Boundary10496 screenA101300Rows10240_10496 :=
  screenA101300Block10240_10368.append screenA101300Block10368_10496

def screenA101300Rows10496_10560 : List CellEndpoint := screenA101300Rows10496_10528++screenA101300Rows10528_10560
theorem screenA101300Block10496_10560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10496 screenA101300Boundary10560 screenA101300Rows10496_10560 :=
  screenA101300Block10496_10528.append screenA101300Block10528_10560

def screenA101300Rows10560_10624 : List CellEndpoint := screenA101300Rows10560_10592++screenA101300Rows10592_10624
theorem screenA101300Block10560_10624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10560 screenA101300Boundary10624 screenA101300Rows10560_10624 :=
  screenA101300Block10560_10592.append screenA101300Block10592_10624

def screenA101300Rows10496_10624 : List CellEndpoint := screenA101300Rows10496_10560++screenA101300Rows10560_10624
theorem screenA101300Block10496_10624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10496 screenA101300Boundary10624 screenA101300Rows10496_10624 :=
  screenA101300Block10496_10560.append screenA101300Block10560_10624

def screenA101300Rows10624_10688 : List CellEndpoint := screenA101300Rows10624_10656++screenA101300Rows10656_10688
theorem screenA101300Block10624_10688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10624 screenA101300Boundary10688 screenA101300Rows10624_10688 :=
  screenA101300Block10624_10656.append screenA101300Block10656_10688

def screenA101300Rows10688_10752 : List CellEndpoint := screenA101300Rows10688_10720++screenA101300Rows10720_10752
theorem screenA101300Block10688_10752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10688 screenA101300Boundary10752 screenA101300Rows10688_10752 :=
  screenA101300Block10688_10720.append screenA101300Block10720_10752

def screenA101300Rows10624_10752 : List CellEndpoint := screenA101300Rows10624_10688++screenA101300Rows10688_10752
theorem screenA101300Block10624_10752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10624 screenA101300Boundary10752 screenA101300Rows10624_10752 :=
  screenA101300Block10624_10688.append screenA101300Block10688_10752

def screenA101300Rows10496_10752 : List CellEndpoint := screenA101300Rows10496_10624++screenA101300Rows10624_10752
theorem screenA101300Block10496_10752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10496 screenA101300Boundary10752 screenA101300Rows10496_10752 :=
  screenA101300Block10496_10624.append screenA101300Block10624_10752

def screenA101300Rows10240_10752 : List CellEndpoint := screenA101300Rows10240_10496++screenA101300Rows10496_10752
theorem screenA101300Block10240_10752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary10240 screenA101300Boundary10752 screenA101300Rows10240_10752 :=
  screenA101300Block10240_10496.append screenA101300Block10496_10752

end V8.RealModel.ScreenGrid
