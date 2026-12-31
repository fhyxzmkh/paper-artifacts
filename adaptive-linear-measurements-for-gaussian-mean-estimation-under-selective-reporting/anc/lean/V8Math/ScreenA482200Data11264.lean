import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows11264_11296 : List CellEndpoint := [
  ⟨3646363,3921989⟩,
  ⟨3646317,3921946⟩,
  ⟨3646270,3921903⟩,
  ⟨3646223,3921860⟩,
  ⟨3646177,3921818⟩,
  ⟨3646130,3921775⟩,
  ⟨3646084,3921732⟩,
  ⟨3646037,3921689⟩,
  ⟨3645990,3921647⟩,
  ⟨3645944,3921604⟩,
  ⟨3645897,3921561⟩,
  ⟨3645850,3921518⟩,
  ⟨3645804,3921476⟩,
  ⟨3645757,3921433⟩,
  ⟨3645711,3921390⟩,
  ⟨3645664,3921347⟩,
  ⟨3645617,3921305⟩,
  ⟨3645571,3921262⟩,
  ⟨3645524,3921219⟩,
  ⟨3645478,3921177⟩,
  ⟨3645431,3921134⟩,
  ⟨3645384,3921091⟩,
  ⟨3645338,3921049⟩,
  ⟨3645291,3921006⟩,
  ⟨3645245,3920963⟩,
  ⟨3645198,3920920⟩,
  ⟨3645152,3920878⟩,
  ⟨3645105,3920835⟩,
  ⟨3645058,3920792⟩,
  ⟨3645012,3920750⟩,
  ⟨3644965,3920707⟩,
  ⟨3644919,3920664⟩
]

theorem screenA482200Block11264_11296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary11296 screenA482200Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11264 screenA482200Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11296_11328 : List CellEndpoint := [
  ⟨3644872,3920622⟩,
  ⟨3644826,3920579⟩,
  ⟨3644779,3920536⟩,
  ⟨3644733,3920494⟩,
  ⟨3644686,3920451⟩,
  ⟨3644640,3920408⟩,
  ⟨3644593,3920366⟩,
  ⟨3644546,3920323⟩,
  ⟨3644500,3920280⟩,
  ⟨3644453,3920238⟩,
  ⟨3644407,3920195⟩,
  ⟨3644360,3920153⟩,
  ⟨3644314,3920110⟩,
  ⟨3644267,3920067⟩,
  ⟨3644221,3920025⟩,
  ⟨3644174,3919982⟩,
  ⟨3644128,3919940⟩,
  ⟨3644081,3919897⟩,
  ⟨3644035,3919854⟩,
  ⟨3643989,3919812⟩,
  ⟨3643942,3919769⟩,
  ⟨3643896,3919726⟩,
  ⟨3643849,3919684⟩,
  ⟨3643803,3919641⟩,
  ⟨3643756,3919599⟩,
  ⟨3643710,3919556⟩,
  ⟨3643663,3919514⟩,
  ⟨3643617,3919471⟩,
  ⟨3643570,3919428⟩,
  ⟨3643524,3919386⟩,
  ⟨3643477,3919343⟩,
  ⟨3643431,3919301⟩
]

theorem screenA482200Block11296_11328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11296 screenA482200Boundary11328 screenA482200Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11296 screenA482200Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11328_11360 : List CellEndpoint := [
  ⟨3643385,3919258⟩,
  ⟨3643338,3919216⟩,
  ⟨3643292,3919173⟩,
  ⟨3643245,3919131⟩,
  ⟨3643199,3919088⟩,
  ⟨3643152,3919045⟩,
  ⟨3643106,3919003⟩,
  ⟨3643060,3918960⟩,
  ⟨3643013,3918918⟩,
  ⟨3642967,3918875⟩,
  ⟨3642920,3918833⟩,
  ⟨3642874,3918790⟩,
  ⟨3642828,3918748⟩,
  ⟨3642781,3918705⟩,
  ⟨3642735,3918663⟩,
  ⟨3642688,3918620⟩,
  ⟨3642642,3918578⟩,
  ⟨3642596,3918535⟩,
  ⟨3642549,3918493⟩,
  ⟨3642503,3918450⟩,
  ⟨3642456,3918408⟩,
  ⟨3642410,3918365⟩,
  ⟨3642364,3918323⟩,
  ⟨3642317,3918280⟩,
  ⟨3642271,3918238⟩,
  ⟨3642225,3918195⟩,
  ⟨3642178,3918153⟩,
  ⟨3642132,3918110⟩,
  ⟨3642086,3918068⟩,
  ⟨3642039,3918025⟩,
  ⟨3641993,3917983⟩,
  ⟨3641947,3917941⟩
]

theorem screenA482200Block11328_11360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11328 screenA482200Boundary11360 screenA482200Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11328 screenA482200Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11360_11392 : List CellEndpoint := [
  ⟨3641900,3917898⟩,
  ⟨3641854,3917856⟩,
  ⟨3641808,3917813⟩,
  ⟨3641761,3917771⟩,
  ⟨3641715,3917728⟩,
  ⟨3641669,3917686⟩,
  ⟨3641622,3917643⟩,
  ⟨3641576,3917601⟩,
  ⟨3641530,3917559⟩,
  ⟨3641483,3917516⟩,
  ⟨3641437,3917474⟩,
  ⟨3641391,3917431⟩,
  ⟨3641345,3917389⟩,
  ⟨3641298,3917347⟩,
  ⟨3641252,3917304⟩,
  ⟨3641206,3917262⟩,
  ⟨3641159,3917219⟩,
  ⟨3641113,3917177⟩,
  ⟨3641067,3917135⟩,
  ⟨3641021,3917092⟩,
  ⟨3640974,3917050⟩,
  ⟨3640928,3917007⟩,
  ⟨3640882,3916965⟩,
  ⟨3640835,3916923⟩,
  ⟨3640789,3916880⟩,
  ⟨3640743,3916838⟩,
  ⟨3640697,3916796⟩,
  ⟨3640650,3916753⟩,
  ⟨3640604,3916711⟩,
  ⟨3640558,3916668⟩,
  ⟨3640512,3916626⟩,
  ⟨3640465,3916584⟩
]

theorem screenA482200Block11360_11392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11360 screenA482200Boundary11392 screenA482200Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11360 screenA482200Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11392_11424 : List CellEndpoint := [
  ⟨3640419,3916541⟩,
  ⟨3640373,3916499⟩,
  ⟨3640327,3916457⟩,
  ⟨3640280,3916414⟩,
  ⟨3640234,3916372⟩,
  ⟨3640188,3916330⟩,
  ⟨3640142,3916287⟩,
  ⟨3640096,3916245⟩,
  ⟨3640049,3916203⟩,
  ⟨3640003,3916160⟩,
  ⟨3639957,3916118⟩,
  ⟨3639911,3916076⟩,
  ⟨3639865,3916033⟩,
  ⟨3639818,3915991⟩,
  ⟨3639772,3915949⟩,
  ⟨3639726,3915907⟩,
  ⟨3639680,3915864⟩,
  ⟨3639634,3915822⟩,
  ⟨3639587,3915780⟩,
  ⟨3639541,3915737⟩,
  ⟨3639495,3915695⟩,
  ⟨3639449,3915653⟩,
  ⟨3639403,3915611⟩,
  ⟨3639357,3915568⟩,
  ⟨3639310,3915526⟩,
  ⟨3639264,3915484⟩,
  ⟨3639218,3915442⟩,
  ⟨3639172,3915399⟩,
  ⟨3639126,3915357⟩,
  ⟨3639080,3915315⟩,
  ⟨3639034,3915273⟩,
  ⟨3638987,3915230⟩
]

theorem screenA482200Block11392_11424 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11392 screenA482200Boundary11424 screenA482200Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11392 screenA482200Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11424_11456 : List CellEndpoint := [
  ⟨3638941,3915188⟩,
  ⟨3638895,3915146⟩,
  ⟨3638849,3915104⟩,
  ⟨3638803,3915061⟩,
  ⟨3638757,3915019⟩,
  ⟨3638711,3914977⟩,
  ⟨3638665,3914935⟩,
  ⟨3638619,3914892⟩,
  ⟨3638572,3914850⟩,
  ⟨3638526,3914808⟩,
  ⟨3638480,3914766⟩,
  ⟨3638434,3914724⟩,
  ⟨3638388,3914681⟩,
  ⟨3638342,3914639⟩,
  ⟨3638296,3914597⟩,
  ⟨3638250,3914555⟩,
  ⟨3638204,3914513⟩,
  ⟨3638158,3914470⟩,
  ⟨3638112,3914428⟩,
  ⟨3638066,3914386⟩,
  ⟨3638019,3914344⟩,
  ⟨3637973,3914302⟩,
  ⟨3637927,3914260⟩,
  ⟨3637881,3914217⟩,
  ⟨3637835,3914175⟩,
  ⟨3637789,3914133⟩,
  ⟨3637743,3914091⟩,
  ⟨3637697,3914049⟩,
  ⟨3637651,3914007⟩,
  ⟨3637605,3913965⟩,
  ⟨3637559,3913922⟩,
  ⟨3637513,3913880⟩
]

theorem screenA482200Block11424_11456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11424 screenA482200Boundary11456 screenA482200Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11424 screenA482200Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11456_11488 : List CellEndpoint := [
  ⟨3637467,3913838⟩,
  ⟨3637421,3913796⟩,
  ⟨3637375,3913754⟩,
  ⟨3637329,3913712⟩,
  ⟨3637283,3913670⟩,
  ⟨3637237,3913627⟩,
  ⟨3637191,3913585⟩,
  ⟨3637145,3913543⟩,
  ⟨3637099,3913501⟩,
  ⟨3637053,3913459⟩,
  ⟨3637007,3913417⟩,
  ⟨3636961,3913375⟩,
  ⟨3636915,3913333⟩,
  ⟨3636869,3913291⟩,
  ⟨3636823,3913249⟩,
  ⟨3636777,3913206⟩,
  ⟨3636731,3913164⟩,
  ⟨3636685,3913122⟩,
  ⟨3636639,3913080⟩,
  ⟨3636593,3913038⟩,
  ⟨3636547,3912996⟩,
  ⟨3636501,3912954⟩,
  ⟨3636455,3912912⟩,
  ⟨3636409,3912870⟩,
  ⟨3636363,3912828⟩,
  ⟨3636317,3912786⟩,
  ⟨3636271,3912744⟩,
  ⟨3636225,3912702⟩,
  ⟨3636179,3912660⟩,
  ⟨3636134,3912618⟩,
  ⟨3636088,3912576⟩,
  ⟨3636042,3912534⟩
]

theorem screenA482200Block11456_11488 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11456 screenA482200Boundary11488 screenA482200Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11456 screenA482200Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11488_11520 : List CellEndpoint := [
  ⟨3635996,3912492⟩,
  ⟨3635950,3912449⟩,
  ⟨3635904,3912407⟩,
  ⟨3635858,3912365⟩,
  ⟨3635812,3912323⟩,
  ⟨3635766,3912281⟩,
  ⟨3635720,3912239⟩,
  ⟨3635674,3912197⟩,
  ⟨3635629,3912155⟩,
  ⟨3635583,3912113⟩,
  ⟨3635537,3912071⟩,
  ⟨3635491,3912029⟩,
  ⟨3635445,3911987⟩,
  ⟨3635399,3911945⟩,
  ⟨3635353,3911903⟩,
  ⟨3635307,3911861⟩,
  ⟨3635261,3911819⟩,
  ⟨3635216,3911778⟩,
  ⟨3635170,3911736⟩,
  ⟨3635124,3911694⟩,
  ⟨3635078,3911652⟩,
  ⟨3635032,3911610⟩,
  ⟨3634986,3911568⟩,
  ⟨3634940,3911526⟩,
  ⟨3634895,3911484⟩,
  ⟨3634849,3911442⟩,
  ⟨3634803,3911400⟩,
  ⟨3634757,3911358⟩,
  ⟨3634711,3911316⟩,
  ⟨3634665,3911274⟩,
  ⟨3634620,3911232⟩,
  ⟨3634574,3911190⟩
]

theorem screenA482200Block11488_11520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11488 screenA482200Boundary11520 screenA482200Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11488 screenA482200Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11520_11552 : List CellEndpoint := [
  ⟨3634528,3911148⟩,
  ⟨3634482,3911106⟩,
  ⟨3634436,3911064⟩,
  ⟨3634390,3911022⟩,
  ⟨3634345,3910981⟩,
  ⟨3634299,3910939⟩,
  ⟨3634253,3910897⟩,
  ⟨3634207,3910855⟩,
  ⟨3634161,3910813⟩,
  ⟨3634116,3910771⟩,
  ⟨3634070,3910729⟩,
  ⟨3634024,3910687⟩,
  ⟨3633978,3910645⟩,
  ⟨3633932,3910604⟩,
  ⟨3633887,3910562⟩,
  ⟨3633841,3910520⟩,
  ⟨3633795,3910478⟩,
  ⟨3633749,3910436⟩,
  ⟨3633704,3910394⟩,
  ⟨3633658,3910352⟩,
  ⟨3633612,3910310⟩,
  ⟨3633566,3910269⟩,
  ⟨3633521,3910227⟩,
  ⟨3633475,3910185⟩,
  ⟨3633429,3910143⟩,
  ⟨3633383,3910101⟩,
  ⟨3633338,3910059⟩,
  ⟨3633292,3910017⟩,
  ⟨3633246,3909976⟩,
  ⟨3633200,3909934⟩,
  ⟨3633155,3909892⟩,
  ⟨3633109,3909850⟩
]

theorem screenA482200Block11520_11552 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11520 screenA482200Boundary11552 screenA482200Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11520 screenA482200Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11552_11584 : List CellEndpoint := [
  ⟨3633063,3909808⟩,
  ⟨3633018,3909766⟩,
  ⟨3632972,3909725⟩,
  ⟨3632926,3909683⟩,
  ⟨3632880,3909641⟩,
  ⟨3632835,3909599⟩,
  ⟨3632789,3909557⟩,
  ⟨3632743,3909516⟩,
  ⟨3632698,3909474⟩,
  ⟨3632652,3909432⟩,
  ⟨3632606,3909390⟩,
  ⟨3632561,3909348⟩,
  ⟨3632515,3909307⟩,
  ⟨3632469,3909265⟩,
  ⟨3632424,3909223⟩,
  ⟨3632378,3909181⟩,
  ⟨3632332,3909140⟩,
  ⟨3632287,3909098⟩,
  ⟨3632241,3909056⟩,
  ⟨3632195,3909014⟩,
  ⟨3632150,3908973⟩,
  ⟨3632104,3908931⟩,
  ⟨3632058,3908889⟩,
  ⟨3632013,3908847⟩,
  ⟨3631967,3908806⟩,
  ⟨3631921,3908764⟩,
  ⟨3631876,3908722⟩,
  ⟨3631830,3908680⟩,
  ⟨3631784,3908639⟩,
  ⟨3631739,3908597⟩,
  ⟨3631693,3908555⟩,
  ⟨3631648,3908513⟩
]

theorem screenA482200Block11552_11584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11552 screenA482200Boundary11584 screenA482200Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11552 screenA482200Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11584_11616 : List CellEndpoint := [
  ⟨3631602,3908472⟩,
  ⟨3631556,3908430⟩,
  ⟨3631511,3908388⟩,
  ⟨3631465,3908347⟩,
  ⟨3631419,3908305⟩,
  ⟨3631374,3908263⟩,
  ⟨3631328,3908221⟩,
  ⟨3631283,3908180⟩,
  ⟨3631237,3908138⟩,
  ⟨3631191,3908096⟩,
  ⟨3631146,3908055⟩,
  ⟨3631100,3908013⟩,
  ⟨3631055,3907971⟩,
  ⟨3631009,3907930⟩,
  ⟨3630963,3907888⟩,
  ⟨3630918,3907846⟩,
  ⟨3630872,3907805⟩,
  ⟨3630827,3907763⟩,
  ⟨3630781,3907721⟩,
  ⟨3630736,3907680⟩,
  ⟨3630690,3907638⟩,
  ⟨3630644,3907596⟩,
  ⟨3630599,3907555⟩,
  ⟨3630553,3907513⟩,
  ⟨3630508,3907471⟩,
  ⟨3630462,3907430⟩,
  ⟨3630417,3907388⟩,
  ⟨3630371,3907346⟩,
  ⟨3630326,3907305⟩,
  ⟨3630280,3907263⟩,
  ⟨3630235,3907222⟩,
  ⟨3630189,3907180⟩
]

theorem screenA482200Block11584_11616 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11584 screenA482200Boundary11616 screenA482200Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11584 screenA482200Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11616_11648 : List CellEndpoint := [
  ⟨3630144,3907138⟩,
  ⟨3630098,3907097⟩,
  ⟨3630053,3907055⟩,
  ⟨3630007,3907013⟩,
  ⟨3629962,3906972⟩,
  ⟨3629916,3906930⟩,
  ⟨3629870,3906889⟩,
  ⟨3629825,3906847⟩,
  ⟨3629779,3906805⟩,
  ⟨3629734,3906764⟩,
  ⟨3629689,3906722⟩,
  ⟨3629643,3906681⟩,
  ⟨3629598,3906639⟩,
  ⟨3629552,3906598⟩,
  ⟨3629507,3906556⟩,
  ⟨3629461,3906514⟩,
  ⟨3629416,3906473⟩,
  ⟨3629370,3906431⟩,
  ⟨3629325,3906390⟩,
  ⟨3629279,3906348⟩,
  ⟨3629234,3906307⟩,
  ⟨3629188,3906265⟩,
  ⟨3629143,3906223⟩,
  ⟨3629097,3906182⟩,
  ⟨3629052,3906140⟩,
  ⟨3629007,3906099⟩,
  ⟨3628961,3906057⟩,
  ⟨3628916,3906016⟩,
  ⟨3628870,3905974⟩,
  ⟨3628825,3905933⟩,
  ⟨3628779,3905891⟩,
  ⟨3628734,3905850⟩
]

theorem screenA482200Block11616_11648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11616 screenA482200Boundary11648 screenA482200Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11616 screenA482200Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11648_11680 : List CellEndpoint := [
  ⟨3628689,3905808⟩,
  ⟨3628643,3905767⟩,
  ⟨3628598,3905725⟩,
  ⟨3628552,3905684⟩,
  ⟨3628507,3905642⟩,
  ⟨3628462,3905601⟩,
  ⟨3628416,3905559⟩,
  ⟨3628371,3905518⟩,
  ⟨3628325,3905476⟩,
  ⟨3628280,3905435⟩,
  ⟨3628235,3905393⟩,
  ⟨3628189,3905352⟩,
  ⟨3628144,3905310⟩,
  ⟨3628098,3905269⟩,
  ⟨3628053,3905227⟩,
  ⟨3628008,3905186⟩,
  ⟨3627962,3905144⟩,
  ⟨3627917,3905103⟩,
  ⟨3627872,3905061⟩,
  ⟨3627826,3905020⟩,
  ⟨3627781,3904978⟩,
  ⟨3627735,3904937⟩,
  ⟨3627690,3904896⟩,
  ⟨3627645,3904854⟩,
  ⟨3627599,3904813⟩,
  ⟨3627554,3904771⟩,
  ⟨3627509,3904730⟩,
  ⟨3627463,3904688⟩,
  ⟨3627418,3904647⟩,
  ⟨3627373,3904606⟩,
  ⟨3627327,3904564⟩,
  ⟨3627282,3904523⟩
]

theorem screenA482200Block11648_11680 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11648 screenA482200Boundary11680 screenA482200Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11648 screenA482200Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11680_11712 : List CellEndpoint := [
  ⟨3627237,3904481⟩,
  ⟨3627191,3904440⟩,
  ⟨3627146,3904398⟩,
  ⟨3627101,3904357⟩,
  ⟨3627056,3904316⟩,
  ⟨3627010,3904274⟩,
  ⟨3626965,3904233⟩,
  ⟨3626920,3904191⟩,
  ⟨3626874,3904150⟩,
  ⟨3626829,3904109⟩,
  ⟨3626784,3904067⟩,
  ⟨3626738,3904026⟩,
  ⟨3626693,3903985⟩,
  ⟨3626648,3903943⟩,
  ⟨3626603,3903902⟩,
  ⟨3626557,3903860⟩,
  ⟨3626512,3903819⟩,
  ⟨3626467,3903778⟩,
  ⟨3626422,3903736⟩,
  ⟨3626376,3903695⟩,
  ⟨3626331,3903654⟩,
  ⟨3626286,3903612⟩,
  ⟨3626241,3903571⟩,
  ⟨3626195,3903530⟩,
  ⟨3626150,3903488⟩,
  ⟨3626105,3903447⟩,
  ⟨3626060,3903406⟩,
  ⟨3626014,3903364⟩,
  ⟨3625969,3903323⟩,
  ⟨3625924,3903282⟩,
  ⟨3625879,3903240⟩,
  ⟨3625833,3903199⟩
]

theorem screenA482200Block11680_11712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11680 screenA482200Boundary11712 screenA482200Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11680 screenA482200Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11712_11744 : List CellEndpoint := [
  ⟨3625788,3903158⟩,
  ⟨3625743,3903116⟩,
  ⟨3625698,3903075⟩,
  ⟨3625653,3903034⟩,
  ⟨3625607,3902992⟩,
  ⟨3625562,3902951⟩,
  ⟨3625517,3902910⟩,
  ⟨3625472,3902869⟩,
  ⟨3625426,3902827⟩,
  ⟨3625381,3902786⟩,
  ⟨3625336,3902745⟩,
  ⟨3625291,3902703⟩,
  ⟨3625246,3902662⟩,
  ⟨3625200,3902621⟩,
  ⟨3625155,3902580⟩,
  ⟨3625110,3902538⟩,
  ⟨3625065,3902497⟩,
  ⟨3625020,3902456⟩,
  ⟨3624975,3902414⟩,
  ⟨3624929,3902373⟩,
  ⟨3624884,3902332⟩,
  ⟨3624839,3902291⟩,
  ⟨3624794,3902249⟩,
  ⟨3624749,3902208⟩,
  ⟨3624704,3902167⟩,
  ⟨3624658,3902126⟩,
  ⟨3624613,3902085⟩,
  ⟨3624568,3902043⟩,
  ⟨3624523,3902002⟩,
  ⟨3624478,3901961⟩,
  ⟨3624433,3901920⟩,
  ⟨3624388,3901878⟩
]

theorem screenA482200Block11712_11744 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11712 screenA482200Boundary11744 screenA482200Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11712 screenA482200Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11744_11776 : List CellEndpoint := [
  ⟨3624342,3901837⟩,
  ⟨3624297,3901796⟩,
  ⟨3624252,3901755⟩,
  ⟨3624207,3901714⟩,
  ⟨3624162,3901672⟩,
  ⟨3624117,3901631⟩,
  ⟨3624072,3901590⟩,
  ⟨3624027,3901549⟩,
  ⟨3623982,3901508⟩,
  ⟨3623936,3901466⟩,
  ⟨3623891,3901425⟩,
  ⟨3623846,3901384⟩,
  ⟨3623801,3901343⟩,
  ⟨3623756,3901302⟩,
  ⟨3623711,3901261⟩,
  ⟨3623666,3901219⟩,
  ⟨3623621,3901178⟩,
  ⟨3623576,3901137⟩,
  ⟨3623531,3901096⟩,
  ⟨3623486,3901055⟩,
  ⟨3623441,3901014⟩,
  ⟨3623396,3900972⟩,
  ⟨3623350,3900931⟩,
  ⟨3623305,3900890⟩,
  ⟨3623260,3900849⟩,
  ⟨3623215,3900808⟩,
  ⟨3623170,3900767⟩,
  ⟨3623125,3900726⟩,
  ⟨3623080,3900684⟩,
  ⟨3623035,3900643⟩,
  ⟨3622990,3900602⟩,
  ⟨3622945,3900561⟩
]

theorem screenA482200Block11744_11776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11744 screenA482200Boundary11776 screenA482200Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 11744 screenA482200Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows11264_11328 : List CellEndpoint := screenA482200Rows11264_11296++screenA482200Rows11296_11328
theorem screenA482200Block11264_11328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary11328 screenA482200Rows11264_11328 :=
  screenA482200Block11264_11296.append screenA482200Block11296_11328

def screenA482200Rows11328_11392 : List CellEndpoint := screenA482200Rows11328_11360++screenA482200Rows11360_11392
theorem screenA482200Block11328_11392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11328 screenA482200Boundary11392 screenA482200Rows11328_11392 :=
  screenA482200Block11328_11360.append screenA482200Block11360_11392

def screenA482200Rows11264_11392 : List CellEndpoint := screenA482200Rows11264_11328++screenA482200Rows11328_11392
theorem screenA482200Block11264_11392 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary11392 screenA482200Rows11264_11392 :=
  screenA482200Block11264_11328.append screenA482200Block11328_11392

def screenA482200Rows11392_11456 : List CellEndpoint := screenA482200Rows11392_11424++screenA482200Rows11424_11456
theorem screenA482200Block11392_11456 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11392 screenA482200Boundary11456 screenA482200Rows11392_11456 :=
  screenA482200Block11392_11424.append screenA482200Block11424_11456

def screenA482200Rows11456_11520 : List CellEndpoint := screenA482200Rows11456_11488++screenA482200Rows11488_11520
theorem screenA482200Block11456_11520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11456 screenA482200Boundary11520 screenA482200Rows11456_11520 :=
  screenA482200Block11456_11488.append screenA482200Block11488_11520

def screenA482200Rows11392_11520 : List CellEndpoint := screenA482200Rows11392_11456++screenA482200Rows11456_11520
theorem screenA482200Block11392_11520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11392 screenA482200Boundary11520 screenA482200Rows11392_11520 :=
  screenA482200Block11392_11456.append screenA482200Block11456_11520

def screenA482200Rows11264_11520 : List CellEndpoint := screenA482200Rows11264_11392++screenA482200Rows11392_11520
theorem screenA482200Block11264_11520 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary11520 screenA482200Rows11264_11520 :=
  screenA482200Block11264_11392.append screenA482200Block11392_11520

def screenA482200Rows11520_11584 : List CellEndpoint := screenA482200Rows11520_11552++screenA482200Rows11552_11584
theorem screenA482200Block11520_11584 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11520 screenA482200Boundary11584 screenA482200Rows11520_11584 :=
  screenA482200Block11520_11552.append screenA482200Block11552_11584

def screenA482200Rows11584_11648 : List CellEndpoint := screenA482200Rows11584_11616++screenA482200Rows11616_11648
theorem screenA482200Block11584_11648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11584 screenA482200Boundary11648 screenA482200Rows11584_11648 :=
  screenA482200Block11584_11616.append screenA482200Block11616_11648

def screenA482200Rows11520_11648 : List CellEndpoint := screenA482200Rows11520_11584++screenA482200Rows11584_11648
theorem screenA482200Block11520_11648 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11520 screenA482200Boundary11648 screenA482200Rows11520_11648 :=
  screenA482200Block11520_11584.append screenA482200Block11584_11648

def screenA482200Rows11648_11712 : List CellEndpoint := screenA482200Rows11648_11680++screenA482200Rows11680_11712
theorem screenA482200Block11648_11712 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11648 screenA482200Boundary11712 screenA482200Rows11648_11712 :=
  screenA482200Block11648_11680.append screenA482200Block11680_11712

def screenA482200Rows11712_11776 : List CellEndpoint := screenA482200Rows11712_11744++screenA482200Rows11744_11776
theorem screenA482200Block11712_11776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11712 screenA482200Boundary11776 screenA482200Rows11712_11776 :=
  screenA482200Block11712_11744.append screenA482200Block11744_11776

def screenA482200Rows11648_11776 : List CellEndpoint := screenA482200Rows11648_11712++screenA482200Rows11712_11776
theorem screenA482200Block11648_11776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11648 screenA482200Boundary11776 screenA482200Rows11648_11776 :=
  screenA482200Block11648_11712.append screenA482200Block11712_11776

def screenA482200Rows11520_11776 : List CellEndpoint := screenA482200Rows11520_11648++screenA482200Rows11648_11776
theorem screenA482200Block11520_11776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11520 screenA482200Boundary11776 screenA482200Rows11520_11776 :=
  screenA482200Block11520_11648.append screenA482200Block11648_11776

def screenA482200Rows11264_11776 : List CellEndpoint := screenA482200Rows11264_11520++screenA482200Rows11520_11776
theorem screenA482200Block11264_11776 : GridCertificateBlock screenA482200Parameters screenA482200Boundary11264 screenA482200Boundary11776 screenA482200Rows11264_11776 :=
  screenA482200Block11264_11520.append screenA482200Block11520_11776

end V8.RealModel.ScreenGrid
