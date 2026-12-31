import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows12288_12320 : List CellEndpoint := [
  ⟨3600233,3879865⟩,
  ⟨3600190,3879826⟩,
  ⟨3600146,3879786⟩,
  ⟨3600103,3879746⟩,
  ⟨3600059,3879707⟩,
  ⟨3600016,3879667⟩,
  ⟨3599972,3879628⟩,
  ⟨3599929,3879588⟩,
  ⟨3599885,3879548⟩,
  ⟨3599842,3879509⟩,
  ⟨3599798,3879469⟩,
  ⟨3599755,3879430⟩,
  ⟨3599711,3879390⟩,
  ⟨3599668,3879351⟩,
  ⟨3599624,3879311⟩,
  ⟨3599581,3879272⟩,
  ⟨3599537,3879232⟩,
  ⟨3599494,3879193⟩,
  ⟨3599450,3879153⟩,
  ⟨3599407,3879113⟩,
  ⟨3599363,3879074⟩,
  ⟨3599320,3879034⟩,
  ⟨3599276,3878995⟩,
  ⟨3599233,3878955⟩,
  ⟨3599189,3878916⟩,
  ⟨3599146,3878876⟩,
  ⟨3599102,3878837⟩,
  ⟨3599059,3878797⟩,
  ⟨3599016,3878758⟩,
  ⟨3598972,3878718⟩,
  ⟨3598929,3878679⟩,
  ⟨3598885,3878639⟩
]

theorem screenA482200Block12288_12320 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary12320 screenA482200Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12288 screenA482200Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12320_12352 : List CellEndpoint := [
  ⟨3598842,3878600⟩,
  ⟨3598798,3878560⟩,
  ⟨3598755,3878521⟩,
  ⟨3598711,3878481⟩,
  ⟨3598668,3878442⟩,
  ⟨3598625,3878402⟩,
  ⟨3598581,3878363⟩,
  ⟨3598538,3878323⟩,
  ⟨3598494,3878284⟩,
  ⟨3598451,3878244⟩,
  ⟨3598407,3878205⟩,
  ⟨3598364,3878165⟩,
  ⟨3598321,3878126⟩,
  ⟨3598277,3878086⟩,
  ⟨3598234,3878047⟩,
  ⟨3598190,3878008⟩,
  ⟨3598147,3877968⟩,
  ⟨3598104,3877929⟩,
  ⟨3598060,3877889⟩,
  ⟨3598017,3877850⟩,
  ⟨3597973,3877810⟩,
  ⟨3597930,3877771⟩,
  ⟨3597887,3877731⟩,
  ⟨3597843,3877692⟩,
  ⟨3597800,3877653⟩,
  ⟨3597757,3877613⟩,
  ⟨3597713,3877574⟩,
  ⟨3597670,3877534⟩,
  ⟨3597626,3877495⟩,
  ⟨3597583,3877455⟩,
  ⟨3597540,3877416⟩,
  ⟨3597496,3877377⟩
]

theorem screenA482200Block12320_12352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12320 screenA482200Boundary12352 screenA482200Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12320 screenA482200Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12352_12384 : List CellEndpoint := [
  ⟨3597453,3877337⟩,
  ⟨3597410,3877298⟩,
  ⟨3597366,3877258⟩,
  ⟨3597323,3877219⟩,
  ⟨3597280,3877180⟩,
  ⟨3597236,3877140⟩,
  ⟨3597193,3877101⟩,
  ⟨3597150,3877061⟩,
  ⟨3597106,3877022⟩,
  ⟨3597063,3876983⟩,
  ⟨3597020,3876943⟩,
  ⟨3596976,3876904⟩,
  ⟨3596933,3876865⟩,
  ⟨3596890,3876825⟩,
  ⟨3596846,3876786⟩,
  ⟨3596803,3876746⟩,
  ⟨3596760,3876707⟩,
  ⟨3596716,3876668⟩,
  ⟨3596673,3876628⟩,
  ⟨3596630,3876589⟩,
  ⟨3596586,3876550⟩,
  ⟨3596543,3876510⟩,
  ⟨3596500,3876471⟩,
  ⟨3596457,3876432⟩,
  ⟨3596413,3876392⟩,
  ⟨3596370,3876353⟩,
  ⟨3596327,3876314⟩,
  ⟨3596283,3876274⟩,
  ⟨3596240,3876235⟩,
  ⟨3596197,3876196⟩,
  ⟨3596154,3876156⟩,
  ⟨3596110,3876117⟩
]

theorem screenA482200Block12352_12384 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12352 screenA482200Boundary12384 screenA482200Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12352 screenA482200Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12384_12416 : List CellEndpoint := [
  ⟨3596067,3876078⟩,
  ⟨3596024,3876038⟩,
  ⟨3595980,3875999⟩,
  ⟨3595937,3875960⟩,
  ⟨3595894,3875920⟩,
  ⟨3595851,3875881⟩,
  ⟨3595807,3875842⟩,
  ⟨3595764,3875802⟩,
  ⟨3595721,3875763⟩,
  ⟨3595678,3875724⟩,
  ⟨3595634,3875685⟩,
  ⟨3595591,3875645⟩,
  ⟨3595548,3875606⟩,
  ⟨3595505,3875567⟩,
  ⟨3595461,3875527⟩,
  ⟨3595418,3875488⟩,
  ⟨3595375,3875449⟩,
  ⟨3595332,3875410⟩,
  ⟨3595289,3875370⟩,
  ⟨3595245,3875331⟩,
  ⟨3595202,3875292⟩,
  ⟨3595159,3875253⟩,
  ⟨3595116,3875213⟩,
  ⟨3595072,3875174⟩,
  ⟨3595029,3875135⟩,
  ⟨3594986,3875096⟩,
  ⟨3594943,3875056⟩,
  ⟨3594900,3875017⟩,
  ⟨3594856,3874978⟩,
  ⟨3594813,3874939⟩,
  ⟨3594770,3874899⟩,
  ⟨3594727,3874860⟩
]

theorem screenA482200Block12384_12416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12384 screenA482200Boundary12416 screenA482200Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12384 screenA482200Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12416_12448 : List CellEndpoint := [
  ⟨3594684,3874821⟩,
  ⟨3594640,3874782⟩,
  ⟨3594597,3874742⟩,
  ⟨3594554,3874703⟩,
  ⟨3594511,3874664⟩,
  ⟨3594468,3874625⟩,
  ⟨3594425,3874586⟩,
  ⟨3594381,3874546⟩,
  ⟨3594338,3874507⟩,
  ⟨3594295,3874468⟩,
  ⟨3594252,3874429⟩,
  ⟨3594209,3874390⟩,
  ⟨3594166,3874350⟩,
  ⟨3594123,3874311⟩,
  ⟨3594079,3874272⟩,
  ⟨3594036,3874233⟩,
  ⟨3593993,3874194⟩,
  ⟨3593950,3874154⟩,
  ⟨3593907,3874115⟩,
  ⟨3593864,3874076⟩,
  ⟨3593821,3874037⟩,
  ⟨3593777,3873998⟩,
  ⟨3593734,3873959⟩,
  ⟨3593691,3873919⟩,
  ⟨3593648,3873880⟩,
  ⟨3593605,3873841⟩,
  ⟨3593562,3873802⟩,
  ⟨3593519,3873763⟩,
  ⟨3593476,3873724⟩,
  ⟨3593433,3873685⟩,
  ⟨3593389,3873645⟩,
  ⟨3593346,3873606⟩
]

theorem screenA482200Block12416_12448 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12416 screenA482200Boundary12448 screenA482200Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12416 screenA482200Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12448_12480 : List CellEndpoint := [
  ⟨3593303,3873567⟩,
  ⟨3593260,3873528⟩,
  ⟨3593217,3873489⟩,
  ⟨3593174,3873450⟩,
  ⟨3593131,3873411⟩,
  ⟨3593088,3873371⟩,
  ⟨3593045,3873332⟩,
  ⟨3593002,3873293⟩,
  ⟨3592959,3873254⟩,
  ⟨3592916,3873215⟩,
  ⟨3592873,3873176⟩,
  ⟨3592829,3873137⟩,
  ⟨3592786,3873098⟩,
  ⟨3592743,3873059⟩,
  ⟨3592700,3873019⟩,
  ⟨3592657,3872980⟩,
  ⟨3592614,3872941⟩,
  ⟨3592571,3872902⟩,
  ⟨3592528,3872863⟩,
  ⟨3592485,3872824⟩,
  ⟨3592442,3872785⟩,
  ⟨3592399,3872746⟩,
  ⟨3592356,3872707⟩,
  ⟨3592313,3872668⟩,
  ⟨3592270,3872629⟩,
  ⟨3592227,3872590⟩,
  ⟨3592184,3872550⟩,
  ⟨3592141,3872511⟩,
  ⟨3592098,3872472⟩,
  ⟨3592055,3872433⟩,
  ⟨3592012,3872394⟩,
  ⟨3591969,3872355⟩
]

theorem screenA482200Block12448_12480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12448 screenA482200Boundary12480 screenA482200Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12448 screenA482200Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12480_12512 : List CellEndpoint := [
  ⟨3591926,3872316⟩,
  ⟨3591883,3872277⟩,
  ⟨3591840,3872238⟩,
  ⟨3591797,3872199⟩,
  ⟨3591754,3872160⟩,
  ⟨3591711,3872121⟩,
  ⟨3591668,3872082⟩,
  ⟨3591625,3872043⟩,
  ⟨3591582,3872004⟩,
  ⟨3591539,3871965⟩,
  ⟨3591496,3871926⟩,
  ⟨3591453,3871887⟩,
  ⟨3591410,3871848⟩,
  ⟨3591367,3871809⟩,
  ⟨3591324,3871770⟩,
  ⟨3591281,3871731⟩,
  ⟨3591238,3871692⟩,
  ⟨3591195,3871653⟩,
  ⟨3591152,3871614⟩,
  ⟨3591109,3871575⟩,
  ⟨3591066,3871536⟩,
  ⟨3591023,3871497⟩,
  ⟨3590980,3871458⟩,
  ⟨3590937,3871419⟩,
  ⟨3590894,3871380⟩,
  ⟨3590852,3871341⟩,
  ⟨3590809,3871302⟩,
  ⟨3590766,3871263⟩,
  ⟨3590723,3871224⟩,
  ⟨3590680,3871185⟩,
  ⟨3590637,3871146⟩,
  ⟨3590594,3871107⟩
]

theorem screenA482200Block12480_12512 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12480 screenA482200Boundary12512 screenA482200Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12480 screenA482200Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12512_12544 : List CellEndpoint := [
  ⟨3590551,3871068⟩,
  ⟨3590508,3871029⟩,
  ⟨3590465,3870990⟩,
  ⟨3590422,3870951⟩,
  ⟨3590379,3870912⟩,
  ⟨3590336,3870873⟩,
  ⟨3590293,3870834⟩,
  ⟨3590251,3870795⟩,
  ⟨3590208,3870756⟩,
  ⟨3590165,3870717⟩,
  ⟨3590122,3870679⟩,
  ⟨3590079,3870640⟩,
  ⟨3590036,3870601⟩,
  ⟨3589993,3870562⟩,
  ⟨3589950,3870523⟩,
  ⟨3589907,3870484⟩,
  ⟨3589865,3870445⟩,
  ⟨3589822,3870406⟩,
  ⟨3589779,3870367⟩,
  ⟨3589736,3870328⟩,
  ⟨3589693,3870289⟩,
  ⟨3589650,3870250⟩,
  ⟨3589607,3870212⟩,
  ⟨3589564,3870173⟩,
  ⟨3589522,3870134⟩,
  ⟨3589479,3870095⟩,
  ⟨3589436,3870056⟩,
  ⟨3589393,3870017⟩,
  ⟨3589350,3869978⟩,
  ⟨3589307,3869939⟩,
  ⟨3589265,3869900⟩,
  ⟨3589222,3869862⟩
]

theorem screenA482200Block12512_12544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12512 screenA482200Boundary12544 screenA482200Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12512 screenA482200Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12544_12576 : List CellEndpoint := [
  ⟨3589179,3869823⟩,
  ⟨3589136,3869784⟩,
  ⟨3589093,3869745⟩,
  ⟨3589050,3869706⟩,
  ⟨3589008,3869667⟩,
  ⟨3588965,3869628⟩,
  ⟨3588922,3869590⟩,
  ⟨3588879,3869551⟩,
  ⟨3588836,3869512⟩,
  ⟨3588794,3869473⟩,
  ⟨3588751,3869434⟩,
  ⟨3588708,3869395⟩,
  ⟨3588665,3869356⟩,
  ⟨3588622,3869318⟩,
  ⟨3588579,3869279⟩,
  ⟨3588537,3869240⟩,
  ⟨3588494,3869201⟩,
  ⟨3588451,3869162⟩,
  ⟨3588408,3869123⟩,
  ⟨3588366,3869085⟩,
  ⟨3588323,3869046⟩,
  ⟨3588280,3869007⟩,
  ⟨3588237,3868968⟩,
  ⟨3588194,3868929⟩,
  ⟨3588152,3868891⟩,
  ⟨3588109,3868852⟩,
  ⟨3588066,3868813⟩,
  ⟨3588023,3868774⟩,
  ⟨3587981,3868735⟩,
  ⟨3587938,3868697⟩,
  ⟨3587895,3868658⟩,
  ⟨3587852,3868619⟩
]

theorem screenA482200Block12544_12576 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12544 screenA482200Boundary12576 screenA482200Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12544 screenA482200Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12576_12608 : List CellEndpoint := [
  ⟨3587810,3868580⟩,
  ⟨3587767,3868541⟩,
  ⟨3587724,3868503⟩,
  ⟨3587681,3868464⟩,
  ⟨3587639,3868425⟩,
  ⟨3587596,3868386⟩,
  ⟨3587553,3868348⟩,
  ⟨3587510,3868309⟩,
  ⟨3587468,3868270⟩,
  ⟨3587425,3868231⟩,
  ⟨3587382,3868192⟩,
  ⟨3587340,3868154⟩,
  ⟨3587297,3868115⟩,
  ⟨3587254,3868076⟩,
  ⟨3587211,3868037⟩,
  ⟨3587169,3867999⟩,
  ⟨3587126,3867960⟩,
  ⟨3587083,3867921⟩,
  ⟨3587041,3867883⟩,
  ⟨3586998,3867844⟩,
  ⟨3586955,3867805⟩,
  ⟨3586912,3867766⟩,
  ⟨3586870,3867728⟩,
  ⟨3586827,3867689⟩,
  ⟨3586784,3867650⟩,
  ⟨3586742,3867611⟩,
  ⟨3586699,3867573⟩,
  ⟨3586656,3867534⟩,
  ⟨3586614,3867495⟩,
  ⟨3586571,3867457⟩,
  ⟨3586528,3867418⟩,
  ⟨3586486,3867379⟩
]

theorem screenA482200Block12576_12608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12576 screenA482200Boundary12608 screenA482200Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12576 screenA482200Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12608_12640 : List CellEndpoint := [
  ⟨3586443,3867341⟩,
  ⟨3586400,3867302⟩,
  ⟨3586358,3867263⟩,
  ⟨3586315,3867224⟩,
  ⟨3586272,3867186⟩,
  ⟨3586230,3867147⟩,
  ⟨3586187,3867108⟩,
  ⟨3586144,3867070⟩,
  ⟨3586102,3867031⟩,
  ⟨3586059,3866992⟩,
  ⟨3586017,3866954⟩,
  ⟨3585974,3866915⟩,
  ⟨3585931,3866876⟩,
  ⟨3585889,3866838⟩,
  ⟨3585846,3866799⟩,
  ⟨3585803,3866760⟩,
  ⟨3585761,3866722⟩,
  ⟨3585718,3866683⟩,
  ⟨3585676,3866644⟩,
  ⟨3585633,3866606⟩,
  ⟨3585590,3866567⟩,
  ⟨3585548,3866528⟩,
  ⟨3585505,3866490⟩,
  ⟨3585463,3866451⟩,
  ⟨3585420,3866413⟩,
  ⟨3585377,3866374⟩,
  ⟨3585335,3866335⟩,
  ⟨3585292,3866297⟩,
  ⟨3585250,3866258⟩,
  ⟨3585207,3866219⟩,
  ⟨3585164,3866181⟩,
  ⟨3585122,3866142⟩
]

theorem screenA482200Block12608_12640 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12608 screenA482200Boundary12640 screenA482200Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12608 screenA482200Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12640_12672 : List CellEndpoint := [
  ⟨3585079,3866104⟩,
  ⟨3585037,3866065⟩,
  ⟨3584994,3866026⟩,
  ⟨3584951,3865988⟩,
  ⟨3584909,3865949⟩,
  ⟨3584866,3865911⟩,
  ⟨3584824,3865872⟩,
  ⟨3584781,3865833⟩,
  ⟨3584739,3865795⟩,
  ⟨3584696,3865756⟩,
  ⟨3584654,3865718⟩,
  ⟨3584611,3865679⟩,
  ⟨3584568,3865640⟩,
  ⟨3584526,3865602⟩,
  ⟨3584483,3865563⟩,
  ⟨3584441,3865525⟩,
  ⟨3584398,3865486⟩,
  ⟨3584356,3865448⟩,
  ⟨3584313,3865409⟩,
  ⟨3584271,3865371⟩,
  ⟨3584228,3865332⟩,
  ⟨3584186,3865293⟩,
  ⟨3584143,3865255⟩,
  ⟨3584101,3865216⟩,
  ⟨3584058,3865178⟩,
  ⟨3584016,3865139⟩,
  ⟨3583973,3865101⟩,
  ⟨3583931,3865062⟩,
  ⟨3583888,3865024⟩,
  ⟨3583846,3864985⟩,
  ⟨3583803,3864947⟩,
  ⟨3583761,3864908⟩
]

theorem screenA482200Block12640_12672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12640 screenA482200Boundary12672 screenA482200Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12640 screenA482200Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12672_12704 : List CellEndpoint := [
  ⟨3583718,3864869⟩,
  ⟨3583676,3864831⟩,
  ⟨3583633,3864792⟩,
  ⟨3583591,3864754⟩,
  ⟨3583548,3864715⟩,
  ⟨3583506,3864677⟩,
  ⟨3583463,3864638⟩,
  ⟨3583421,3864600⟩,
  ⟨3583378,3864561⟩,
  ⟨3583336,3864523⟩,
  ⟨3583293,3864484⟩,
  ⟨3583251,3864446⟩,
  ⟨3583208,3864407⟩,
  ⟨3583166,3864369⟩,
  ⟨3583123,3864330⟩,
  ⟨3583081,3864292⟩,
  ⟨3583039,3864253⟩,
  ⟨3582996,3864215⟩,
  ⟨3582954,3864176⟩,
  ⟨3582911,3864138⟩,
  ⟨3582869,3864100⟩,
  ⟨3582826,3864061⟩,
  ⟨3582784,3864023⟩,
  ⟨3582741,3863984⟩,
  ⟨3582699,3863946⟩,
  ⟨3582657,3863907⟩,
  ⟨3582614,3863869⟩,
  ⟨3582572,3863830⟩,
  ⟨3582529,3863792⟩,
  ⟨3582487,3863753⟩,
  ⟨3582445,3863715⟩,
  ⟨3582402,3863677⟩
]

theorem screenA482200Block12672_12704 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12672 screenA482200Boundary12704 screenA482200Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12672 screenA482200Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12704_12736 : List CellEndpoint := [
  ⟨3582360,3863638⟩,
  ⟨3582317,3863600⟩,
  ⟨3582275,3863561⟩,
  ⟨3582233,3863523⟩,
  ⟨3582190,3863484⟩,
  ⟨3582148,3863446⟩,
  ⟨3582105,3863408⟩,
  ⟨3582063,3863369⟩,
  ⟨3582021,3863331⟩,
  ⟨3581978,3863292⟩,
  ⟨3581936,3863254⟩,
  ⟨3581893,3863215⟩,
  ⟨3581851,3863177⟩,
  ⟨3581809,3863139⟩,
  ⟨3581766,3863100⟩,
  ⟨3581724,3863062⟩,
  ⟨3581682,3863023⟩,
  ⟨3581639,3862985⟩,
  ⟨3581597,3862947⟩,
  ⟨3581554,3862908⟩,
  ⟨3581512,3862870⟩,
  ⟨3581470,3862832⟩,
  ⟨3581427,3862793⟩,
  ⟨3581385,3862755⟩,
  ⟨3581343,3862716⟩,
  ⟨3581300,3862678⟩,
  ⟨3581258,3862640⟩,
  ⟨3581216,3862601⟩,
  ⟨3581173,3862563⟩,
  ⟨3581131,3862525⟩,
  ⟨3581089,3862486⟩,
  ⟨3581046,3862448⟩
]

theorem screenA482200Block12704_12736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12704 screenA482200Boundary12736 screenA482200Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12704 screenA482200Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12736_12768 : List CellEndpoint := [
  ⟨3581004,3862409⟩,
  ⟨3580962,3862371⟩,
  ⟨3580919,3862333⟩,
  ⟨3580877,3862294⟩,
  ⟨3580835,3862256⟩,
  ⟨3580792,3862218⟩,
  ⟨3580750,3862179⟩,
  ⟨3580708,3862141⟩,
  ⟨3580665,3862103⟩,
  ⟨3580623,3862064⟩,
  ⟨3580581,3862026⟩,
  ⟨3580539,3861988⟩,
  ⟨3580496,3861949⟩,
  ⟨3580454,3861911⟩,
  ⟨3580412,3861873⟩,
  ⟨3580369,3861835⟩,
  ⟨3580327,3861796⟩,
  ⟨3580285,3861758⟩,
  ⟨3580243,3861720⟩,
  ⟨3580200,3861681⟩,
  ⟨3580158,3861643⟩,
  ⟨3580116,3861605⟩,
  ⟨3580073,3861566⟩,
  ⟨3580031,3861528⟩,
  ⟨3579989,3861490⟩,
  ⟨3579947,3861452⟩,
  ⟨3579904,3861413⟩,
  ⟨3579862,3861375⟩,
  ⟨3579820,3861337⟩,
  ⟨3579778,3861298⟩,
  ⟨3579735,3861260⟩,
  ⟨3579693,3861222⟩
]

theorem screenA482200Block12736_12768 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12736 screenA482200Boundary12768 screenA482200Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12736 screenA482200Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12768_12800 : List CellEndpoint := [
  ⟨3579651,3861184⟩,
  ⟨3579609,3861145⟩,
  ⟨3579566,3861107⟩,
  ⟨3579524,3861069⟩,
  ⟨3579482,3861031⟩,
  ⟨3579440,3860992⟩,
  ⟨3579398,3860954⟩,
  ⟨3579355,3860916⟩,
  ⟨3579313,3860878⟩,
  ⟨3579271,3860839⟩,
  ⟨3579229,3860801⟩,
  ⟨3579186,3860763⟩,
  ⟨3579144,3860725⟩,
  ⟨3579102,3860686⟩,
  ⟨3579060,3860648⟩,
  ⟨3579018,3860610⟩,
  ⟨3578975,3860572⟩,
  ⟨3578933,3860533⟩,
  ⟨3578891,3860495⟩,
  ⟨3578849,3860457⟩,
  ⟨3578807,3860419⟩,
  ⟨3578764,3860381⟩,
  ⟨3578722,3860342⟩,
  ⟨3578680,3860304⟩,
  ⟨3578638,3860266⟩,
  ⟨3578596,3860228⟩,
  ⟨3578553,3860190⟩,
  ⟨3578511,3860151⟩,
  ⟨3578469,3860113⟩,
  ⟨3578427,3860075⟩,
  ⟨3578385,3860037⟩,
  ⟨3578343,3859999⟩
]

theorem screenA482200Block12768_12800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12768 screenA482200Boundary12800 screenA482200Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 12768 screenA482200Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows12288_12352 : List CellEndpoint := screenA482200Rows12288_12320++screenA482200Rows12320_12352
theorem screenA482200Block12288_12352 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary12352 screenA482200Rows12288_12352 :=
  screenA482200Block12288_12320.append screenA482200Block12320_12352

def screenA482200Rows12352_12416 : List CellEndpoint := screenA482200Rows12352_12384++screenA482200Rows12384_12416
theorem screenA482200Block12352_12416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12352 screenA482200Boundary12416 screenA482200Rows12352_12416 :=
  screenA482200Block12352_12384.append screenA482200Block12384_12416

def screenA482200Rows12288_12416 : List CellEndpoint := screenA482200Rows12288_12352++screenA482200Rows12352_12416
theorem screenA482200Block12288_12416 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary12416 screenA482200Rows12288_12416 :=
  screenA482200Block12288_12352.append screenA482200Block12352_12416

def screenA482200Rows12416_12480 : List CellEndpoint := screenA482200Rows12416_12448++screenA482200Rows12448_12480
theorem screenA482200Block12416_12480 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12416 screenA482200Boundary12480 screenA482200Rows12416_12480 :=
  screenA482200Block12416_12448.append screenA482200Block12448_12480

def screenA482200Rows12480_12544 : List CellEndpoint := screenA482200Rows12480_12512++screenA482200Rows12512_12544
theorem screenA482200Block12480_12544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12480 screenA482200Boundary12544 screenA482200Rows12480_12544 :=
  screenA482200Block12480_12512.append screenA482200Block12512_12544

def screenA482200Rows12416_12544 : List CellEndpoint := screenA482200Rows12416_12480++screenA482200Rows12480_12544
theorem screenA482200Block12416_12544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12416 screenA482200Boundary12544 screenA482200Rows12416_12544 :=
  screenA482200Block12416_12480.append screenA482200Block12480_12544

def screenA482200Rows12288_12544 : List CellEndpoint := screenA482200Rows12288_12416++screenA482200Rows12416_12544
theorem screenA482200Block12288_12544 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary12544 screenA482200Rows12288_12544 :=
  screenA482200Block12288_12416.append screenA482200Block12416_12544

def screenA482200Rows12544_12608 : List CellEndpoint := screenA482200Rows12544_12576++screenA482200Rows12576_12608
theorem screenA482200Block12544_12608 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12544 screenA482200Boundary12608 screenA482200Rows12544_12608 :=
  screenA482200Block12544_12576.append screenA482200Block12576_12608

def screenA482200Rows12608_12672 : List CellEndpoint := screenA482200Rows12608_12640++screenA482200Rows12640_12672
theorem screenA482200Block12608_12672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12608 screenA482200Boundary12672 screenA482200Rows12608_12672 :=
  screenA482200Block12608_12640.append screenA482200Block12640_12672

def screenA482200Rows12544_12672 : List CellEndpoint := screenA482200Rows12544_12608++screenA482200Rows12608_12672
theorem screenA482200Block12544_12672 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12544 screenA482200Boundary12672 screenA482200Rows12544_12672 :=
  screenA482200Block12544_12608.append screenA482200Block12608_12672

def screenA482200Rows12672_12736 : List CellEndpoint := screenA482200Rows12672_12704++screenA482200Rows12704_12736
theorem screenA482200Block12672_12736 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12672 screenA482200Boundary12736 screenA482200Rows12672_12736 :=
  screenA482200Block12672_12704.append screenA482200Block12704_12736

def screenA482200Rows12736_12800 : List CellEndpoint := screenA482200Rows12736_12768++screenA482200Rows12768_12800
theorem screenA482200Block12736_12800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12736 screenA482200Boundary12800 screenA482200Rows12736_12800 :=
  screenA482200Block12736_12768.append screenA482200Block12768_12800

def screenA482200Rows12672_12800 : List CellEndpoint := screenA482200Rows12672_12736++screenA482200Rows12736_12800
theorem screenA482200Block12672_12800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12672 screenA482200Boundary12800 screenA482200Rows12672_12800 :=
  screenA482200Block12672_12736.append screenA482200Block12736_12800

def screenA482200Rows12544_12800 : List CellEndpoint := screenA482200Rows12544_12672++screenA482200Rows12672_12800
theorem screenA482200Block12544_12800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12544 screenA482200Boundary12800 screenA482200Rows12544_12800 :=
  screenA482200Block12544_12672.append screenA482200Block12672_12800

def screenA482200Rows12288_12800 : List CellEndpoint := screenA482200Rows12288_12544++screenA482200Rows12544_12800
theorem screenA482200Block12288_12800 : GridCertificateBlock screenA482200Parameters screenA482200Boundary12288 screenA482200Boundary12800 screenA482200Rows12288_12800 :=
  screenA482200Block12288_12544.append screenA482200Block12544_12800

end V8.RealModel.ScreenGrid
