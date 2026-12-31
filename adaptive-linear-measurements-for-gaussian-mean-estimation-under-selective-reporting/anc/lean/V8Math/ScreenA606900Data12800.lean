import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows12800_12832 : List CellEndpoint := [
  ⟨3641556,3918802⟩,
  ⟨3641514,3918764⟩,
  ⟨3641473,3918727⟩,
  ⟨3641432,3918689⟩,
  ⟨3641390,3918651⟩,
  ⟨3641349,3918614⟩,
  ⟨3641307,3918576⟩,
  ⟨3641266,3918539⟩,
  ⟨3641225,3918501⟩,
  ⟨3641183,3918463⟩,
  ⟨3641142,3918426⟩,
  ⟨3641100,3918388⟩,
  ⟨3641059,3918350⟩,
  ⟨3641018,3918313⟩,
  ⟨3640976,3918275⟩,
  ⟨3640935,3918237⟩,
  ⟨3640893,3918200⟩,
  ⟨3640852,3918162⟩,
  ⟨3640811,3918125⟩,
  ⟨3640769,3918087⟩,
  ⟨3640728,3918049⟩,
  ⟨3640687,3918012⟩,
  ⟨3640645,3917974⟩,
  ⟨3640604,3917936⟩,
  ⟨3640562,3917899⟩,
  ⟨3640521,3917861⟩,
  ⟨3640480,3917824⟩,
  ⟨3640438,3917786⟩,
  ⟨3640397,3917748⟩,
  ⟨3640356,3917711⟩,
  ⟨3640314,3917673⟩,
  ⟨3640273,3917636⟩
]

theorem screenA606900Block12800_12832 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12800 screenA606900Boundary12832 screenA606900Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12800 screenA606900Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12832_12864 : List CellEndpoint := [
  ⟨3640232,3917598⟩,
  ⟨3640190,3917561⟩,
  ⟨3640149,3917523⟩,
  ⟨3640108,3917485⟩,
  ⟨3640066,3917448⟩,
  ⟨3640025,3917410⟩,
  ⟨3639984,3917373⟩,
  ⟨3639942,3917335⟩,
  ⟨3639901,3917298⟩,
  ⟨3639860,3917260⟩,
  ⟨3639818,3917222⟩,
  ⟨3639777,3917185⟩,
  ⟨3639736,3917147⟩,
  ⟨3639694,3917110⟩,
  ⟨3639653,3917072⟩,
  ⟨3639612,3917035⟩,
  ⟨3639570,3916997⟩,
  ⟨3639529,3916960⟩,
  ⟨3639488,3916922⟩,
  ⟨3639447,3916885⟩,
  ⟨3639405,3916847⟩,
  ⟨3639364,3916809⟩,
  ⟨3639323,3916772⟩,
  ⟨3639281,3916734⟩,
  ⟨3639240,3916697⟩,
  ⟨3639199,3916659⟩,
  ⟨3639158,3916622⟩,
  ⟨3639116,3916584⟩,
  ⟨3639075,3916547⟩,
  ⟨3639034,3916509⟩,
  ⟨3638993,3916472⟩,
  ⟨3638951,3916434⟩
]

theorem screenA606900Block12832_12864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12832 screenA606900Boundary12864 screenA606900Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12832 screenA606900Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12864_12896 : List CellEndpoint := [
  ⟨3638910,3916397⟩,
  ⟨3638869,3916359⟩,
  ⟨3638828,3916322⟩,
  ⟨3638786,3916284⟩,
  ⟨3638745,3916247⟩,
  ⟨3638704,3916209⟩,
  ⟨3638663,3916172⟩,
  ⟨3638621,3916134⟩,
  ⟨3638580,3916097⟩,
  ⟨3638539,3916059⟩,
  ⟨3638498,3916022⟩,
  ⟨3638456,3915984⟩,
  ⟨3638415,3915947⟩,
  ⟨3638374,3915910⟩,
  ⟨3638333,3915872⟩,
  ⟨3638291,3915835⟩,
  ⟨3638250,3915797⟩,
  ⟨3638209,3915760⟩,
  ⟨3638168,3915722⟩,
  ⟨3638127,3915685⟩,
  ⟨3638085,3915647⟩,
  ⟨3638044,3915610⟩,
  ⟨3638003,3915572⟩,
  ⟨3637962,3915535⟩,
  ⟨3637921,3915498⟩,
  ⟨3637879,3915460⟩,
  ⟨3637838,3915423⟩,
  ⟨3637797,3915385⟩,
  ⟨3637756,3915348⟩,
  ⟨3637715,3915310⟩,
  ⟨3637673,3915273⟩,
  ⟨3637632,3915236⟩
]

theorem screenA606900Block12864_12896 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12864 screenA606900Boundary12896 screenA606900Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12864 screenA606900Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12896_12928 : List CellEndpoint := [
  ⟨3637591,3915198⟩,
  ⟨3637550,3915161⟩,
  ⟨3637509,3915123⟩,
  ⟨3637468,3915086⟩,
  ⟨3637426,3915048⟩,
  ⟨3637385,3915011⟩,
  ⟨3637344,3914974⟩,
  ⟨3637303,3914936⟩,
  ⟨3637262,3914899⟩,
  ⟨3637221,3914861⟩,
  ⟨3637179,3914824⟩,
  ⟨3637138,3914787⟩,
  ⟨3637097,3914749⟩,
  ⟨3637056,3914712⟩,
  ⟨3637015,3914675⟩,
  ⟨3636974,3914637⟩,
  ⟨3636933,3914600⟩,
  ⟨3636891,3914562⟩,
  ⟨3636850,3914525⟩,
  ⟨3636809,3914488⟩,
  ⟨3636768,3914450⟩,
  ⟨3636727,3914413⟩,
  ⟨3636686,3914376⟩,
  ⟨3636645,3914338⟩,
  ⟨3636604,3914301⟩,
  ⟨3636562,3914264⟩,
  ⟨3636521,3914226⟩,
  ⟨3636480,3914189⟩,
  ⟨3636439,3914151⟩,
  ⟨3636398,3914114⟩,
  ⟨3636357,3914077⟩,
  ⟨3636316,3914039⟩
]

theorem screenA606900Block12896_12928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12896 screenA606900Boundary12928 screenA606900Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12896 screenA606900Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12928_12960 : List CellEndpoint := [
  ⟨3636275,3914002⟩,
  ⟨3636234,3913965⟩,
  ⟨3636193,3913927⟩,
  ⟨3636151,3913890⟩,
  ⟨3636110,3913853⟩,
  ⟨3636069,3913815⟩,
  ⟨3636028,3913778⟩,
  ⟨3635987,3913741⟩,
  ⟨3635946,3913704⟩,
  ⟨3635905,3913666⟩,
  ⟨3635864,3913629⟩,
  ⟨3635823,3913592⟩,
  ⟨3635782,3913554⟩,
  ⟨3635741,3913517⟩,
  ⟨3635700,3913480⟩,
  ⟨3635659,3913442⟩,
  ⟨3635618,3913405⟩,
  ⟨3635577,3913368⟩,
  ⟨3635535,3913331⟩,
  ⟨3635494,3913293⟩,
  ⟨3635453,3913256⟩,
  ⟨3635412,3913219⟩,
  ⟨3635371,3913181⟩,
  ⟨3635330,3913144⟩,
  ⟨3635289,3913107⟩,
  ⟨3635248,3913070⟩,
  ⟨3635207,3913032⟩,
  ⟨3635166,3912995⟩,
  ⟨3635125,3912958⟩,
  ⟨3635084,3912920⟩,
  ⟨3635043,3912883⟩,
  ⟨3635002,3912846⟩
]

theorem screenA606900Block12928_12960 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12928 screenA606900Boundary12960 screenA606900Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12928 screenA606900Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12960_12992 : List CellEndpoint := [
  ⟨3634961,3912809⟩,
  ⟨3634920,3912771⟩,
  ⟨3634879,3912734⟩,
  ⟨3634838,3912697⟩,
  ⟨3634797,3912660⟩,
  ⟨3634756,3912622⟩,
  ⟨3634715,3912585⟩,
  ⟨3634674,3912548⟩,
  ⟨3634633,3912511⟩,
  ⟨3634592,3912474⟩,
  ⟨3634551,3912436⟩,
  ⟨3634510,3912399⟩,
  ⟨3634469,3912362⟩,
  ⟨3634428,3912325⟩,
  ⟨3634387,3912287⟩,
  ⟨3634346,3912250⟩,
  ⟨3634305,3912213⟩,
  ⟨3634264,3912176⟩,
  ⟨3634223,3912139⟩,
  ⟨3634182,3912101⟩,
  ⟨3634141,3912064⟩,
  ⟨3634100,3912027⟩,
  ⟨3634059,3911990⟩,
  ⟨3634018,3911953⟩,
  ⟨3633977,3911915⟩,
  ⟨3633936,3911878⟩,
  ⟨3633895,3911841⟩,
  ⟨3633854,3911804⟩,
  ⟨3633813,3911767⟩,
  ⟨3633773,3911729⟩,
  ⟨3633732,3911692⟩,
  ⟨3633691,3911655⟩
]

theorem screenA606900Block12960_12992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12960 screenA606900Boundary12992 screenA606900Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12960 screenA606900Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12992_13024 : List CellEndpoint := [
  ⟨3633650,3911618⟩,
  ⟨3633609,3911581⟩,
  ⟨3633568,3911544⟩,
  ⟨3633527,3911506⟩,
  ⟨3633486,3911469⟩,
  ⟨3633445,3911432⟩,
  ⟨3633404,3911395⟩,
  ⟨3633363,3911358⟩,
  ⟨3633322,3911321⟩,
  ⟨3633281,3911284⟩,
  ⟨3633241,3911246⟩,
  ⟨3633200,3911209⟩,
  ⟨3633159,3911172⟩,
  ⟨3633118,3911135⟩,
  ⟨3633077,3911098⟩,
  ⟨3633036,3911061⟩,
  ⟨3632995,3911024⟩,
  ⟨3632954,3910986⟩,
  ⟨3632913,3910949⟩,
  ⟨3632872,3910912⟩,
  ⟨3632832,3910875⟩,
  ⟨3632791,3910838⟩,
  ⟨3632750,3910801⟩,
  ⟨3632709,3910764⟩,
  ⟨3632668,3910727⟩,
  ⟨3632627,3910689⟩,
  ⟨3632586,3910652⟩,
  ⟨3632545,3910615⟩,
  ⟨3632505,3910578⟩,
  ⟨3632464,3910541⟩,
  ⟨3632423,3910504⟩,
  ⟨3632382,3910467⟩
]

theorem screenA606900Block12992_13024 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12992 screenA606900Boundary13024 screenA606900Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 12992 screenA606900Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13024_13056 : List CellEndpoint := [
  ⟨3632341,3910430⟩,
  ⟨3632300,3910393⟩,
  ⟨3632260,3910356⟩,
  ⟨3632219,3910319⟩,
  ⟨3632178,3910281⟩,
  ⟨3632137,3910244⟩,
  ⟨3632096,3910207⟩,
  ⟨3632055,3910170⟩,
  ⟨3632014,3910133⟩,
  ⟨3631974,3910096⟩,
  ⟨3631933,3910059⟩,
  ⟨3631892,3910022⟩,
  ⟨3631851,3909985⟩,
  ⟨3631810,3909948⟩,
  ⟨3631769,3909911⟩,
  ⟨3631729,3909874⟩,
  ⟨3631688,3909837⟩,
  ⟨3631647,3909800⟩,
  ⟨3631606,3909763⟩,
  ⟨3631565,3909726⟩,
  ⟨3631525,3909688⟩,
  ⟨3631484,3909651⟩,
  ⟨3631443,3909614⟩,
  ⟨3631402,3909577⟩,
  ⟨3631361,3909540⟩,
  ⟨3631321,3909503⟩,
  ⟨3631280,3909466⟩,
  ⟨3631239,3909429⟩,
  ⟨3631198,3909392⟩,
  ⟨3631157,3909355⟩,
  ⟨3631117,3909318⟩,
  ⟨3631076,3909281⟩
]

theorem screenA606900Block13024_13056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13024 screenA606900Boundary13056 screenA606900Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13024 screenA606900Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13056_13088 : List CellEndpoint := [
  ⟨3631035,3909244⟩,
  ⟨3630994,3909207⟩,
  ⟨3630954,3909170⟩,
  ⟨3630913,3909133⟩,
  ⟨3630872,3909096⟩,
  ⟨3630831,3909059⟩,
  ⟨3630790,3909022⟩,
  ⟨3630750,3908985⟩,
  ⟨3630709,3908948⟩,
  ⟨3630668,3908911⟩,
  ⟨3630627,3908874⟩,
  ⟨3630587,3908837⟩,
  ⟨3630546,3908800⟩,
  ⟨3630505,3908763⟩,
  ⟨3630464,3908726⟩,
  ⟨3630424,3908689⟩,
  ⟨3630383,3908652⟩,
  ⟨3630342,3908615⟩,
  ⟨3630301,3908578⟩,
  ⟨3630261,3908541⟩,
  ⟨3630220,3908505⟩,
  ⟨3630179,3908468⟩,
  ⟨3630139,3908431⟩,
  ⟨3630098,3908394⟩,
  ⟨3630057,3908357⟩,
  ⟨3630016,3908320⟩,
  ⟨3629976,3908283⟩,
  ⟨3629935,3908246⟩,
  ⟨3629894,3908209⟩,
  ⟨3629854,3908172⟩,
  ⟨3629813,3908135⟩,
  ⟨3629772,3908098⟩
]

theorem screenA606900Block13056_13088 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13056 screenA606900Boundary13088 screenA606900Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13056 screenA606900Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13088_13120 : List CellEndpoint := [
  ⟨3629731,3908061⟩,
  ⟨3629691,3908024⟩,
  ⟨3629650,3907987⟩,
  ⟨3629609,3907950⟩,
  ⟨3629569,3907913⟩,
  ⟨3629528,3907877⟩,
  ⟨3629487,3907840⟩,
  ⟨3629447,3907803⟩,
  ⟨3629406,3907766⟩,
  ⟨3629365,3907729⟩,
  ⟨3629325,3907692⟩,
  ⟨3629284,3907655⟩,
  ⟨3629243,3907618⟩,
  ⟨3629203,3907581⟩,
  ⟨3629162,3907544⟩,
  ⟨3629121,3907508⟩,
  ⟨3629081,3907471⟩,
  ⟨3629040,3907434⟩,
  ⟨3628999,3907397⟩,
  ⟨3628959,3907360⟩,
  ⟨3628918,3907323⟩,
  ⟨3628877,3907286⟩,
  ⟨3628837,3907249⟩,
  ⟨3628796,3907212⟩,
  ⟨3628755,3907176⟩,
  ⟨3628715,3907139⟩,
  ⟨3628674,3907102⟩,
  ⟨3628633,3907065⟩,
  ⟨3628593,3907028⟩,
  ⟨3628552,3906991⟩,
  ⟨3628512,3906954⟩,
  ⟨3628471,3906918⟩
]

theorem screenA606900Block13088_13120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13088 screenA606900Boundary13120 screenA606900Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13088 screenA606900Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13120_13152 : List CellEndpoint := [
  ⟨3628430,3906881⟩,
  ⟨3628390,3906844⟩,
  ⟨3628349,3906807⟩,
  ⟨3628308,3906770⟩,
  ⟨3628268,3906733⟩,
  ⟨3628227,3906697⟩,
  ⟨3628187,3906660⟩,
  ⟨3628146,3906623⟩,
  ⟨3628105,3906586⟩,
  ⟨3628065,3906549⟩,
  ⟨3628024,3906512⟩,
  ⟨3627984,3906476⟩,
  ⟨3627943,3906439⟩,
  ⟨3627902,3906402⟩,
  ⟨3627862,3906365⟩,
  ⟨3627821,3906328⟩,
  ⟨3627781,3906291⟩,
  ⟨3627740,3906255⟩,
  ⟨3627700,3906218⟩,
  ⟨3627659,3906181⟩,
  ⟨3627618,3906144⟩,
  ⟨3627578,3906107⟩,
  ⟨3627537,3906071⟩,
  ⟨3627497,3906034⟩,
  ⟨3627456,3905997⟩,
  ⟨3627416,3905960⟩,
  ⟨3627375,3905924⟩,
  ⟨3627334,3905887⟩,
  ⟨3627294,3905850⟩,
  ⟨3627253,3905813⟩,
  ⟨3627213,3905776⟩,
  ⟨3627172,3905740⟩
]

theorem screenA606900Block13120_13152 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13120 screenA606900Boundary13152 screenA606900Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13120 screenA606900Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13152_13184 : List CellEndpoint := [
  ⟨3627132,3905703⟩,
  ⟨3627091,3905666⟩,
  ⟨3627051,3905629⟩,
  ⟨3627010,3905593⟩,
  ⟨3626970,3905556⟩,
  ⟨3626929,3905519⟩,
  ⟨3626889,3905482⟩,
  ⟨3626848,3905446⟩,
  ⟨3626808,3905409⟩,
  ⟨3626767,3905372⟩,
  ⟨3626727,3905335⟩,
  ⟨3626686,3905299⟩,
  ⟨3626645,3905262⟩,
  ⟨3626605,3905225⟩,
  ⟨3626564,3905188⟩,
  ⟨3626524,3905152⟩,
  ⟨3626483,3905115⟩,
  ⟨3626443,3905078⟩,
  ⟨3626402,3905041⟩,
  ⟨3626362,3905005⟩,
  ⟨3626321,3904968⟩,
  ⟨3626281,3904931⟩,
  ⟨3626240,3904895⟩,
  ⟨3626200,3904858⟩,
  ⟨3626160,3904821⟩,
  ⟨3626119,3904784⟩,
  ⟨3626079,3904748⟩,
  ⟨3626038,3904711⟩,
  ⟨3625998,3904674⟩,
  ⟨3625957,3904638⟩,
  ⟨3625917,3904601⟩,
  ⟨3625876,3904564⟩
]

theorem screenA606900Block13152_13184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13152 screenA606900Boundary13184 screenA606900Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13152 screenA606900Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13184_13216 : List CellEndpoint := [
  ⟨3625836,3904528⟩,
  ⟨3625795,3904491⟩,
  ⟨3625755,3904454⟩,
  ⟨3625714,3904417⟩,
  ⟨3625674,3904381⟩,
  ⟨3625633,3904344⟩,
  ⟨3625593,3904307⟩,
  ⟨3625553,3904271⟩,
  ⟨3625512,3904234⟩,
  ⟨3625472,3904197⟩,
  ⟨3625431,3904161⟩,
  ⟨3625391,3904124⟩,
  ⟨3625350,3904087⟩,
  ⟨3625310,3904051⟩,
  ⟨3625270,3904014⟩,
  ⟨3625229,3903977⟩,
  ⟨3625189,3903941⟩,
  ⟨3625148,3903904⟩,
  ⟨3625108,3903868⟩,
  ⟨3625067,3903831⟩,
  ⟨3625027,3903794⟩,
  ⟨3624987,3903758⟩,
  ⟨3624946,3903721⟩,
  ⟨3624906,3903684⟩,
  ⟨3624865,3903648⟩,
  ⟨3624825,3903611⟩,
  ⟨3624785,3903574⟩,
  ⟨3624744,3903538⟩,
  ⟨3624704,3903501⟩,
  ⟨3624663,3903465⟩,
  ⟨3624623,3903428⟩,
  ⟨3624583,3903391⟩
]

theorem screenA606900Block13184_13216 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13184 screenA606900Boundary13216 screenA606900Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13184 screenA606900Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13216_13248 : List CellEndpoint := [
  ⟨3624542,3903355⟩,
  ⟨3624502,3903318⟩,
  ⟨3624461,3903282⟩,
  ⟨3624421,3903245⟩,
  ⟨3624381,3903208⟩,
  ⟨3624340,3903172⟩,
  ⟨3624300,3903135⟩,
  ⟨3624260,3903099⟩,
  ⟨3624219,3903062⟩,
  ⟨3624179,3903025⟩,
  ⟨3624138,3902989⟩,
  ⟨3624098,3902952⟩,
  ⟨3624058,3902916⟩,
  ⟨3624017,3902879⟩,
  ⟨3623977,3902842⟩,
  ⟨3623937,3902806⟩,
  ⟨3623896,3902769⟩,
  ⟨3623856,3902733⟩,
  ⟨3623816,3902696⟩,
  ⟨3623775,3902660⟩,
  ⟨3623735,3902623⟩,
  ⟨3623695,3902586⟩,
  ⟨3623654,3902550⟩,
  ⟨3623614,3902513⟩,
  ⟨3623574,3902477⟩,
  ⟨3623533,3902440⟩,
  ⟨3623493,3902404⟩,
  ⟨3623453,3902367⟩,
  ⟨3623412,3902331⟩,
  ⟨3623372,3902294⟩,
  ⟨3623332,3902258⟩,
  ⟨3623291,3902221⟩
]

theorem screenA606900Block13216_13248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13216 screenA606900Boundary13248 screenA606900Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13216 screenA606900Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13248_13280 : List CellEndpoint := [
  ⟨3623251,3902184⟩,
  ⟨3623211,3902148⟩,
  ⟨3623170,3902111⟩,
  ⟨3623130,3902075⟩,
  ⟨3623090,3902038⟩,
  ⟨3623050,3902002⟩,
  ⟨3623009,3901965⟩,
  ⟨3622969,3901929⟩,
  ⟨3622929,3901892⟩,
  ⟨3622888,3901856⟩,
  ⟨3622848,3901819⟩,
  ⟨3622808,3901783⟩,
  ⟨3622767,3901746⟩,
  ⟨3622727,3901710⟩,
  ⟨3622687,3901673⟩,
  ⟨3622647,3901637⟩,
  ⟨3622606,3901600⟩,
  ⟨3622566,3901564⟩,
  ⟨3622526,3901527⟩,
  ⟨3622486,3901491⟩,
  ⟨3622445,3901454⟩,
  ⟨3622405,3901418⟩,
  ⟨3622365,3901381⟩,
  ⟨3622325,3901345⟩,
  ⟨3622284,3901308⟩,
  ⟨3622244,3901272⟩,
  ⟨3622204,3901235⟩,
  ⟨3622164,3901199⟩,
  ⟨3622123,3901163⟩,
  ⟨3622083,3901126⟩,
  ⟨3622043,3901090⟩,
  ⟨3622003,3901053⟩
]

theorem screenA606900Block13248_13280 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13248 screenA606900Boundary13280 screenA606900Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13248 screenA606900Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows13280_13312 : List CellEndpoint := [
  ⟨3621962,3901017⟩,
  ⟨3621922,3900980⟩,
  ⟨3621882,3900944⟩,
  ⟨3621842,3900907⟩,
  ⟨3621801,3900871⟩,
  ⟨3621761,3900834⟩,
  ⟨3621721,3900798⟩,
  ⟨3621681,3900762⟩,
  ⟨3621641,3900725⟩,
  ⟨3621600,3900689⟩,
  ⟨3621560,3900652⟩,
  ⟨3621520,3900616⟩,
  ⟨3621480,3900579⟩,
  ⟨3621440,3900543⟩,
  ⟨3621399,3900507⟩,
  ⟨3621359,3900470⟩,
  ⟨3621319,3900434⟩,
  ⟨3621279,3900397⟩,
  ⟨3621239,3900361⟩,
  ⟨3621198,3900325⟩,
  ⟨3621158,3900288⟩,
  ⟨3621118,3900252⟩,
  ⟨3621078,3900215⟩,
  ⟨3621038,3900179⟩,
  ⟨3620997,3900143⟩,
  ⟨3620957,3900106⟩,
  ⟨3620917,3900070⟩,
  ⟨3620877,3900033⟩,
  ⟨3620837,3899997⟩,
  ⟨3620797,3899961⟩,
  ⟨3620756,3899924⟩,
  ⟨3620716,3899888⟩
]

theorem screenA606900Block13280_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13280 screenA606900Boundary13312 screenA606900Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 13280 screenA606900Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows12800_12864 : List CellEndpoint := screenA606900Rows12800_12832++screenA606900Rows12832_12864
theorem screenA606900Block12800_12864 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12800 screenA606900Boundary12864 screenA606900Rows12800_12864 :=
  screenA606900Block12800_12832.append screenA606900Block12832_12864

def screenA606900Rows12864_12928 : List CellEndpoint := screenA606900Rows12864_12896++screenA606900Rows12896_12928
theorem screenA606900Block12864_12928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12864 screenA606900Boundary12928 screenA606900Rows12864_12928 :=
  screenA606900Block12864_12896.append screenA606900Block12896_12928

def screenA606900Rows12800_12928 : List CellEndpoint := screenA606900Rows12800_12864++screenA606900Rows12864_12928
theorem screenA606900Block12800_12928 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12800 screenA606900Boundary12928 screenA606900Rows12800_12928 :=
  screenA606900Block12800_12864.append screenA606900Block12864_12928

def screenA606900Rows12928_12992 : List CellEndpoint := screenA606900Rows12928_12960++screenA606900Rows12960_12992
theorem screenA606900Block12928_12992 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12928 screenA606900Boundary12992 screenA606900Rows12928_12992 :=
  screenA606900Block12928_12960.append screenA606900Block12960_12992

def screenA606900Rows12992_13056 : List CellEndpoint := screenA606900Rows12992_13024++screenA606900Rows13024_13056
theorem screenA606900Block12992_13056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12992 screenA606900Boundary13056 screenA606900Rows12992_13056 :=
  screenA606900Block12992_13024.append screenA606900Block13024_13056

def screenA606900Rows12928_13056 : List CellEndpoint := screenA606900Rows12928_12992++screenA606900Rows12992_13056
theorem screenA606900Block12928_13056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12928 screenA606900Boundary13056 screenA606900Rows12928_13056 :=
  screenA606900Block12928_12992.append screenA606900Block12992_13056

def screenA606900Rows12800_13056 : List CellEndpoint := screenA606900Rows12800_12928++screenA606900Rows12928_13056
theorem screenA606900Block12800_13056 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12800 screenA606900Boundary13056 screenA606900Rows12800_13056 :=
  screenA606900Block12800_12928.append screenA606900Block12928_13056

def screenA606900Rows13056_13120 : List CellEndpoint := screenA606900Rows13056_13088++screenA606900Rows13088_13120
theorem screenA606900Block13056_13120 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13056 screenA606900Boundary13120 screenA606900Rows13056_13120 :=
  screenA606900Block13056_13088.append screenA606900Block13088_13120

def screenA606900Rows13120_13184 : List CellEndpoint := screenA606900Rows13120_13152++screenA606900Rows13152_13184
theorem screenA606900Block13120_13184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13120 screenA606900Boundary13184 screenA606900Rows13120_13184 :=
  screenA606900Block13120_13152.append screenA606900Block13152_13184

def screenA606900Rows13056_13184 : List CellEndpoint := screenA606900Rows13056_13120++screenA606900Rows13120_13184
theorem screenA606900Block13056_13184 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13056 screenA606900Boundary13184 screenA606900Rows13056_13184 :=
  screenA606900Block13056_13120.append screenA606900Block13120_13184

def screenA606900Rows13184_13248 : List CellEndpoint := screenA606900Rows13184_13216++screenA606900Rows13216_13248
theorem screenA606900Block13184_13248 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13184 screenA606900Boundary13248 screenA606900Rows13184_13248 :=
  screenA606900Block13184_13216.append screenA606900Block13216_13248

def screenA606900Rows13248_13312 : List CellEndpoint := screenA606900Rows13248_13280++screenA606900Rows13280_13312
theorem screenA606900Block13248_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13248 screenA606900Boundary13312 screenA606900Rows13248_13312 :=
  screenA606900Block13248_13280.append screenA606900Block13280_13312

def screenA606900Rows13184_13312 : List CellEndpoint := screenA606900Rows13184_13248++screenA606900Rows13248_13312
theorem screenA606900Block13184_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13184 screenA606900Boundary13312 screenA606900Rows13184_13312 :=
  screenA606900Block13184_13248.append screenA606900Block13248_13312

def screenA606900Rows13056_13312 : List CellEndpoint := screenA606900Rows13056_13184++screenA606900Rows13184_13312
theorem screenA606900Block13056_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary13056 screenA606900Boundary13312 screenA606900Rows13056_13312 :=
  screenA606900Block13056_13184.append screenA606900Block13184_13312

def screenA606900Rows12800_13312 : List CellEndpoint := screenA606900Rows12800_13056++screenA606900Rows13056_13312
theorem screenA606900Block12800_13312 : GridCertificateBlock screenA606900Parameters screenA606900Boundary12800 screenA606900Boundary13312 screenA606900Rows12800_13312 :=
  screenA606900Block12800_13056.append screenA606900Block13056_13312

end V8.RealModel.ScreenGrid
