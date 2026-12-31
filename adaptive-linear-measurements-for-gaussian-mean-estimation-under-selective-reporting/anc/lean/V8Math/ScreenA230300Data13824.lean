import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows13824_13856 : List CellEndpoint := [
  ⟨3322908,3624235⟩,
  ⟨3322866,3624197⟩,
  ⟨3322824,3624160⟩,
  ⟨3322782,3624122⟩,
  ⟨3322740,3624085⟩,
  ⟨3322698,3624048⟩,
  ⟨3322656,3624010⟩,
  ⟨3322614,3623973⟩,
  ⟨3322572,3623936⟩,
  ⟨3322530,3623898⟩,
  ⟨3322488,3623861⟩,
  ⟨3322446,3623823⟩,
  ⟨3322404,3623786⟩,
  ⟨3322362,3623749⟩,
  ⟨3322320,3623711⟩,
  ⟨3322278,3623674⟩,
  ⟨3322236,3623637⟩,
  ⟨3322194,3623599⟩,
  ⟨3322152,3623562⟩,
  ⟨3322110,3623525⟩,
  ⟨3322068,3623487⟩,
  ⟨3322026,3623450⟩,
  ⟨3321984,3623412⟩,
  ⟨3321942,3623375⟩,
  ⟨3321900,3623338⟩,
  ⟨3321858,3623300⟩,
  ⟨3321816,3623263⟩,
  ⟨3321774,3623226⟩,
  ⟨3321732,3623188⟩,
  ⟨3321690,3623151⟩,
  ⟨3321648,3623114⟩,
  ⟨3321606,3623076⟩
]

theorem screenA230300Block13824_13856 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13824 screenA230300Boundary13856 screenA230300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13824 screenA230300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13856_13888 : List CellEndpoint := [
  ⟨3321564,3623039⟩,
  ⟨3321522,3623002⟩,
  ⟨3321480,3622965⟩,
  ⟨3321438,3622927⟩,
  ⟨3321397,3622890⟩,
  ⟨3321355,3622853⟩,
  ⟨3321313,3622815⟩,
  ⟨3321271,3622778⟩,
  ⟨3321229,3622741⟩,
  ⟨3321187,3622703⟩,
  ⟨3321145,3622666⟩,
  ⟨3321103,3622629⟩,
  ⟨3321061,3622591⟩,
  ⟨3321019,3622554⟩,
  ⟨3320977,3622517⟩,
  ⟨3320935,3622480⟩,
  ⟨3320893,3622442⟩,
  ⟨3320852,3622405⟩,
  ⟨3320810,3622368⟩,
  ⟨3320768,3622330⟩,
  ⟨3320726,3622293⟩,
  ⟨3320684,3622256⟩,
  ⟨3320642,3622219⟩,
  ⟨3320600,3622181⟩,
  ⟨3320558,3622144⟩,
  ⟨3320516,3622107⟩,
  ⟨3320475,3622070⟩,
  ⟨3320433,3622032⟩,
  ⟨3320391,3621995⟩,
  ⟨3320349,3621958⟩,
  ⟨3320307,3621921⟩,
  ⟨3320265,3621883⟩
]

theorem screenA230300Block13856_13888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13856 screenA230300Boundary13888 screenA230300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13856 screenA230300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13888_13920 : List CellEndpoint := [
  ⟨3320223,3621846⟩,
  ⟨3320181,3621809⟩,
  ⟨3320140,3621772⟩,
  ⟨3320098,3621734⟩,
  ⟨3320056,3621697⟩,
  ⟨3320014,3621660⟩,
  ⟨3319972,3621623⟩,
  ⟨3319930,3621585⟩,
  ⟨3319888,3621548⟩,
  ⟨3319847,3621511⟩,
  ⟨3319805,3621474⟩,
  ⟨3319763,3621437⟩,
  ⟨3319721,3621399⟩,
  ⟨3319679,3621362⟩,
  ⟨3319637,3621325⟩,
  ⟨3319596,3621288⟩,
  ⟨3319554,3621250⟩,
  ⟨3319512,3621213⟩,
  ⟨3319470,3621176⟩,
  ⟨3319428,3621139⟩,
  ⟨3319386,3621102⟩,
  ⟨3319345,3621064⟩,
  ⟨3319303,3621027⟩,
  ⟨3319261,3620990⟩,
  ⟨3319219,3620953⟩,
  ⟨3319177,3620916⟩,
  ⟨3319135,3620879⟩,
  ⟨3319094,3620841⟩,
  ⟨3319052,3620804⟩,
  ⟨3319010,3620767⟩,
  ⟨3318968,3620730⟩,
  ⟨3318926,3620693⟩
]

theorem screenA230300Block13888_13920 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13888 screenA230300Boundary13920 screenA230300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13888 screenA230300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13920_13952 : List CellEndpoint := [
  ⟨3318885,3620655⟩,
  ⟨3318843,3620618⟩,
  ⟨3318801,3620581⟩,
  ⟨3318759,3620544⟩,
  ⟨3318718,3620507⟩,
  ⟨3318676,3620470⟩,
  ⟨3318634,3620432⟩,
  ⟨3318592,3620395⟩,
  ⟨3318550,3620358⟩,
  ⟨3318509,3620321⟩,
  ⟨3318467,3620284⟩,
  ⟨3318425,3620247⟩,
  ⟨3318383,3620210⟩,
  ⟨3318342,3620172⟩,
  ⟨3318300,3620135⟩,
  ⟨3318258,3620098⟩,
  ⟨3318216,3620061⟩,
  ⟨3318175,3620024⟩,
  ⟨3318133,3619987⟩,
  ⟨3318091,3619950⟩,
  ⟨3318049,3619912⟩,
  ⟨3318008,3619875⟩,
  ⟨3317966,3619838⟩,
  ⟨3317924,3619801⟩,
  ⟨3317882,3619764⟩,
  ⟨3317841,3619727⟩,
  ⟨3317799,3619690⟩,
  ⟨3317757,3619653⟩,
  ⟨3317715,3619616⟩,
  ⟨3317674,3619578⟩,
  ⟨3317632,3619541⟩,
  ⟨3317590,3619504⟩
]

theorem screenA230300Block13920_13952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13920 screenA230300Boundary13952 screenA230300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13920 screenA230300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13952_13984 : List CellEndpoint := [
  ⟨3317549,3619467⟩,
  ⟨3317507,3619430⟩,
  ⟨3317465,3619393⟩,
  ⟨3317423,3619356⟩,
  ⟨3317382,3619319⟩,
  ⟨3317340,3619282⟩,
  ⟨3317298,3619245⟩,
  ⟨3317257,3619208⟩,
  ⟨3317215,3619170⟩,
  ⟨3317173,3619133⟩,
  ⟨3317131,3619096⟩,
  ⟨3317090,3619059⟩,
  ⟨3317048,3619022⟩,
  ⟨3317006,3618985⟩,
  ⟨3316965,3618948⟩,
  ⟨3316923,3618911⟩,
  ⟨3316881,3618874⟩,
  ⟨3316840,3618837⟩,
  ⟨3316798,3618800⟩,
  ⟨3316756,3618763⟩,
  ⟨3316715,3618726⟩,
  ⟨3316673,3618689⟩,
  ⟨3316631,3618652⟩,
  ⟨3316590,3618615⟩,
  ⟨3316548,3618578⟩,
  ⟨3316506,3618540⟩,
  ⟨3316465,3618503⟩,
  ⟨3316423,3618466⟩,
  ⟨3316381,3618429⟩,
  ⟨3316340,3618392⟩,
  ⟨3316298,3618355⟩,
  ⟨3316256,3618318⟩
]

theorem screenA230300Block13952_13984 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13952 screenA230300Boundary13984 screenA230300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13952 screenA230300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13984_14016 : List CellEndpoint := [
  ⟨3316215,3618281⟩,
  ⟨3316173,3618244⟩,
  ⟨3316131,3618207⟩,
  ⟨3316090,3618170⟩,
  ⟨3316048,3618133⟩,
  ⟨3316006,3618096⟩,
  ⟨3315965,3618059⟩,
  ⟨3315923,3618022⟩,
  ⟨3315881,3617985⟩,
  ⟨3315840,3617948⟩,
  ⟨3315798,3617911⟩,
  ⟨3315757,3617874⟩,
  ⟨3315715,3617837⟩,
  ⟨3315673,3617800⟩,
  ⟨3315632,3617763⟩,
  ⟨3315590,3617726⟩,
  ⟨3315548,3617689⟩,
  ⟨3315507,3617652⟩,
  ⟨3315465,3617615⟩,
  ⟨3315424,3617578⟩,
  ⟨3315382,3617541⟩,
  ⟨3315340,3617504⟩,
  ⟨3315299,3617467⟩,
  ⟨3315257,3617430⟩,
  ⟨3315216,3617393⟩,
  ⟨3315174,3617356⟩,
  ⟨3315132,3617319⟩,
  ⟨3315091,3617283⟩,
  ⟨3315049,3617246⟩,
  ⟨3315008,3617209⟩,
  ⟨3314966,3617172⟩,
  ⟨3314924,3617135⟩
]

theorem screenA230300Block13984_14016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13984 screenA230300Boundary14016 screenA230300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 13984 screenA230300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14016_14048 : List CellEndpoint := [
  ⟨3314883,3617098⟩,
  ⟨3314841,3617061⟩,
  ⟨3314800,3617024⟩,
  ⟨3314758,3616987⟩,
  ⟨3314717,3616950⟩,
  ⟨3314675,3616913⟩,
  ⟨3314633,3616876⟩,
  ⟨3314592,3616839⟩,
  ⟨3314550,3616802⟩,
  ⟨3314509,3616765⟩,
  ⟨3314467,3616728⟩,
  ⟨3314426,3616691⟩,
  ⟨3314384,3616655⟩,
  ⟨3314342,3616618⟩,
  ⟨3314301,3616581⟩,
  ⟨3314259,3616544⟩,
  ⟨3314218,3616507⟩,
  ⟨3314176,3616470⟩,
  ⟨3314135,3616433⟩,
  ⟨3314093,3616396⟩,
  ⟨3314052,3616359⟩,
  ⟨3314010,3616322⟩,
  ⟨3313969,3616285⟩,
  ⟨3313927,3616249⟩,
  ⟨3313886,3616212⟩,
  ⟨3313844,3616175⟩,
  ⟨3313802,3616138⟩,
  ⟨3313761,3616101⟩,
  ⟨3313719,3616064⟩,
  ⟨3313678,3616027⟩,
  ⟨3313636,3615990⟩,
  ⟨3313595,3615953⟩
]

theorem screenA230300Block14016_14048 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14016 screenA230300Boundary14048 screenA230300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14016 screenA230300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14048_14080 : List CellEndpoint := [
  ⟨3313553,3615917⟩,
  ⟨3313512,3615880⟩,
  ⟨3313470,3615843⟩,
  ⟨3313429,3615806⟩,
  ⟨3313387,3615769⟩,
  ⟨3313346,3615732⟩,
  ⟨3313304,3615695⟩,
  ⟨3313263,3615658⟩,
  ⟨3313221,3615622⟩,
  ⟨3313180,3615585⟩,
  ⟨3313138,3615548⟩,
  ⟨3313097,3615511⟩,
  ⟨3313055,3615474⟩,
  ⟨3313014,3615437⟩,
  ⟨3312973,3615401⟩,
  ⟨3312931,3615364⟩,
  ⟨3312890,3615327⟩,
  ⟨3312848,3615290⟩,
  ⟨3312807,3615253⟩,
  ⟨3312765,3615216⟩,
  ⟨3312724,3615180⟩,
  ⟨3312682,3615143⟩,
  ⟨3312641,3615106⟩,
  ⟨3312599,3615069⟩,
  ⟨3312558,3615032⟩,
  ⟨3312516,3614995⟩,
  ⟨3312475,3614959⟩,
  ⟨3312434,3614922⟩,
  ⟨3312392,3614885⟩,
  ⟨3312351,3614848⟩,
  ⟨3312309,3614811⟩,
  ⟨3312268,3614775⟩
]

theorem screenA230300Block14048_14080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14048 screenA230300Boundary14080 screenA230300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14048 screenA230300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14080_14112 : List CellEndpoint := [
  ⟨3312226,3614738⟩,
  ⟨3312185,3614701⟩,
  ⟨3312144,3614664⟩,
  ⟨3312102,3614627⟩,
  ⟨3312061,3614591⟩,
  ⟨3312019,3614554⟩,
  ⟨3311978,3614517⟩,
  ⟨3311936,3614480⟩,
  ⟨3311895,3614443⟩,
  ⟨3311854,3614407⟩,
  ⟨3311812,3614370⟩,
  ⟨3311771,3614333⟩,
  ⟨3311729,3614296⟩,
  ⟨3311688,3614260⟩,
  ⟨3311647,3614223⟩,
  ⟨3311605,3614186⟩,
  ⟨3311564,3614149⟩,
  ⟨3311522,3614112⟩,
  ⟨3311481,3614076⟩,
  ⟨3311440,3614039⟩,
  ⟨3311398,3614002⟩,
  ⟨3311357,3613965⟩,
  ⟨3311315,3613929⟩,
  ⟨3311274,3613892⟩,
  ⟨3311233,3613855⟩,
  ⟨3311191,3613818⟩,
  ⟨3311150,3613782⟩,
  ⟨3311108,3613745⟩,
  ⟨3311067,3613708⟩,
  ⟨3311026,3613671⟩,
  ⟨3310984,3613635⟩,
  ⟨3310943,3613598⟩
]

theorem screenA230300Block14080_14112 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14080 screenA230300Boundary14112 screenA230300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14080 screenA230300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14112_14144 : List CellEndpoint := [
  ⟨3310902,3613561⟩,
  ⟨3310860,3613525⟩,
  ⟨3310819,3613488⟩,
  ⟨3310778,3613451⟩,
  ⟨3310736,3613414⟩,
  ⟨3310695,3613378⟩,
  ⟨3310653,3613341⟩,
  ⟨3310612,3613304⟩,
  ⟨3310571,3613267⟩,
  ⟨3310529,3613231⟩,
  ⟨3310488,3613194⟩,
  ⟨3310447,3613157⟩,
  ⟨3310405,3613121⟩,
  ⟨3310364,3613084⟩,
  ⟨3310323,3613047⟩,
  ⟨3310281,3613011⟩,
  ⟨3310240,3612974⟩,
  ⟨3310199,3612937⟩,
  ⟨3310157,3612900⟩,
  ⟨3310116,3612864⟩,
  ⟨3310075,3612827⟩,
  ⟨3310033,3612790⟩,
  ⟨3309992,3612754⟩,
  ⟨3309951,3612717⟩,
  ⟨3309909,3612680⟩,
  ⟨3309868,3612644⟩,
  ⟨3309827,3612607⟩,
  ⟨3309786,3612570⟩,
  ⟨3309744,3612534⟩,
  ⟨3309703,3612497⟩,
  ⟨3309662,3612460⟩,
  ⟨3309620,3612424⟩
]

theorem screenA230300Block14112_14144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14112 screenA230300Boundary14144 screenA230300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14112 screenA230300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14144_14176 : List CellEndpoint := [
  ⟨3309579,3612387⟩,
  ⟨3309538,3612350⟩,
  ⟨3309497,3612314⟩,
  ⟨3309455,3612277⟩,
  ⟨3309414,3612240⟩,
  ⟨3309373,3612204⟩,
  ⟨3309331,3612167⟩,
  ⟨3309290,3612131⟩,
  ⟨3309249,3612094⟩,
  ⟨3309208,3612057⟩,
  ⟨3309166,3612021⟩,
  ⟨3309125,3611984⟩,
  ⟨3309084,3611947⟩,
  ⟨3309042,3611911⟩,
  ⟨3309001,3611874⟩,
  ⟨3308960,3611837⟩,
  ⟨3308919,3611801⟩,
  ⟨3308877,3611764⟩,
  ⟨3308836,3611728⟩,
  ⟨3308795,3611691⟩,
  ⟨3308754,3611654⟩,
  ⟨3308712,3611618⟩,
  ⟨3308671,3611581⟩,
  ⟨3308630,3611545⟩,
  ⟨3308589,3611508⟩,
  ⟨3308547,3611471⟩,
  ⟨3308506,3611435⟩,
  ⟨3308465,3611398⟩,
  ⟨3308424,3611362⟩,
  ⟨3308382,3611325⟩,
  ⟨3308341,3611288⟩,
  ⟨3308300,3611252⟩
]

theorem screenA230300Block14144_14176 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14144 screenA230300Boundary14176 screenA230300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14144 screenA230300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14176_14208 : List CellEndpoint := [
  ⟨3308259,3611215⟩,
  ⟨3308217,3611179⟩,
  ⟨3308176,3611142⟩,
  ⟨3308135,3611105⟩,
  ⟨3308094,3611069⟩,
  ⟨3308053,3611032⟩,
  ⟨3308011,3610996⟩,
  ⟨3307970,3610959⟩,
  ⟨3307929,3610923⟩,
  ⟨3307888,3610886⟩,
  ⟨3307847,3610850⟩,
  ⟨3307805,3610813⟩,
  ⟨3307764,3610776⟩,
  ⟨3307723,3610740⟩,
  ⟨3307682,3610703⟩,
  ⟨3307641,3610667⟩,
  ⟨3307599,3610630⟩,
  ⟨3307558,3610594⟩,
  ⟨3307517,3610557⟩,
  ⟨3307476,3610521⟩,
  ⟨3307435,3610484⟩,
  ⟨3307393,3610447⟩,
  ⟨3307352,3610411⟩,
  ⟨3307311,3610374⟩,
  ⟨3307270,3610338⟩,
  ⟨3307229,3610301⟩,
  ⟨3307188,3610265⟩,
  ⟨3307146,3610228⟩,
  ⟨3307105,3610192⟩,
  ⟨3307064,3610155⟩,
  ⟨3307023,3610119⟩,
  ⟨3306982,3610082⟩
]

theorem screenA230300Block14176_14208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14176 screenA230300Boundary14208 screenA230300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14176 screenA230300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14208_14240 : List CellEndpoint := [
  ⟨3306941,3610046⟩,
  ⟨3306900,3610009⟩,
  ⟨3306858,3609973⟩,
  ⟨3306817,3609936⟩,
  ⟨3306776,3609900⟩,
  ⟨3306735,3609863⟩,
  ⟨3306694,3609827⟩,
  ⟨3306653,3609790⟩,
  ⟨3306612,3609754⟩,
  ⟨3306570,3609717⟩,
  ⟨3306529,3609681⟩,
  ⟨3306488,3609644⟩,
  ⟨3306447,3609608⟩,
  ⟨3306406,3609571⟩,
  ⟨3306365,3609535⟩,
  ⟨3306324,3609498⟩,
  ⟨3306282,3609462⟩,
  ⟨3306241,3609425⟩,
  ⟨3306200,3609389⟩,
  ⟨3306159,3609352⟩,
  ⟨3306118,3609316⟩,
  ⟨3306077,3609279⟩,
  ⟨3306036,3609243⟩,
  ⟨3305995,3609207⟩,
  ⟨3305954,3609170⟩,
  ⟨3305912,3609134⟩,
  ⟨3305871,3609097⟩,
  ⟨3305830,3609061⟩,
  ⟨3305789,3609024⟩,
  ⟨3305748,3608988⟩,
  ⟨3305707,3608951⟩,
  ⟨3305666,3608915⟩
]

theorem screenA230300Block14208_14240 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14208 screenA230300Boundary14240 screenA230300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14208 screenA230300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14240_14272 : List CellEndpoint := [
  ⟨3305625,3608878⟩,
  ⟨3305584,3608842⟩,
  ⟨3305543,3608806⟩,
  ⟨3305502,3608769⟩,
  ⟨3305460,3608733⟩,
  ⟨3305419,3608696⟩,
  ⟨3305378,3608660⟩,
  ⟨3305337,3608623⟩,
  ⟨3305296,3608587⟩,
  ⟨3305255,3608551⟩,
  ⟨3305214,3608514⟩,
  ⟨3305173,3608478⟩,
  ⟨3305132,3608441⟩,
  ⟨3305091,3608405⟩,
  ⟨3305050,3608369⟩,
  ⟨3305009,3608332⟩,
  ⟨3304968,3608296⟩,
  ⟨3304927,3608259⟩,
  ⟨3304886,3608223⟩,
  ⟨3304845,3608186⟩,
  ⟨3304803,3608150⟩,
  ⟨3304762,3608114⟩,
  ⟨3304721,3608077⟩,
  ⟨3304680,3608041⟩,
  ⟨3304639,3608005⟩,
  ⟨3304598,3607968⟩,
  ⟨3304557,3607932⟩,
  ⟨3304516,3607895⟩,
  ⟨3304475,3607859⟩,
  ⟨3304434,3607823⟩,
  ⟨3304393,3607786⟩,
  ⟨3304352,3607750⟩
]

theorem screenA230300Block14240_14272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14240 screenA230300Boundary14272 screenA230300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14240 screenA230300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14272_14304 : List CellEndpoint := [
  ⟨3304311,3607714⟩,
  ⟨3304270,3607677⟩,
  ⟨3304229,3607641⟩,
  ⟨3304188,3607604⟩,
  ⟨3304147,3607568⟩,
  ⟨3304106,3607532⟩,
  ⟨3304065,3607495⟩,
  ⟨3304024,3607459⟩,
  ⟨3303983,3607423⟩,
  ⟨3303942,3607386⟩,
  ⟨3303901,3607350⟩,
  ⟨3303860,3607314⟩,
  ⟨3303819,3607277⟩,
  ⟨3303778,3607241⟩,
  ⟨3303737,3607205⟩,
  ⟨3303696,3607168⟩,
  ⟨3303655,3607132⟩,
  ⟨3303614,3607096⟩,
  ⟨3303573,3607059⟩,
  ⟨3303532,3607023⟩,
  ⟨3303491,3606987⟩,
  ⟨3303450,3606950⟩,
  ⟨3303409,3606914⟩,
  ⟨3303368,3606878⟩,
  ⟨3303327,3606841⟩,
  ⟨3303287,3606805⟩,
  ⟨3303246,3606769⟩,
  ⟨3303205,3606732⟩,
  ⟨3303164,3606696⟩,
  ⟨3303123,3606660⟩,
  ⟨3303082,3606623⟩,
  ⟨3303041,3606587⟩
]

theorem screenA230300Block14272_14304 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14272 screenA230300Boundary14304 screenA230300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14272 screenA230300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14304_14336 : List CellEndpoint := [
  ⟨3303000,3606551⟩,
  ⟨3302959,3606515⟩,
  ⟨3302918,3606478⟩,
  ⟨3302877,3606442⟩,
  ⟨3302836,3606406⟩,
  ⟨3302795,3606369⟩,
  ⟨3302754,3606333⟩,
  ⟨3302713,3606297⟩,
  ⟨3302672,3606261⟩,
  ⟨3302631,3606224⟩,
  ⟨3302590,3606188⟩,
  ⟨3302550,3606152⟩,
  ⟨3302509,3606115⟩,
  ⟨3302468,3606079⟩,
  ⟨3302427,3606043⟩,
  ⟨3302386,3606007⟩,
  ⟨3302345,3605970⟩,
  ⟨3302304,3605934⟩,
  ⟨3302263,3605898⟩,
  ⟨3302222,3605862⟩,
  ⟨3302181,3605825⟩,
  ⟨3302140,3605789⟩,
  ⟨3302100,3605753⟩,
  ⟨3302059,3605717⟩,
  ⟨3302018,3605680⟩,
  ⟨3301977,3605644⟩,
  ⟨3301936,3605608⟩,
  ⟨3301895,3605572⟩,
  ⟨3301854,3605535⟩,
  ⟨3301813,3605499⟩,
  ⟨3301772,3605463⟩,
  ⟨3301732,3605427⟩
]

theorem screenA230300Block14304_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14304 screenA230300Boundary14336 screenA230300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14304 screenA230300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows13824_13888 : List CellEndpoint := screenA230300Rows13824_13856++screenA230300Rows13856_13888
theorem screenA230300Block13824_13888 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13824 screenA230300Boundary13888 screenA230300Rows13824_13888 :=
  screenA230300Block13824_13856.append screenA230300Block13856_13888

def screenA230300Rows13888_13952 : List CellEndpoint := screenA230300Rows13888_13920++screenA230300Rows13920_13952
theorem screenA230300Block13888_13952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13888 screenA230300Boundary13952 screenA230300Rows13888_13952 :=
  screenA230300Block13888_13920.append screenA230300Block13920_13952

def screenA230300Rows13824_13952 : List CellEndpoint := screenA230300Rows13824_13888++screenA230300Rows13888_13952
theorem screenA230300Block13824_13952 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13824 screenA230300Boundary13952 screenA230300Rows13824_13952 :=
  screenA230300Block13824_13888.append screenA230300Block13888_13952

def screenA230300Rows13952_14016 : List CellEndpoint := screenA230300Rows13952_13984++screenA230300Rows13984_14016
theorem screenA230300Block13952_14016 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13952 screenA230300Boundary14016 screenA230300Rows13952_14016 :=
  screenA230300Block13952_13984.append screenA230300Block13984_14016

def screenA230300Rows14016_14080 : List CellEndpoint := screenA230300Rows14016_14048++screenA230300Rows14048_14080
theorem screenA230300Block14016_14080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14016 screenA230300Boundary14080 screenA230300Rows14016_14080 :=
  screenA230300Block14016_14048.append screenA230300Block14048_14080

def screenA230300Rows13952_14080 : List CellEndpoint := screenA230300Rows13952_14016++screenA230300Rows14016_14080
theorem screenA230300Block13952_14080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13952 screenA230300Boundary14080 screenA230300Rows13952_14080 :=
  screenA230300Block13952_14016.append screenA230300Block14016_14080

def screenA230300Rows13824_14080 : List CellEndpoint := screenA230300Rows13824_13952++screenA230300Rows13952_14080
theorem screenA230300Block13824_14080 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13824 screenA230300Boundary14080 screenA230300Rows13824_14080 :=
  screenA230300Block13824_13952.append screenA230300Block13952_14080

def screenA230300Rows14080_14144 : List CellEndpoint := screenA230300Rows14080_14112++screenA230300Rows14112_14144
theorem screenA230300Block14080_14144 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14080 screenA230300Boundary14144 screenA230300Rows14080_14144 :=
  screenA230300Block14080_14112.append screenA230300Block14112_14144

def screenA230300Rows14144_14208 : List CellEndpoint := screenA230300Rows14144_14176++screenA230300Rows14176_14208
theorem screenA230300Block14144_14208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14144 screenA230300Boundary14208 screenA230300Rows14144_14208 :=
  screenA230300Block14144_14176.append screenA230300Block14176_14208

def screenA230300Rows14080_14208 : List CellEndpoint := screenA230300Rows14080_14144++screenA230300Rows14144_14208
theorem screenA230300Block14080_14208 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14080 screenA230300Boundary14208 screenA230300Rows14080_14208 :=
  screenA230300Block14080_14144.append screenA230300Block14144_14208

def screenA230300Rows14208_14272 : List CellEndpoint := screenA230300Rows14208_14240++screenA230300Rows14240_14272
theorem screenA230300Block14208_14272 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14208 screenA230300Boundary14272 screenA230300Rows14208_14272 :=
  screenA230300Block14208_14240.append screenA230300Block14240_14272

def screenA230300Rows14272_14336 : List CellEndpoint := screenA230300Rows14272_14304++screenA230300Rows14304_14336
theorem screenA230300Block14272_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14272 screenA230300Boundary14336 screenA230300Rows14272_14336 :=
  screenA230300Block14272_14304.append screenA230300Block14304_14336

def screenA230300Rows14208_14336 : List CellEndpoint := screenA230300Rows14208_14272++screenA230300Rows14272_14336
theorem screenA230300Block14208_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14208 screenA230300Boundary14336 screenA230300Rows14208_14336 :=
  screenA230300Block14208_14272.append screenA230300Block14272_14336

def screenA230300Rows14080_14336 : List CellEndpoint := screenA230300Rows14080_14208++screenA230300Rows14208_14336
theorem screenA230300Block14080_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14080 screenA230300Boundary14336 screenA230300Rows14080_14336 :=
  screenA230300Block14080_14208.append screenA230300Block14208_14336

def screenA230300Rows13824_14336 : List CellEndpoint := screenA230300Rows13824_14080++screenA230300Rows14080_14336
theorem screenA230300Block13824_14336 : GridCertificateBlock screenA230300Parameters screenA230300Boundary13824 screenA230300Boundary14336 screenA230300Rows13824_14336 :=
  screenA230300Block13824_14080.append screenA230300Block14080_14336

end V8.RealModel.ScreenGrid
