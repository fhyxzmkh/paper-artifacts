import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows13824_13856 : List CellEndpoint := [
  ⟨3448244,3739698⟩,
  ⟨3448204,3739661⟩,
  ⟨3448163,3739625⟩,
  ⟨3448123,3739589⟩,
  ⟨3448082,3739552⟩,
  ⟨3448042,3739516⟩,
  ⟨3448001,3739480⟩,
  ⟨3447961,3739443⟩,
  ⟨3447921,3739407⟩,
  ⟨3447880,3739371⟩,
  ⟨3447840,3739334⟩,
  ⟨3447799,3739298⟩,
  ⟨3447759,3739261⟩,
  ⟨3447718,3739225⟩,
  ⟨3447678,3739189⟩,
  ⟨3447637,3739152⟩,
  ⟨3447597,3739116⟩,
  ⟨3447556,3739080⟩,
  ⟨3447516,3739043⟩,
  ⟨3447475,3739007⟩,
  ⟨3447435,3738971⟩,
  ⟨3447394,3738935⟩,
  ⟨3447354,3738898⟩,
  ⟨3447313,3738862⟩,
  ⟨3447273,3738826⟩,
  ⟨3447232,3738789⟩,
  ⟨3447192,3738753⟩,
  ⟨3447152,3738717⟩,
  ⟨3447111,3738680⟩,
  ⟨3447071,3738644⟩,
  ⟨3447030,3738608⟩,
  ⟨3446990,3738571⟩
]

theorem screenA353500Block13824_13856 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13824 screenA353500Boundary13856 screenA353500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13824 screenA353500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13856_13888 : List CellEndpoint := [
  ⟨3446949,3738535⟩,
  ⟨3446909,3738499⟩,
  ⟨3446868,3738463⟩,
  ⟨3446828,3738426⟩,
  ⟨3446788,3738390⟩,
  ⟨3446747,3738354⟩,
  ⟨3446707,3738317⟩,
  ⟨3446666,3738281⟩,
  ⟨3446626,3738245⟩,
  ⟨3446585,3738209⟩,
  ⟨3446545,3738172⟩,
  ⟨3446505,3738136⟩,
  ⟨3446464,3738100⟩,
  ⟨3446424,3738064⟩,
  ⟨3446383,3738027⟩,
  ⟨3446343,3737991⟩,
  ⟨3446303,3737955⟩,
  ⟨3446262,3737918⟩,
  ⟨3446222,3737882⟩,
  ⟨3446181,3737846⟩,
  ⟨3446141,3737810⟩,
  ⟨3446101,3737773⟩,
  ⟨3446060,3737737⟩,
  ⟨3446020,3737701⟩,
  ⟨3445979,3737665⟩,
  ⟨3445939,3737628⟩,
  ⟨3445899,3737592⟩,
  ⟨3445858,3737556⟩,
  ⟨3445818,3737520⟩,
  ⟨3445778,3737484⟩,
  ⟨3445737,3737447⟩,
  ⟨3445697,3737411⟩
]

theorem screenA353500Block13856_13888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13856 screenA353500Boundary13888 screenA353500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13856 screenA353500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13888_13920 : List CellEndpoint := [
  ⟨3445656,3737375⟩,
  ⟨3445616,3737339⟩,
  ⟨3445576,3737302⟩,
  ⟨3445535,3737266⟩,
  ⟨3445495,3737230⟩,
  ⟨3445455,3737194⟩,
  ⟨3445414,3737158⟩,
  ⟨3445374,3737121⟩,
  ⟨3445334,3737085⟩,
  ⟨3445293,3737049⟩,
  ⟨3445253,3737013⟩,
  ⟨3445213,3736977⟩,
  ⟨3445172,3736940⟩,
  ⟨3445132,3736904⟩,
  ⟨3445092,3736868⟩,
  ⟨3445051,3736832⟩,
  ⟨3445011,3736796⟩,
  ⟨3444971,3736759⟩,
  ⟨3444930,3736723⟩,
  ⟨3444890,3736687⟩,
  ⟨3444850,3736651⟩,
  ⟨3444809,3736615⟩,
  ⟨3444769,3736579⟩,
  ⟨3444729,3736542⟩,
  ⟨3444688,3736506⟩,
  ⟨3444648,3736470⟩,
  ⟨3444608,3736434⟩,
  ⟨3444567,3736398⟩,
  ⟨3444527,3736362⟩,
  ⟨3444487,3736325⟩,
  ⟨3444446,3736289⟩,
  ⟨3444406,3736253⟩
]

theorem screenA353500Block13888_13920 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13888 screenA353500Boundary13920 screenA353500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13888 screenA353500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13920_13952 : List CellEndpoint := [
  ⟨3444366,3736217⟩,
  ⟨3444326,3736181⟩,
  ⟨3444285,3736145⟩,
  ⟨3444245,3736109⟩,
  ⟨3444205,3736072⟩,
  ⟨3444164,3736036⟩,
  ⟨3444124,3736000⟩,
  ⟨3444084,3735964⟩,
  ⟨3444044,3735928⟩,
  ⟨3444003,3735892⟩,
  ⟨3443963,3735856⟩,
  ⟨3443923,3735820⟩,
  ⟨3443882,3735783⟩,
  ⟨3443842,3735747⟩,
  ⟨3443802,3735711⟩,
  ⟨3443762,3735675⟩,
  ⟨3443721,3735639⟩,
  ⟨3443681,3735603⟩,
  ⟨3443641,3735567⟩,
  ⟨3443601,3735531⟩,
  ⟨3443560,3735495⟩,
  ⟨3443520,3735458⟩,
  ⟨3443480,3735422⟩,
  ⟨3443440,3735386⟩,
  ⟨3443399,3735350⟩,
  ⟨3443359,3735314⟩,
  ⟨3443319,3735278⟩,
  ⟨3443279,3735242⟩,
  ⟨3443238,3735206⟩,
  ⟨3443198,3735170⟩,
  ⟨3443158,3735134⟩,
  ⟨3443118,3735098⟩
]

theorem screenA353500Block13920_13952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13920 screenA353500Boundary13952 screenA353500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13920 screenA353500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13952_13984 : List CellEndpoint := [
  ⟨3443078,3735061⟩,
  ⟨3443037,3735025⟩,
  ⟨3442997,3734989⟩,
  ⟨3442957,3734953⟩,
  ⟨3442917,3734917⟩,
  ⟨3442876,3734881⟩,
  ⟨3442836,3734845⟩,
  ⟨3442796,3734809⟩,
  ⟨3442756,3734773⟩,
  ⟨3442716,3734737⟩,
  ⟨3442675,3734701⟩,
  ⟨3442635,3734665⟩,
  ⟨3442595,3734629⟩,
  ⟨3442555,3734593⟩,
  ⟨3442515,3734557⟩,
  ⟨3442474,3734521⟩,
  ⟨3442434,3734485⟩,
  ⟨3442394,3734449⟩,
  ⟨3442354,3734412⟩,
  ⟨3442314,3734376⟩,
  ⟨3442274,3734340⟩,
  ⟨3442233,3734304⟩,
  ⟨3442193,3734268⟩,
  ⟨3442153,3734232⟩,
  ⟨3442113,3734196⟩,
  ⟨3442073,3734160⟩,
  ⟨3442032,3734124⟩,
  ⟨3441992,3734088⟩,
  ⟨3441952,3734052⟩,
  ⟨3441912,3734016⟩,
  ⟨3441872,3733980⟩,
  ⟨3441832,3733944⟩
]

theorem screenA353500Block13952_13984 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13952 screenA353500Boundary13984 screenA353500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13952 screenA353500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13984_14016 : List CellEndpoint := [
  ⟨3441792,3733908⟩,
  ⟨3441751,3733872⟩,
  ⟨3441711,3733836⟩,
  ⟨3441671,3733800⟩,
  ⟨3441631,3733764⟩,
  ⟨3441591,3733728⟩,
  ⟨3441551,3733692⟩,
  ⟨3441511,3733656⟩,
  ⟨3441470,3733620⟩,
  ⟨3441430,3733584⟩,
  ⟨3441390,3733548⟩,
  ⟨3441350,3733512⟩,
  ⟨3441310,3733476⟩,
  ⟨3441270,3733440⟩,
  ⟨3441230,3733404⟩,
  ⟨3441190,3733368⟩,
  ⟨3441149,3733333⟩,
  ⟨3441109,3733297⟩,
  ⟨3441069,3733261⟩,
  ⟨3441029,3733225⟩,
  ⟨3440989,3733189⟩,
  ⟨3440949,3733153⟩,
  ⟨3440909,3733117⟩,
  ⟨3440869,3733081⟩,
  ⟨3440829,3733045⟩,
  ⟨3440788,3733009⟩,
  ⟨3440748,3732973⟩,
  ⟨3440708,3732937⟩,
  ⟨3440668,3732901⟩,
  ⟨3440628,3732865⟩,
  ⟨3440588,3732829⟩,
  ⟨3440548,3732793⟩
]

theorem screenA353500Block13984_14016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13984 screenA353500Boundary14016 screenA353500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 13984 screenA353500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14016_14048 : List CellEndpoint := [
  ⟨3440508,3732757⟩,
  ⟨3440468,3732721⟩,
  ⟨3440428,3732685⟩,
  ⟨3440388,3732650⟩,
  ⟨3440347,3732614⟩,
  ⟨3440307,3732578⟩,
  ⟨3440267,3732542⟩,
  ⟨3440227,3732506⟩,
  ⟨3440187,3732470⟩,
  ⟨3440147,3732434⟩,
  ⟨3440107,3732398⟩,
  ⟨3440067,3732362⟩,
  ⟨3440027,3732326⟩,
  ⟨3439987,3732290⟩,
  ⟨3439947,3732255⟩,
  ⟨3439907,3732219⟩,
  ⟨3439867,3732183⟩,
  ⟨3439827,3732147⟩,
  ⟨3439787,3732111⟩,
  ⟨3439747,3732075⟩,
  ⟨3439707,3732039⟩,
  ⟨3439667,3732003⟩,
  ⟨3439626,3731967⟩,
  ⟨3439586,3731932⟩,
  ⟨3439546,3731896⟩,
  ⟨3439506,3731860⟩,
  ⟨3439466,3731824⟩,
  ⟨3439426,3731788⟩,
  ⟨3439386,3731752⟩,
  ⟨3439346,3731716⟩,
  ⟨3439306,3731680⟩,
  ⟨3439266,3731645⟩
]

theorem screenA353500Block14016_14048 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14016 screenA353500Boundary14048 screenA353500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14016 screenA353500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14048_14080 : List CellEndpoint := [
  ⟨3439226,3731609⟩,
  ⟨3439186,3731573⟩,
  ⟨3439146,3731537⟩,
  ⟨3439106,3731501⟩,
  ⟨3439066,3731465⟩,
  ⟨3439026,3731429⟩,
  ⟨3438986,3731394⟩,
  ⟨3438946,3731358⟩,
  ⟨3438906,3731322⟩,
  ⟨3438866,3731286⟩,
  ⟨3438826,3731250⟩,
  ⟨3438786,3731214⟩,
  ⟨3438746,3731179⟩,
  ⟨3438706,3731143⟩,
  ⟨3438666,3731107⟩,
  ⟨3438626,3731071⟩,
  ⟨3438586,3731035⟩,
  ⟨3438546,3730999⟩,
  ⟨3438506,3730964⟩,
  ⟨3438466,3730928⟩,
  ⟨3438426,3730892⟩,
  ⟨3438386,3730856⟩,
  ⟨3438346,3730820⟩,
  ⟨3438306,3730785⟩,
  ⟨3438267,3730749⟩,
  ⟨3438227,3730713⟩,
  ⟨3438187,3730677⟩,
  ⟨3438147,3730641⟩,
  ⟨3438107,3730606⟩,
  ⟨3438067,3730570⟩,
  ⟨3438027,3730534⟩,
  ⟨3437987,3730498⟩
]

theorem screenA353500Block14048_14080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14048 screenA353500Boundary14080 screenA353500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14048 screenA353500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14080_14112 : List CellEndpoint := [
  ⟨3437947,3730462⟩,
  ⟨3437907,3730427⟩,
  ⟨3437867,3730391⟩,
  ⟨3437827,3730355⟩,
  ⟨3437787,3730319⟩,
  ⟨3437747,3730284⟩,
  ⟨3437707,3730248⟩,
  ⟨3437667,3730212⟩,
  ⟨3437627,3730176⟩,
  ⟨3437588,3730140⟩,
  ⟨3437548,3730105⟩,
  ⟨3437508,3730069⟩,
  ⟨3437468,3730033⟩,
  ⟨3437428,3729997⟩,
  ⟨3437388,3729962⟩,
  ⟨3437348,3729926⟩,
  ⟨3437308,3729890⟩,
  ⟨3437268,3729854⟩,
  ⟨3437228,3729819⟩,
  ⟨3437188,3729783⟩,
  ⟨3437149,3729747⟩,
  ⟨3437109,3729711⟩,
  ⟨3437069,3729676⟩,
  ⟨3437029,3729640⟩,
  ⟨3436989,3729604⟩,
  ⟨3436949,3729569⟩,
  ⟨3436909,3729533⟩,
  ⟨3436869,3729497⟩,
  ⟨3436829,3729461⟩,
  ⟨3436790,3729426⟩,
  ⟨3436750,3729390⟩,
  ⟨3436710,3729354⟩
]

theorem screenA353500Block14080_14112 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14080 screenA353500Boundary14112 screenA353500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14080 screenA353500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14112_14144 : List CellEndpoint := [
  ⟨3436670,3729318⟩,
  ⟨3436630,3729283⟩,
  ⟨3436590,3729247⟩,
  ⟨3436550,3729211⟩,
  ⟨3436510,3729176⟩,
  ⟨3436471,3729140⟩,
  ⟨3436431,3729104⟩,
  ⟨3436391,3729069⟩,
  ⟨3436351,3729033⟩,
  ⟨3436311,3728997⟩,
  ⟨3436271,3728961⟩,
  ⟨3436231,3728926⟩,
  ⟨3436192,3728890⟩,
  ⟨3436152,3728854⟩,
  ⟨3436112,3728819⟩,
  ⟨3436072,3728783⟩,
  ⟨3436032,3728747⟩,
  ⟨3435992,3728712⟩,
  ⟨3435953,3728676⟩,
  ⟨3435913,3728640⟩,
  ⟨3435873,3728605⟩,
  ⟨3435833,3728569⟩,
  ⟨3435793,3728533⟩,
  ⟨3435754,3728498⟩,
  ⟨3435714,3728462⟩,
  ⟨3435674,3728426⟩,
  ⟨3435634,3728391⟩,
  ⟨3435594,3728355⟩,
  ⟨3435554,3728319⟩,
  ⟨3435515,3728284⟩,
  ⟨3435475,3728248⟩,
  ⟨3435435,3728212⟩
]

theorem screenA353500Block14112_14144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14112 screenA353500Boundary14144 screenA353500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14112 screenA353500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14144_14176 : List CellEndpoint := [
  ⟨3435395,3728177⟩,
  ⟨3435355,3728141⟩,
  ⟨3435316,3728105⟩,
  ⟨3435276,3728070⟩,
  ⟨3435236,3728034⟩,
  ⟨3435196,3727999⟩,
  ⟨3435156,3727963⟩,
  ⟨3435117,3727927⟩,
  ⟨3435077,3727892⟩,
  ⟨3435037,3727856⟩,
  ⟨3434997,3727820⟩,
  ⟨3434958,3727785⟩,
  ⟨3434918,3727749⟩,
  ⟨3434878,3727714⟩,
  ⟨3434838,3727678⟩,
  ⟨3434798,3727642⟩,
  ⟨3434759,3727607⟩,
  ⟨3434719,3727571⟩,
  ⟨3434679,3727536⟩,
  ⟨3434639,3727500⟩,
  ⟨3434600,3727464⟩,
  ⟨3434560,3727429⟩,
  ⟨3434520,3727393⟩,
  ⟨3434480,3727358⟩,
  ⟨3434441,3727322⟩,
  ⟨3434401,3727286⟩,
  ⟨3434361,3727251⟩,
  ⟨3434321,3727215⟩,
  ⟨3434282,3727180⟩,
  ⟨3434242,3727144⟩,
  ⟨3434202,3727108⟩,
  ⟨3434162,3727073⟩
]

theorem screenA353500Block14144_14176 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14144 screenA353500Boundary14176 screenA353500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14144 screenA353500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14176_14208 : List CellEndpoint := [
  ⟨3434123,3727037⟩,
  ⟨3434083,3727002⟩,
  ⟨3434043,3726966⟩,
  ⟨3434003,3726931⟩,
  ⟨3433964,3726895⟩,
  ⟨3433924,3726859⟩,
  ⟨3433884,3726824⟩,
  ⟨3433845,3726788⟩,
  ⟨3433805,3726753⟩,
  ⟨3433765,3726717⟩,
  ⟨3433725,3726682⟩,
  ⟨3433686,3726646⟩,
  ⟨3433646,3726611⟩,
  ⟨3433606,3726575⟩,
  ⟨3433567,3726539⟩,
  ⟨3433527,3726504⟩,
  ⟨3433487,3726468⟩,
  ⟨3433447,3726433⟩,
  ⟨3433408,3726397⟩,
  ⟨3433368,3726362⟩,
  ⟨3433328,3726326⟩,
  ⟨3433289,3726291⟩,
  ⟨3433249,3726255⟩,
  ⟨3433209,3726220⟩,
  ⟨3433170,3726184⟩,
  ⟨3433130,3726149⟩,
  ⟨3433090,3726113⟩,
  ⟨3433051,3726078⟩,
  ⟨3433011,3726042⟩,
  ⟨3432971,3726007⟩,
  ⟨3432932,3725971⟩,
  ⟨3432892,3725936⟩
]

theorem screenA353500Block14176_14208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14176 screenA353500Boundary14208 screenA353500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14176 screenA353500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14208_14240 : List CellEndpoint := [
  ⟨3432852,3725900⟩,
  ⟨3432813,3725865⟩,
  ⟨3432773,3725829⟩,
  ⟨3432733,3725794⟩,
  ⟨3432694,3725758⟩,
  ⟨3432654,3725723⟩,
  ⟨3432614,3725687⟩,
  ⟨3432575,3725652⟩,
  ⟨3432535,3725616⟩,
  ⟨3432495,3725581⟩,
  ⟨3432456,3725545⟩,
  ⟨3432416,3725510⟩,
  ⟨3432376,3725474⟩,
  ⟨3432337,3725439⟩,
  ⟨3432297,3725403⟩,
  ⟨3432257,3725368⟩,
  ⟨3432218,3725332⟩,
  ⟨3432178,3725297⟩,
  ⟨3432138,3725261⟩,
  ⟨3432099,3725226⟩,
  ⟨3432059,3725190⟩,
  ⟨3432020,3725155⟩,
  ⟨3431980,3725120⟩,
  ⟨3431940,3725084⟩,
  ⟨3431901,3725049⟩,
  ⟨3431861,3725013⟩,
  ⟨3431822,3724978⟩,
  ⟨3431782,3724942⟩,
  ⟨3431742,3724907⟩,
  ⟨3431703,3724871⟩,
  ⟨3431663,3724836⟩,
  ⟨3431624,3724801⟩
]

theorem screenA353500Block14208_14240 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14208 screenA353500Boundary14240 screenA353500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14208 screenA353500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14240_14272 : List CellEndpoint := [
  ⟨3431584,3724765⟩,
  ⟨3431544,3724730⟩,
  ⟨3431505,3724694⟩,
  ⟨3431465,3724659⟩,
  ⟨3431426,3724623⟩,
  ⟨3431386,3724588⟩,
  ⟨3431346,3724553⟩,
  ⟨3431307,3724517⟩,
  ⟨3431267,3724482⟩,
  ⟨3431228,3724446⟩,
  ⟨3431188,3724411⟩,
  ⟨3431148,3724376⟩,
  ⟨3431109,3724340⟩,
  ⟨3431069,3724305⟩,
  ⟨3431030,3724269⟩,
  ⟨3430990,3724234⟩,
  ⟨3430951,3724199⟩,
  ⟨3430911,3724163⟩,
  ⟨3430872,3724128⟩,
  ⟨3430832,3724092⟩,
  ⟨3430792,3724057⟩,
  ⟨3430753,3724022⟩,
  ⟨3430713,3723986⟩,
  ⟨3430674,3723951⟩,
  ⟨3430634,3723915⟩,
  ⟨3430595,3723880⟩,
  ⟨3430555,3723845⟩,
  ⟨3430516,3723809⟩,
  ⟨3430476,3723774⟩,
  ⟨3430437,3723739⟩,
  ⟨3430397,3723703⟩,
  ⟨3430357,3723668⟩
]

theorem screenA353500Block14240_14272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14240 screenA353500Boundary14272 screenA353500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14240 screenA353500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14272_14304 : List CellEndpoint := [
  ⟨3430318,3723632⟩,
  ⟨3430278,3723597⟩,
  ⟨3430239,3723562⟩,
  ⟨3430199,3723526⟩,
  ⟨3430160,3723491⟩,
  ⟨3430120,3723456⟩,
  ⟨3430081,3723420⟩,
  ⟨3430041,3723385⟩,
  ⟨3430002,3723350⟩,
  ⟨3429962,3723314⟩,
  ⟨3429923,3723279⟩,
  ⟨3429883,3723244⟩,
  ⟨3429844,3723208⟩,
  ⟨3429804,3723173⟩,
  ⟨3429765,3723138⟩,
  ⟨3429725,3723102⟩,
  ⟨3429686,3723067⟩,
  ⟨3429646,3723032⟩,
  ⟨3429607,3722996⟩,
  ⟨3429567,3722961⟩,
  ⟨3429528,3722926⟩,
  ⟨3429488,3722890⟩,
  ⟨3429449,3722855⟩,
  ⟨3429409,3722820⟩,
  ⟨3429370,3722784⟩,
  ⟨3429330,3722749⟩,
  ⟨3429291,3722714⟩,
  ⟨3429252,3722678⟩,
  ⟨3429212,3722643⟩,
  ⟨3429173,3722608⟩,
  ⟨3429133,3722573⟩,
  ⟨3429094,3722537⟩
]

theorem screenA353500Block14272_14304 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14272 screenA353500Boundary14304 screenA353500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14272 screenA353500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows14304_14336 : List CellEndpoint := [
  ⟨3429054,3722502⟩,
  ⟨3429015,3722467⟩,
  ⟨3428975,3722431⟩,
  ⟨3428936,3722396⟩,
  ⟨3428896,3722361⟩,
  ⟨3428857,3722326⟩,
  ⟨3428818,3722290⟩,
  ⟨3428778,3722255⟩,
  ⟨3428739,3722220⟩,
  ⟨3428699,3722184⟩,
  ⟨3428660,3722149⟩,
  ⟨3428620,3722114⟩,
  ⟨3428581,3722079⟩,
  ⟨3428542,3722043⟩,
  ⟨3428502,3722008⟩,
  ⟨3428463,3721973⟩,
  ⟨3428423,3721938⟩,
  ⟨3428384,3721902⟩,
  ⟨3428344,3721867⟩,
  ⟨3428305,3721832⟩,
  ⟨3428266,3721797⟩,
  ⟨3428226,3721761⟩,
  ⟨3428187,3721726⟩,
  ⟨3428147,3721691⟩,
  ⟨3428108,3721656⟩,
  ⟨3428068,3721620⟩,
  ⟨3428029,3721585⟩,
  ⟨3427990,3721550⟩,
  ⟨3427950,3721515⟩,
  ⟨3427911,3721479⟩,
  ⟨3427871,3721444⟩,
  ⟨3427832,3721409⟩
]

theorem screenA353500Block14304_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14304 screenA353500Boundary14336 screenA353500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 14304 screenA353500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows13824_13888 : List CellEndpoint := screenA353500Rows13824_13856++screenA353500Rows13856_13888
theorem screenA353500Block13824_13888 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13824 screenA353500Boundary13888 screenA353500Rows13824_13888 :=
  screenA353500Block13824_13856.append screenA353500Block13856_13888

def screenA353500Rows13888_13952 : List CellEndpoint := screenA353500Rows13888_13920++screenA353500Rows13920_13952
theorem screenA353500Block13888_13952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13888 screenA353500Boundary13952 screenA353500Rows13888_13952 :=
  screenA353500Block13888_13920.append screenA353500Block13920_13952

def screenA353500Rows13824_13952 : List CellEndpoint := screenA353500Rows13824_13888++screenA353500Rows13888_13952
theorem screenA353500Block13824_13952 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13824 screenA353500Boundary13952 screenA353500Rows13824_13952 :=
  screenA353500Block13824_13888.append screenA353500Block13888_13952

def screenA353500Rows13952_14016 : List CellEndpoint := screenA353500Rows13952_13984++screenA353500Rows13984_14016
theorem screenA353500Block13952_14016 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13952 screenA353500Boundary14016 screenA353500Rows13952_14016 :=
  screenA353500Block13952_13984.append screenA353500Block13984_14016

def screenA353500Rows14016_14080 : List CellEndpoint := screenA353500Rows14016_14048++screenA353500Rows14048_14080
theorem screenA353500Block14016_14080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14016 screenA353500Boundary14080 screenA353500Rows14016_14080 :=
  screenA353500Block14016_14048.append screenA353500Block14048_14080

def screenA353500Rows13952_14080 : List CellEndpoint := screenA353500Rows13952_14016++screenA353500Rows14016_14080
theorem screenA353500Block13952_14080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13952 screenA353500Boundary14080 screenA353500Rows13952_14080 :=
  screenA353500Block13952_14016.append screenA353500Block14016_14080

def screenA353500Rows13824_14080 : List CellEndpoint := screenA353500Rows13824_13952++screenA353500Rows13952_14080
theorem screenA353500Block13824_14080 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13824 screenA353500Boundary14080 screenA353500Rows13824_14080 :=
  screenA353500Block13824_13952.append screenA353500Block13952_14080

def screenA353500Rows14080_14144 : List CellEndpoint := screenA353500Rows14080_14112++screenA353500Rows14112_14144
theorem screenA353500Block14080_14144 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14080 screenA353500Boundary14144 screenA353500Rows14080_14144 :=
  screenA353500Block14080_14112.append screenA353500Block14112_14144

def screenA353500Rows14144_14208 : List CellEndpoint := screenA353500Rows14144_14176++screenA353500Rows14176_14208
theorem screenA353500Block14144_14208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14144 screenA353500Boundary14208 screenA353500Rows14144_14208 :=
  screenA353500Block14144_14176.append screenA353500Block14176_14208

def screenA353500Rows14080_14208 : List CellEndpoint := screenA353500Rows14080_14144++screenA353500Rows14144_14208
theorem screenA353500Block14080_14208 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14080 screenA353500Boundary14208 screenA353500Rows14080_14208 :=
  screenA353500Block14080_14144.append screenA353500Block14144_14208

def screenA353500Rows14208_14272 : List CellEndpoint := screenA353500Rows14208_14240++screenA353500Rows14240_14272
theorem screenA353500Block14208_14272 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14208 screenA353500Boundary14272 screenA353500Rows14208_14272 :=
  screenA353500Block14208_14240.append screenA353500Block14240_14272

def screenA353500Rows14272_14336 : List CellEndpoint := screenA353500Rows14272_14304++screenA353500Rows14304_14336
theorem screenA353500Block14272_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14272 screenA353500Boundary14336 screenA353500Rows14272_14336 :=
  screenA353500Block14272_14304.append screenA353500Block14304_14336

def screenA353500Rows14208_14336 : List CellEndpoint := screenA353500Rows14208_14272++screenA353500Rows14272_14336
theorem screenA353500Block14208_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14208 screenA353500Boundary14336 screenA353500Rows14208_14336 :=
  screenA353500Block14208_14272.append screenA353500Block14272_14336

def screenA353500Rows14080_14336 : List CellEndpoint := screenA353500Rows14080_14208++screenA353500Rows14208_14336
theorem screenA353500Block14080_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary14080 screenA353500Boundary14336 screenA353500Rows14080_14336 :=
  screenA353500Block14080_14208.append screenA353500Block14208_14336

def screenA353500Rows13824_14336 : List CellEndpoint := screenA353500Rows13824_14080++screenA353500Rows14080_14336
theorem screenA353500Block13824_14336 : GridCertificateBlock screenA353500Parameters screenA353500Boundary13824 screenA353500Boundary14336 screenA353500Rows13824_14336 :=
  screenA353500Block13824_14080.append screenA353500Block14080_14336

end V8.RealModel.ScreenGrid
