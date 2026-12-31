import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows12288_12320 : List CellEndpoint := [
  ⟨3630882,3909107⟩,
  ⟨3630838,3909068⟩,
  ⟨3630795,3909029⟩,
  ⟨3630752,3908989⟩,
  ⟨3630709,3908950⟩,
  ⟨3630665,3908911⟩,
  ⟨3630622,3908872⟩,
  ⟨3630579,3908832⟩,
  ⟨3630535,3908793⟩,
  ⟨3630492,3908754⟩,
  ⟨3630449,3908714⟩,
  ⟨3630405,3908675⟩,
  ⟨3630362,3908636⟩,
  ⟨3630319,3908596⟩,
  ⟨3630275,3908557⟩,
  ⟨3630232,3908518⟩,
  ⟨3630189,3908479⟩,
  ⟨3630146,3908439⟩,
  ⟨3630102,3908400⟩,
  ⟨3630059,3908361⟩,
  ⟨3630016,3908322⟩,
  ⟨3629973,3908282⟩,
  ⟨3629929,3908243⟩,
  ⟨3629886,3908204⟩,
  ⟨3629843,3908164⟩,
  ⟨3629799,3908125⟩,
  ⟨3629756,3908086⟩,
  ⟨3629713,3908047⟩,
  ⟨3629670,3908007⟩,
  ⟨3629626,3907968⟩,
  ⟨3629583,3907929⟩,
  ⟨3629540,3907890⟩
]

theorem screenA537900Block12288_12320 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary12320 screenA537900Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12288 screenA537900Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12320_12352 : List CellEndpoint := [
  ⟨3629497,3907851⟩,
  ⟨3629453,3907811⟩,
  ⟨3629410,3907772⟩,
  ⟨3629367,3907733⟩,
  ⟨3629324,3907694⟩,
  ⟨3629281,3907654⟩,
  ⟨3629237,3907615⟩,
  ⟨3629194,3907576⟩,
  ⟨3629151,3907537⟩,
  ⟨3629108,3907498⟩,
  ⟨3629064,3907458⟩,
  ⟨3629021,3907419⟩,
  ⟨3628978,3907380⟩,
  ⟨3628935,3907341⟩,
  ⟨3628892,3907302⟩,
  ⟨3628848,3907262⟩,
  ⟨3628805,3907223⟩,
  ⟨3628762,3907184⟩,
  ⟨3628719,3907145⟩,
  ⟨3628676,3907106⟩,
  ⟨3628632,3907066⟩,
  ⟨3628589,3907027⟩,
  ⟨3628546,3906988⟩,
  ⟨3628503,3906949⟩,
  ⟨3628460,3906910⟩,
  ⟨3628417,3906871⟩,
  ⟨3628373,3906831⟩,
  ⟨3628330,3906792⟩,
  ⟨3628287,3906753⟩,
  ⟨3628244,3906714⟩,
  ⟨3628201,3906675⟩,
  ⟨3628158,3906636⟩
]

theorem screenA537900Block12320_12352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12320 screenA537900Boundary12352 screenA537900Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12320 screenA537900Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12352_12384 : List CellEndpoint := [
  ⟨3628114,3906597⟩,
  ⟨3628071,3906557⟩,
  ⟨3628028,3906518⟩,
  ⟨3627985,3906479⟩,
  ⟨3627942,3906440⟩,
  ⟨3627899,3906401⟩,
  ⟨3627856,3906362⟩,
  ⟨3627812,3906323⟩,
  ⟨3627769,3906283⟩,
  ⟨3627726,3906244⟩,
  ⟨3627683,3906205⟩,
  ⟨3627640,3906166⟩,
  ⟨3627597,3906127⟩,
  ⟨3627554,3906088⟩,
  ⟨3627511,3906049⟩,
  ⟨3627468,3906010⟩,
  ⟨3627424,3905971⟩,
  ⟨3627381,3905932⟩,
  ⟨3627338,3905892⟩,
  ⟨3627295,3905853⟩,
  ⟨3627252,3905814⟩,
  ⟨3627209,3905775⟩,
  ⟨3627166,3905736⟩,
  ⟨3627123,3905697⟩,
  ⟨3627080,3905658⟩,
  ⟨3627037,3905619⟩,
  ⟨3626994,3905580⟩,
  ⟨3626950,3905541⟩,
  ⟨3626907,3905502⟩,
  ⟨3626864,3905463⟩,
  ⟨3626821,3905424⟩,
  ⟨3626778,3905384⟩
]

theorem screenA537900Block12352_12384 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12352 screenA537900Boundary12384 screenA537900Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12352 screenA537900Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12384_12416 : List CellEndpoint := [
  ⟨3626735,3905345⟩,
  ⟨3626692,3905306⟩,
  ⟨3626649,3905267⟩,
  ⟨3626606,3905228⟩,
  ⟨3626563,3905189⟩,
  ⟨3626520,3905150⟩,
  ⟨3626477,3905111⟩,
  ⟨3626434,3905072⟩,
  ⟨3626391,3905033⟩,
  ⟨3626348,3904994⟩,
  ⟨3626305,3904955⟩,
  ⟨3626262,3904916⟩,
  ⟨3626219,3904877⟩,
  ⟨3626176,3904838⟩,
  ⟨3626133,3904799⟩,
  ⟨3626090,3904760⟩,
  ⟨3626046,3904721⟩,
  ⟨3626003,3904682⟩,
  ⟨3625960,3904643⟩,
  ⟨3625917,3904604⟩,
  ⟨3625874,3904565⟩,
  ⟨3625831,3904526⟩,
  ⟨3625788,3904487⟩,
  ⟨3625745,3904448⟩,
  ⟨3625702,3904409⟩,
  ⟨3625659,3904370⟩,
  ⟨3625616,3904331⟩,
  ⟨3625573,3904292⟩,
  ⟨3625530,3904253⟩,
  ⟨3625488,3904214⟩,
  ⟨3625445,3904175⟩,
  ⟨3625402,3904136⟩
]

theorem screenA537900Block12384_12416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12384 screenA537900Boundary12416 screenA537900Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12384 screenA537900Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12416_12448 : List CellEndpoint := [
  ⟨3625359,3904097⟩,
  ⟨3625316,3904058⟩,
  ⟨3625273,3904019⟩,
  ⟨3625230,3903980⟩,
  ⟨3625187,3903941⟩,
  ⟨3625144,3903902⟩,
  ⟨3625101,3903863⟩,
  ⟨3625058,3903825⟩,
  ⟨3625015,3903786⟩,
  ⟨3624972,3903747⟩,
  ⟨3624929,3903708⟩,
  ⟨3624886,3903669⟩,
  ⟨3624843,3903630⟩,
  ⟨3624800,3903591⟩,
  ⟨3624757,3903552⟩,
  ⟨3624714,3903513⟩,
  ⟨3624671,3903474⟩,
  ⟨3624628,3903435⟩,
  ⟨3624585,3903396⟩,
  ⟨3624543,3903357⟩,
  ⟨3624500,3903318⟩,
  ⟨3624457,3903280⟩,
  ⟨3624414,3903241⟩,
  ⟨3624371,3903202⟩,
  ⟨3624328,3903163⟩,
  ⟨3624285,3903124⟩,
  ⟨3624242,3903085⟩,
  ⟨3624199,3903046⟩,
  ⟨3624156,3903007⟩,
  ⟨3624113,3902968⟩,
  ⟨3624071,3902930⟩,
  ⟨3624028,3902891⟩
]

theorem screenA537900Block12416_12448 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12416 screenA537900Boundary12448 screenA537900Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12416 screenA537900Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12448_12480 : List CellEndpoint := [
  ⟨3623985,3902852⟩,
  ⟨3623942,3902813⟩,
  ⟨3623899,3902774⟩,
  ⟨3623856,3902735⟩,
  ⟨3623813,3902696⟩,
  ⟨3623770,3902657⟩,
  ⟨3623728,3902619⟩,
  ⟨3623685,3902580⟩,
  ⟨3623642,3902541⟩,
  ⟨3623599,3902502⟩,
  ⟨3623556,3902463⟩,
  ⟨3623513,3902424⟩,
  ⟨3623470,3902386⟩,
  ⟨3623428,3902347⟩,
  ⟨3623385,3902308⟩,
  ⟨3623342,3902269⟩,
  ⟨3623299,3902230⟩,
  ⟨3623256,3902191⟩,
  ⟨3623213,3902153⟩,
  ⟨3623170,3902114⟩,
  ⟨3623128,3902075⟩,
  ⟨3623085,3902036⟩,
  ⟨3623042,3901997⟩,
  ⟨3622999,3901958⟩,
  ⟨3622956,3901920⟩,
  ⟨3622913,3901881⟩,
  ⟨3622871,3901842⟩,
  ⟨3622828,3901803⟩,
  ⟨3622785,3901764⟩,
  ⟨3622742,3901726⟩,
  ⟨3622699,3901687⟩,
  ⟨3622657,3901648⟩
]

theorem screenA537900Block12448_12480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12448 screenA537900Boundary12480 screenA537900Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12448 screenA537900Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12480_12512 : List CellEndpoint := [
  ⟨3622614,3901609⟩,
  ⟨3622571,3901570⟩,
  ⟨3622528,3901532⟩,
  ⟨3622485,3901493⟩,
  ⟨3622443,3901454⟩,
  ⟨3622400,3901415⟩,
  ⟨3622357,3901377⟩,
  ⟨3622314,3901338⟩,
  ⟨3622271,3901299⟩,
  ⟨3622229,3901260⟩,
  ⟨3622186,3901222⟩,
  ⟨3622143,3901183⟩,
  ⟨3622100,3901144⟩,
  ⟨3622058,3901105⟩,
  ⟨3622015,3901067⟩,
  ⟨3621972,3901028⟩,
  ⟨3621929,3900989⟩,
  ⟨3621887,3900950⟩,
  ⟨3621844,3900912⟩,
  ⟨3621801,3900873⟩,
  ⟨3621758,3900834⟩,
  ⟨3621716,3900795⟩,
  ⟨3621673,3900757⟩,
  ⟨3621630,3900718⟩,
  ⟨3621587,3900679⟩,
  ⟨3621545,3900640⟩,
  ⟨3621502,3900602⟩,
  ⟨3621459,3900563⟩,
  ⟨3621416,3900524⟩,
  ⟨3621374,3900486⟩,
  ⟨3621331,3900447⟩,
  ⟨3621288,3900408⟩
]

theorem screenA537900Block12480_12512 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12480 screenA537900Boundary12512 screenA537900Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12480 screenA537900Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12512_12544 : List CellEndpoint := [
  ⟨3621246,3900370⟩,
  ⟨3621203,3900331⟩,
  ⟨3621160,3900292⟩,
  ⟨3621117,3900253⟩,
  ⟨3621075,3900215⟩,
  ⟨3621032,3900176⟩,
  ⟨3620989,3900137⟩,
  ⟨3620947,3900099⟩,
  ⟨3620904,3900060⟩,
  ⟨3620861,3900021⟩,
  ⟨3620819,3899983⟩,
  ⟨3620776,3899944⟩,
  ⟨3620733,3899905⟩,
  ⟨3620690,3899867⟩,
  ⟨3620648,3899828⟩,
  ⟨3620605,3899789⟩,
  ⟨3620562,3899751⟩,
  ⟨3620520,3899712⟩,
  ⟨3620477,3899673⟩,
  ⟨3620434,3899635⟩,
  ⟨3620392,3899596⟩,
  ⟨3620349,3899558⟩,
  ⟨3620306,3899519⟩,
  ⟨3620264,3899480⟩,
  ⟨3620221,3899442⟩,
  ⟨3620178,3899403⟩,
  ⟨3620136,3899364⟩,
  ⟨3620093,3899326⟩,
  ⟨3620051,3899287⟩,
  ⟨3620008,3899248⟩,
  ⟨3619965,3899210⟩,
  ⟨3619923,3899171⟩
]

theorem screenA537900Block12512_12544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12512 screenA537900Boundary12544 screenA537900Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12512 screenA537900Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12544_12576 : List CellEndpoint := [
  ⟨3619880,3899133⟩,
  ⟨3619837,3899094⟩,
  ⟨3619795,3899055⟩,
  ⟨3619752,3899017⟩,
  ⟨3619710,3898978⟩,
  ⟨3619667,3898940⟩,
  ⟨3619624,3898901⟩,
  ⟨3619582,3898862⟩,
  ⟨3619539,3898824⟩,
  ⟨3619497,3898785⟩,
  ⟨3619454,3898747⟩,
  ⟨3619411,3898708⟩,
  ⟨3619369,3898670⟩,
  ⟨3619326,3898631⟩,
  ⟨3619284,3898592⟩,
  ⟨3619241,3898554⟩,
  ⟨3619198,3898515⟩,
  ⟨3619156,3898477⟩,
  ⟨3619113,3898438⟩,
  ⟨3619071,3898400⟩,
  ⟨3619028,3898361⟩,
  ⟨3618985,3898322⟩,
  ⟨3618943,3898284⟩,
  ⟨3618900,3898245⟩,
  ⟨3618858,3898207⟩,
  ⟨3618815,3898168⟩,
  ⟨3618773,3898130⟩,
  ⟨3618730,3898091⟩,
  ⟨3618688,3898053⟩,
  ⟨3618645,3898014⟩,
  ⟨3618603,3897976⟩,
  ⟨3618560,3897937⟩
]

theorem screenA537900Block12544_12576 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12544 screenA537900Boundary12576 screenA537900Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12544 screenA537900Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12576_12608 : List CellEndpoint := [
  ⟨3618517,3897899⟩,
  ⟨3618475,3897860⟩,
  ⟨3618432,3897822⟩,
  ⟨3618390,3897783⟩,
  ⟨3618347,3897744⟩,
  ⟨3618305,3897706⟩,
  ⟨3618262,3897667⟩,
  ⟨3618220,3897629⟩,
  ⟨3618177,3897590⟩,
  ⟨3618135,3897552⟩,
  ⟨3618092,3897513⟩,
  ⟨3618050,3897475⟩,
  ⟨3618007,3897436⟩,
  ⟨3617965,3897398⟩,
  ⟨3617922,3897360⟩,
  ⟨3617880,3897321⟩,
  ⟨3617837,3897283⟩,
  ⟨3617795,3897244⟩,
  ⟨3617752,3897206⟩,
  ⟨3617710,3897167⟩,
  ⟨3617667,3897129⟩,
  ⟨3617625,3897090⟩,
  ⟨3617582,3897052⟩,
  ⟨3617540,3897013⟩,
  ⟨3617497,3896975⟩,
  ⟨3617455,3896936⟩,
  ⟨3617412,3896898⟩,
  ⟨3617370,3896859⟩,
  ⟨3617327,3896821⟩,
  ⟨3617285,3896783⟩,
  ⟨3617242,3896744⟩,
  ⟨3617200,3896706⟩
]

theorem screenA537900Block12576_12608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12576 screenA537900Boundary12608 screenA537900Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12576 screenA537900Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12608_12640 : List CellEndpoint := [
  ⟨3617157,3896667⟩,
  ⟨3617115,3896629⟩,
  ⟨3617073,3896590⟩,
  ⟨3617030,3896552⟩,
  ⟨3616988,3896514⟩,
  ⟨3616945,3896475⟩,
  ⟨3616903,3896437⟩,
  ⟨3616860,3896398⟩,
  ⟨3616818,3896360⟩,
  ⟨3616775,3896321⟩,
  ⟨3616733,3896283⟩,
  ⟨3616691,3896245⟩,
  ⟨3616648,3896206⟩,
  ⟨3616606,3896168⟩,
  ⟨3616563,3896129⟩,
  ⟨3616521,3896091⟩,
  ⟨3616478,3896053⟩,
  ⟨3616436,3896014⟩,
  ⟨3616394,3895976⟩,
  ⟨3616351,3895937⟩,
  ⟨3616309,3895899⟩,
  ⟨3616266,3895861⟩,
  ⟨3616224,3895822⟩,
  ⟨3616182,3895784⟩,
  ⟨3616139,3895746⟩,
  ⟨3616097,3895707⟩,
  ⟨3616054,3895669⟩,
  ⟨3616012,3895630⟩,
  ⟨3615970,3895592⟩,
  ⟨3615927,3895554⟩,
  ⟨3615885,3895515⟩,
  ⟨3615842,3895477⟩
]

theorem screenA537900Block12608_12640 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12608 screenA537900Boundary12640 screenA537900Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12608 screenA537900Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12640_12672 : List CellEndpoint := [
  ⟨3615800,3895439⟩,
  ⟨3615758,3895400⟩,
  ⟨3615715,3895362⟩,
  ⟨3615673,3895324⟩,
  ⟨3615631,3895285⟩,
  ⟨3615588,3895247⟩,
  ⟨3615546,3895209⟩,
  ⟨3615504,3895170⟩,
  ⟨3615461,3895132⟩,
  ⟨3615419,3895094⟩,
  ⟨3615376,3895055⟩,
  ⟨3615334,3895017⟩,
  ⟨3615292,3894979⟩,
  ⟨3615249,3894940⟩,
  ⟨3615207,3894902⟩,
  ⟨3615165,3894864⟩,
  ⟨3615122,3894825⟩,
  ⟨3615080,3894787⟩,
  ⟨3615038,3894749⟩,
  ⟨3614995,3894711⟩,
  ⟨3614953,3894672⟩,
  ⟨3614911,3894634⟩,
  ⟨3614868,3894596⟩,
  ⟨3614826,3894557⟩,
  ⟨3614784,3894519⟩,
  ⟨3614742,3894481⟩,
  ⟨3614699,3894443⟩,
  ⟨3614657,3894404⟩,
  ⟨3614615,3894366⟩,
  ⟨3614572,3894328⟩,
  ⟨3614530,3894289⟩,
  ⟨3614488,3894251⟩
]

theorem screenA537900Block12640_12672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12640 screenA537900Boundary12672 screenA537900Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12640 screenA537900Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12672_12704 : List CellEndpoint := [
  ⟨3614445,3894213⟩,
  ⟨3614403,3894175⟩,
  ⟨3614361,3894136⟩,
  ⟨3614319,3894098⟩,
  ⟨3614276,3894060⟩,
  ⟨3614234,3894022⟩,
  ⟨3614192,3893983⟩,
  ⟨3614150,3893945⟩,
  ⟨3614107,3893907⟩,
  ⟨3614065,3893869⟩,
  ⟨3614023,3893830⟩,
  ⟨3613980,3893792⟩,
  ⟨3613938,3893754⟩,
  ⟨3613896,3893716⟩,
  ⟨3613854,3893677⟩,
  ⟨3613811,3893639⟩,
  ⟨3613769,3893601⟩,
  ⟨3613727,3893563⟩,
  ⟨3613685,3893525⟩,
  ⟨3613642,3893486⟩,
  ⟨3613600,3893448⟩,
  ⟨3613558,3893410⟩,
  ⟨3613516,3893372⟩,
  ⟨3613474,3893334⟩,
  ⟨3613431,3893295⟩,
  ⟨3613389,3893257⟩,
  ⟨3613347,3893219⟩,
  ⟨3613305,3893181⟩,
  ⟨3613262,3893143⟩,
  ⟨3613220,3893104⟩,
  ⟨3613178,3893066⟩,
  ⟨3613136,3893028⟩
]

theorem screenA537900Block12672_12704 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12672 screenA537900Boundary12704 screenA537900Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12672 screenA537900Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12704_12736 : List CellEndpoint := [
  ⟨3613094,3892990⟩,
  ⟨3613051,3892952⟩,
  ⟨3613009,3892914⟩,
  ⟨3612967,3892875⟩,
  ⟨3612925,3892837⟩,
  ⟨3612883,3892799⟩,
  ⟨3612841,3892761⟩,
  ⟨3612798,3892723⟩,
  ⟨3612756,3892685⟩,
  ⟨3612714,3892646⟩,
  ⟨3612672,3892608⟩,
  ⟨3612630,3892570⟩,
  ⟨3612587,3892532⟩,
  ⟨3612545,3892494⟩,
  ⟨3612503,3892456⟩,
  ⟨3612461,3892418⟩,
  ⟨3612419,3892379⟩,
  ⟨3612377,3892341⟩,
  ⟨3612335,3892303⟩,
  ⟨3612292,3892265⟩,
  ⟨3612250,3892227⟩,
  ⟨3612208,3892189⟩,
  ⟨3612166,3892151⟩,
  ⟨3612124,3892113⟩,
  ⟨3612082,3892074⟩,
  ⟨3612040,3892036⟩,
  ⟨3611997,3891998⟩,
  ⟨3611955,3891960⟩,
  ⟨3611913,3891922⟩,
  ⟨3611871,3891884⟩,
  ⟨3611829,3891846⟩,
  ⟨3611787,3891808⟩
]

theorem screenA537900Block12704_12736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12704 screenA537900Boundary12736 screenA537900Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12704 screenA537900Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12736_12768 : List CellEndpoint := [
  ⟨3611745,3891770⟩,
  ⟨3611703,3891731⟩,
  ⟨3611660,3891693⟩,
  ⟨3611618,3891655⟩,
  ⟨3611576,3891617⟩,
  ⟨3611534,3891579⟩,
  ⟨3611492,3891541⟩,
  ⟨3611450,3891503⟩,
  ⟨3611408,3891465⟩,
  ⟨3611366,3891427⟩,
  ⟨3611324,3891389⟩,
  ⟨3611282,3891351⟩,
  ⟨3611239,3891313⟩,
  ⟨3611197,3891275⟩,
  ⟨3611155,3891237⟩,
  ⟨3611113,3891198⟩,
  ⟨3611071,3891160⟩,
  ⟨3611029,3891122⟩,
  ⟨3610987,3891084⟩,
  ⟨3610945,3891046⟩,
  ⟨3610903,3891008⟩,
  ⟨3610861,3890970⟩,
  ⟨3610819,3890932⟩,
  ⟨3610777,3890894⟩,
  ⟨3610734,3890856⟩,
  ⟨3610692,3890818⟩,
  ⟨3610650,3890780⟩,
  ⟨3610608,3890742⟩,
  ⟨3610566,3890704⟩,
  ⟨3610524,3890666⟩,
  ⟨3610482,3890628⟩,
  ⟨3610440,3890590⟩
]

theorem screenA537900Block12736_12768 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12736 screenA537900Boundary12768 screenA537900Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12736 screenA537900Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12768_12800 : List CellEndpoint := [
  ⟨3610398,3890552⟩,
  ⟨3610356,3890514⟩,
  ⟨3610314,3890476⟩,
  ⟨3610272,3890438⟩,
  ⟨3610230,3890400⟩,
  ⟨3610188,3890362⟩,
  ⟨3610146,3890324⟩,
  ⟨3610104,3890286⟩,
  ⟨3610062,3890248⟩,
  ⟨3610020,3890210⟩,
  ⟨3609978,3890172⟩,
  ⟨3609936,3890134⟩,
  ⟨3609894,3890096⟩,
  ⟨3609852,3890058⟩,
  ⟨3609810,3890020⟩,
  ⟨3609768,3889982⟩,
  ⟨3609726,3889944⟩,
  ⟨3609684,3889906⟩,
  ⟨3609642,3889868⟩,
  ⟨3609600,3889830⟩,
  ⟨3609558,3889792⟩,
  ⟨3609516,3889754⟩,
  ⟨3609474,3889716⟩,
  ⟨3609432,3889679⟩,
  ⟨3609390,3889641⟩,
  ⟨3609348,3889603⟩,
  ⟨3609306,3889565⟩,
  ⟨3609264,3889527⟩,
  ⟨3609222,3889489⟩,
  ⟨3609180,3889451⟩,
  ⟨3609138,3889413⟩,
  ⟨3609096,3889375⟩
]

theorem screenA537900Block12768_12800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12768 screenA537900Boundary12800 screenA537900Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 12768 screenA537900Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows12288_12352 : List CellEndpoint := screenA537900Rows12288_12320++screenA537900Rows12320_12352
theorem screenA537900Block12288_12352 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary12352 screenA537900Rows12288_12352 :=
  screenA537900Block12288_12320.append screenA537900Block12320_12352

def screenA537900Rows12352_12416 : List CellEndpoint := screenA537900Rows12352_12384++screenA537900Rows12384_12416
theorem screenA537900Block12352_12416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12352 screenA537900Boundary12416 screenA537900Rows12352_12416 :=
  screenA537900Block12352_12384.append screenA537900Block12384_12416

def screenA537900Rows12288_12416 : List CellEndpoint := screenA537900Rows12288_12352++screenA537900Rows12352_12416
theorem screenA537900Block12288_12416 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary12416 screenA537900Rows12288_12416 :=
  screenA537900Block12288_12352.append screenA537900Block12352_12416

def screenA537900Rows12416_12480 : List CellEndpoint := screenA537900Rows12416_12448++screenA537900Rows12448_12480
theorem screenA537900Block12416_12480 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12416 screenA537900Boundary12480 screenA537900Rows12416_12480 :=
  screenA537900Block12416_12448.append screenA537900Block12448_12480

def screenA537900Rows12480_12544 : List CellEndpoint := screenA537900Rows12480_12512++screenA537900Rows12512_12544
theorem screenA537900Block12480_12544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12480 screenA537900Boundary12544 screenA537900Rows12480_12544 :=
  screenA537900Block12480_12512.append screenA537900Block12512_12544

def screenA537900Rows12416_12544 : List CellEndpoint := screenA537900Rows12416_12480++screenA537900Rows12480_12544
theorem screenA537900Block12416_12544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12416 screenA537900Boundary12544 screenA537900Rows12416_12544 :=
  screenA537900Block12416_12480.append screenA537900Block12480_12544

def screenA537900Rows12288_12544 : List CellEndpoint := screenA537900Rows12288_12416++screenA537900Rows12416_12544
theorem screenA537900Block12288_12544 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary12544 screenA537900Rows12288_12544 :=
  screenA537900Block12288_12416.append screenA537900Block12416_12544

def screenA537900Rows12544_12608 : List CellEndpoint := screenA537900Rows12544_12576++screenA537900Rows12576_12608
theorem screenA537900Block12544_12608 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12544 screenA537900Boundary12608 screenA537900Rows12544_12608 :=
  screenA537900Block12544_12576.append screenA537900Block12576_12608

def screenA537900Rows12608_12672 : List CellEndpoint := screenA537900Rows12608_12640++screenA537900Rows12640_12672
theorem screenA537900Block12608_12672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12608 screenA537900Boundary12672 screenA537900Rows12608_12672 :=
  screenA537900Block12608_12640.append screenA537900Block12640_12672

def screenA537900Rows12544_12672 : List CellEndpoint := screenA537900Rows12544_12608++screenA537900Rows12608_12672
theorem screenA537900Block12544_12672 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12544 screenA537900Boundary12672 screenA537900Rows12544_12672 :=
  screenA537900Block12544_12608.append screenA537900Block12608_12672

def screenA537900Rows12672_12736 : List CellEndpoint := screenA537900Rows12672_12704++screenA537900Rows12704_12736
theorem screenA537900Block12672_12736 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12672 screenA537900Boundary12736 screenA537900Rows12672_12736 :=
  screenA537900Block12672_12704.append screenA537900Block12704_12736

def screenA537900Rows12736_12800 : List CellEndpoint := screenA537900Rows12736_12768++screenA537900Rows12768_12800
theorem screenA537900Block12736_12800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12736 screenA537900Boundary12800 screenA537900Rows12736_12800 :=
  screenA537900Block12736_12768.append screenA537900Block12768_12800

def screenA537900Rows12672_12800 : List CellEndpoint := screenA537900Rows12672_12736++screenA537900Rows12736_12800
theorem screenA537900Block12672_12800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12672 screenA537900Boundary12800 screenA537900Rows12672_12800 :=
  screenA537900Block12672_12736.append screenA537900Block12736_12800

def screenA537900Rows12544_12800 : List CellEndpoint := screenA537900Rows12544_12672++screenA537900Rows12672_12800
theorem screenA537900Block12544_12800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12544 screenA537900Boundary12800 screenA537900Rows12544_12800 :=
  screenA537900Block12544_12672.append screenA537900Block12672_12800

def screenA537900Rows12288_12800 : List CellEndpoint := screenA537900Rows12288_12544++screenA537900Rows12544_12800
theorem screenA537900Block12288_12800 : GridCertificateBlock screenA537900Parameters screenA537900Boundary12288 screenA537900Boundary12800 screenA537900Rows12288_12800 :=
  screenA537900Block12288_12544.append screenA537900Block12544_12800

end V8.RealModel.ScreenGrid
