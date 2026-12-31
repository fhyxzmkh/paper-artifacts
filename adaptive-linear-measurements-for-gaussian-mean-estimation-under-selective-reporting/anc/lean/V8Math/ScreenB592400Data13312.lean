import V8Math.ScreenB592400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB592400Rows13312_13344 : List CellEndpoint := [
  ⟨3614135,3893930⟩,
  ⟨3614094,3893893⟩,
  ⟨3614054,3893857⟩,
  ⟨3614014,3893820⟩,
  ⟨3613974,3893784⟩,
  ⟨3613933,3893748⟩,
  ⟨3613893,3893711⟩,
  ⟨3613853,3893675⟩,
  ⟨3613813,3893638⟩,
  ⟨3613772,3893602⟩,
  ⟨3613732,3893566⟩,
  ⟨3613692,3893529⟩,
  ⟨3613652,3893493⟩,
  ⟨3613611,3893456⟩,
  ⟨3613571,3893420⟩,
  ⟨3613531,3893384⟩,
  ⟨3613491,3893347⟩,
  ⟨3613450,3893311⟩,
  ⟨3613410,3893274⟩,
  ⟨3613370,3893238⟩,
  ⟨3613330,3893202⟩,
  ⟨3613290,3893165⟩,
  ⟨3613249,3893129⟩,
  ⟨3613209,3893093⟩,
  ⟨3613169,3893056⟩,
  ⟨3613129,3893020⟩,
  ⟨3613089,3892984⟩,
  ⟨3613048,3892947⟩,
  ⟨3613008,3892911⟩,
  ⟨3612968,3892874⟩,
  ⟨3612928,3892838⟩,
  ⟨3612888,3892802⟩
]

theorem screenB592400Block13312_13344 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary13344 screenB592400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13312 screenB592400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13344_13376 : List CellEndpoint := [
  ⟨3612848,3892765⟩,
  ⟨3612807,3892729⟩,
  ⟨3612767,3892693⟩,
  ⟨3612727,3892656⟩,
  ⟨3612687,3892620⟩,
  ⟨3612647,3892584⟩,
  ⟨3612606,3892547⟩,
  ⟨3612566,3892511⟩,
  ⟨3612526,3892475⟩,
  ⟨3612486,3892438⟩,
  ⟨3612446,3892402⟩,
  ⟨3612406,3892366⟩,
  ⟨3612366,3892329⟩,
  ⟨3612325,3892293⟩,
  ⟨3612285,3892257⟩,
  ⟨3612245,3892220⟩,
  ⟨3612205,3892184⟩,
  ⟨3612165,3892148⟩,
  ⟨3612125,3892112⟩,
  ⟨3612085,3892075⟩,
  ⟨3612044,3892039⟩,
  ⟨3612004,3892003⟩,
  ⟨3611964,3891966⟩,
  ⟨3611924,3891930⟩,
  ⟨3611884,3891894⟩,
  ⟨3611844,3891857⟩,
  ⟨3611804,3891821⟩,
  ⟨3611764,3891785⟩,
  ⟨3611723,3891749⟩,
  ⟨3611683,3891712⟩,
  ⟨3611643,3891676⟩,
  ⟨3611603,3891640⟩
]

theorem screenB592400Block13344_13376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13344 screenB592400Boundary13376 screenB592400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13344 screenB592400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13376_13408 : List CellEndpoint := [
  ⟨3611563,3891603⟩,
  ⟨3611523,3891567⟩,
  ⟨3611483,3891531⟩,
  ⟨3611443,3891495⟩,
  ⟨3611403,3891458⟩,
  ⟨3611363,3891422⟩,
  ⟨3611322,3891386⟩,
  ⟨3611282,3891350⟩,
  ⟨3611242,3891313⟩,
  ⟨3611202,3891277⟩,
  ⟨3611162,3891241⟩,
  ⟨3611122,3891205⟩,
  ⟨3611082,3891168⟩,
  ⟨3611042,3891132⟩,
  ⟨3611002,3891096⟩,
  ⟨3610962,3891060⟩,
  ⟨3610922,3891023⟩,
  ⟨3610881,3890987⟩,
  ⟨3610841,3890951⟩,
  ⟨3610801,3890915⟩,
  ⟨3610761,3890879⟩,
  ⟨3610721,3890842⟩,
  ⟨3610681,3890806⟩,
  ⟨3610641,3890770⟩,
  ⟨3610601,3890734⟩,
  ⟨3610561,3890697⟩,
  ⟨3610521,3890661⟩,
  ⟨3610481,3890625⟩,
  ⟨3610441,3890589⟩,
  ⟨3610401,3890553⟩,
  ⟨3610361,3890516⟩,
  ⟨3610321,3890480⟩
]

theorem screenB592400Block13376_13408 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13376 screenB592400Boundary13408 screenB592400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13376 screenB592400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13408_13440 : List CellEndpoint := [
  ⟨3610281,3890444⟩,
  ⟨3610241,3890408⟩,
  ⟨3610201,3890372⟩,
  ⟨3610161,3890335⟩,
  ⟨3610120,3890299⟩,
  ⟨3610080,3890263⟩,
  ⟨3610040,3890227⟩,
  ⟨3610000,3890191⟩,
  ⟨3609960,3890155⟩,
  ⟨3609920,3890118⟩,
  ⟨3609880,3890082⟩,
  ⟨3609840,3890046⟩,
  ⟨3609800,3890010⟩,
  ⟨3609760,3889974⟩,
  ⟨3609720,3889938⟩,
  ⟨3609680,3889901⟩,
  ⟨3609640,3889865⟩,
  ⟨3609600,3889829⟩,
  ⟨3609560,3889793⟩,
  ⟨3609520,3889757⟩,
  ⟨3609480,3889721⟩,
  ⟨3609440,3889685⟩,
  ⟨3609400,3889648⟩,
  ⟨3609360,3889612⟩,
  ⟨3609320,3889576⟩,
  ⟨3609280,3889540⟩,
  ⟨3609240,3889504⟩,
  ⟨3609200,3889468⟩,
  ⟨3609160,3889432⟩,
  ⟨3609121,3889395⟩,
  ⟨3609081,3889359⟩,
  ⟨3609041,3889323⟩
]

theorem screenB592400Block13408_13440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13408 screenB592400Boundary13440 screenB592400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13408 screenB592400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13440_13472 : List CellEndpoint := [
  ⟨3609001,3889287⟩,
  ⟨3608961,3889251⟩,
  ⟨3608921,3889215⟩,
  ⟨3608881,3889179⟩,
  ⟨3608841,3889143⟩,
  ⟨3608801,3889107⟩,
  ⟨3608761,3889070⟩,
  ⟨3608721,3889034⟩,
  ⟨3608681,3888998⟩,
  ⟨3608641,3888962⟩,
  ⟨3608601,3888926⟩,
  ⟨3608561,3888890⟩,
  ⟨3608521,3888854⟩,
  ⟨3608481,3888818⟩,
  ⟨3608441,3888782⟩,
  ⟨3608402,3888746⟩,
  ⟨3608362,3888709⟩,
  ⟨3608322,3888673⟩,
  ⟨3608282,3888637⟩,
  ⟨3608242,3888601⟩,
  ⟨3608202,3888565⟩,
  ⟨3608162,3888529⟩,
  ⟨3608122,3888493⟩,
  ⟨3608082,3888457⟩,
  ⟨3608042,3888421⟩,
  ⟨3608002,3888385⟩,
  ⟨3607963,3888349⟩,
  ⟨3607923,3888313⟩,
  ⟨3607883,3888277⟩,
  ⟨3607843,3888241⟩,
  ⟨3607803,3888205⟩,
  ⟨3607763,3888169⟩
]

theorem screenB592400Block13440_13472 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13440 screenB592400Boundary13472 screenB592400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13440 screenB592400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13472_13504 : List CellEndpoint := [
  ⟨3607723,3888133⟩,
  ⟨3607683,3888096⟩,
  ⟨3607643,3888060⟩,
  ⟨3607604,3888024⟩,
  ⟨3607564,3887988⟩,
  ⟨3607524,3887952⟩,
  ⟨3607484,3887916⟩,
  ⟨3607444,3887880⟩,
  ⟨3607404,3887844⟩,
  ⟨3607364,3887808⟩,
  ⟨3607325,3887772⟩,
  ⟨3607285,3887736⟩,
  ⟨3607245,3887700⟩,
  ⟨3607205,3887664⟩,
  ⟨3607165,3887628⟩,
  ⟨3607125,3887592⟩,
  ⟨3607085,3887556⟩,
  ⟨3607046,3887520⟩,
  ⟨3607006,3887484⟩,
  ⟨3606966,3887448⟩,
  ⟨3606926,3887412⟩,
  ⟨3606886,3887376⟩,
  ⟨3606846,3887340⟩,
  ⟨3606807,3887304⟩,
  ⟨3606767,3887268⟩,
  ⟨3606727,3887232⟩,
  ⟨3606687,3887196⟩,
  ⟨3606647,3887160⟩,
  ⟨3606608,3887124⟩,
  ⟨3606568,3887088⟩,
  ⟨3606528,3887052⟩,
  ⟨3606488,3887016⟩
]

theorem screenB592400Block13472_13504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13472 screenB592400Boundary13504 screenB592400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13472 screenB592400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13504_13536 : List CellEndpoint := [
  ⟨3606448,3886980⟩,
  ⟨3606408,3886944⟩,
  ⟨3606369,3886909⟩,
  ⟨3606329,3886873⟩,
  ⟨3606289,3886837⟩,
  ⟨3606249,3886801⟩,
  ⟨3606209,3886765⟩,
  ⟨3606170,3886729⟩,
  ⟨3606130,3886693⟩,
  ⟨3606090,3886657⟩,
  ⟨3606050,3886621⟩,
  ⟨3606011,3886585⟩,
  ⟨3605971,3886549⟩,
  ⟨3605931,3886513⟩,
  ⟨3605891,3886477⟩,
  ⟨3605851,3886441⟩,
  ⟨3605812,3886405⟩,
  ⟨3605772,3886369⟩,
  ⟨3605732,3886333⟩,
  ⟨3605692,3886298⟩,
  ⟨3605653,3886262⟩,
  ⟨3605613,3886226⟩,
  ⟨3605573,3886190⟩,
  ⟨3605533,3886154⟩,
  ⟨3605494,3886118⟩,
  ⟨3605454,3886082⟩,
  ⟨3605414,3886046⟩,
  ⟨3605374,3886010⟩,
  ⟨3605335,3885974⟩,
  ⟨3605295,3885938⟩,
  ⟨3605255,3885903⟩,
  ⟨3605215,3885867⟩
]

theorem screenB592400Block13504_13536 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13504 screenB592400Boundary13536 screenB592400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13504 screenB592400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13536_13568 : List CellEndpoint := [
  ⟨3605176,3885831⟩,
  ⟨3605136,3885795⟩,
  ⟨3605096,3885759⟩,
  ⟨3605056,3885723⟩,
  ⟨3605017,3885687⟩,
  ⟨3604977,3885651⟩,
  ⟨3604937,3885615⟩,
  ⟨3604898,3885580⟩,
  ⟨3604858,3885544⟩,
  ⟨3604818,3885508⟩,
  ⟨3604778,3885472⟩,
  ⟨3604739,3885436⟩,
  ⟨3604699,3885400⟩,
  ⟨3604659,3885364⟩,
  ⟨3604620,3885329⟩,
  ⟨3604580,3885293⟩,
  ⟨3604540,3885257⟩,
  ⟨3604500,3885221⟩,
  ⟨3604461,3885185⟩,
  ⟨3604421,3885149⟩,
  ⟨3604381,3885113⟩,
  ⟨3604342,3885078⟩,
  ⟨3604302,3885042⟩,
  ⟨3604262,3885006⟩,
  ⟨3604223,3884970⟩,
  ⟨3604183,3884934⟩,
  ⟨3604143,3884898⟩,
  ⟨3604104,3884863⟩,
  ⟨3604064,3884827⟩,
  ⟨3604024,3884791⟩,
  ⟨3603985,3884755⟩,
  ⟨3603945,3884719⟩
]

theorem screenB592400Block13536_13568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13536 screenB592400Boundary13568 screenB592400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13536 screenB592400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13568_13600 : List CellEndpoint := [
  ⟨3603905,3884683⟩,
  ⟨3603866,3884648⟩,
  ⟨3603826,3884612⟩,
  ⟨3603786,3884576⟩,
  ⟨3603747,3884540⟩,
  ⟨3603707,3884504⟩,
  ⟨3603667,3884469⟩,
  ⟨3603628,3884433⟩,
  ⟨3603588,3884397⟩,
  ⟨3603548,3884361⟩,
  ⟨3603509,3884325⟩,
  ⟨3603469,3884290⟩,
  ⟨3603429,3884254⟩,
  ⟨3603390,3884218⟩,
  ⟨3603350,3884182⟩,
  ⟨3603310,3884147⟩,
  ⟨3603271,3884111⟩,
  ⟨3603231,3884075⟩,
  ⟨3603192,3884039⟩,
  ⟨3603152,3884003⟩,
  ⟨3603112,3883968⟩,
  ⟨3603073,3883932⟩,
  ⟨3603033,3883896⟩,
  ⟨3602994,3883860⟩,
  ⟨3602954,3883825⟩,
  ⟨3602914,3883789⟩,
  ⟨3602875,3883753⟩,
  ⟨3602835,3883717⟩,
  ⟨3602796,3883682⟩,
  ⟨3602756,3883646⟩,
  ⟨3602716,3883610⟩,
  ⟨3602677,3883574⟩
]

theorem screenB592400Block13568_13600 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13568 screenB592400Boundary13600 screenB592400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13568 screenB592400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13600_13632 : List CellEndpoint := [
  ⟨3602637,3883539⟩,
  ⟨3602598,3883503⟩,
  ⟨3602558,3883467⟩,
  ⟨3602518,3883431⟩,
  ⟨3602479,3883396⟩,
  ⟨3602439,3883360⟩,
  ⟨3602400,3883324⟩,
  ⟨3602360,3883288⟩,
  ⟨3602321,3883253⟩,
  ⟨3602281,3883217⟩,
  ⟨3602241,3883181⟩,
  ⟨3602202,3883146⟩,
  ⟨3602162,3883110⟩,
  ⟨3602123,3883074⟩,
  ⟨3602083,3883038⟩,
  ⟨3602044,3883003⟩,
  ⟨3602004,3882967⟩,
  ⟨3601965,3882931⟩,
  ⟨3601925,3882896⟩,
  ⟨3601885,3882860⟩,
  ⟨3601846,3882824⟩,
  ⟨3601806,3882789⟩,
  ⟨3601767,3882753⟩,
  ⟨3601727,3882717⟩,
  ⟨3601688,3882682⟩,
  ⟨3601648,3882646⟩,
  ⟨3601609,3882610⟩,
  ⟨3601569,3882574⟩,
  ⟨3601530,3882539⟩,
  ⟨3601490,3882503⟩,
  ⟨3601451,3882467⟩,
  ⟨3601411,3882432⟩
]

theorem screenB592400Block13600_13632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13600 screenB592400Boundary13632 screenB592400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13600 screenB592400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13632_13664 : List CellEndpoint := [
  ⟨3601372,3882396⟩,
  ⟨3601332,3882360⟩,
  ⟨3601293,3882325⟩,
  ⟨3601253,3882289⟩,
  ⟨3601214,3882253⟩,
  ⟨3601174,3882218⟩,
  ⟨3601135,3882182⟩,
  ⟨3601095,3882147⟩,
  ⟨3601056,3882111⟩,
  ⟨3601016,3882075⟩,
  ⟨3600977,3882040⟩,
  ⟨3600937,3882004⟩,
  ⟨3600898,3881968⟩,
  ⟨3600858,3881933⟩,
  ⟨3600819,3881897⟩,
  ⟨3600779,3881861⟩,
  ⟨3600740,3881826⟩,
  ⟨3600700,3881790⟩,
  ⟨3600661,3881755⟩,
  ⟨3600621,3881719⟩,
  ⟨3600582,3881683⟩,
  ⟨3600542,3881648⟩,
  ⟨3600503,3881612⟩,
  ⟨3600463,3881576⟩,
  ⟨3600424,3881541⟩,
  ⟨3600384,3881505⟩,
  ⟨3600345,3881470⟩,
  ⟨3600306,3881434⟩,
  ⟨3600266,3881398⟩,
  ⟨3600227,3881363⟩,
  ⟨3600187,3881327⟩,
  ⟨3600148,3881292⟩
]

theorem screenB592400Block13632_13664 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13632 screenB592400Boundary13664 screenB592400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13632 screenB592400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13664_13696 : List CellEndpoint := [
  ⟨3600108,3881256⟩,
  ⟨3600069,3881220⟩,
  ⟨3600029,3881185⟩,
  ⟨3599990,3881149⟩,
  ⟨3599951,3881114⟩,
  ⟨3599911,3881078⟩,
  ⟨3599872,3881043⟩,
  ⟨3599832,3881007⟩,
  ⟨3599793,3880971⟩,
  ⟨3599753,3880936⟩,
  ⟨3599714,3880900⟩,
  ⟨3599675,3880865⟩,
  ⟨3599635,3880829⟩,
  ⟨3599596,3880794⟩,
  ⟨3599556,3880758⟩,
  ⟨3599517,3880722⟩,
  ⟨3599477,3880687⟩,
  ⟨3599438,3880651⟩,
  ⟨3599399,3880616⟩,
  ⟨3599359,3880580⟩,
  ⟨3599320,3880545⟩,
  ⟨3599280,3880509⟩,
  ⟨3599241,3880474⟩,
  ⟨3599202,3880438⟩,
  ⟨3599162,3880403⟩,
  ⟨3599123,3880367⟩,
  ⟨3599084,3880331⟩,
  ⟨3599044,3880296⟩,
  ⟨3599005,3880260⟩,
  ⟨3598965,3880225⟩,
  ⟨3598926,3880189⟩,
  ⟨3598887,3880154⟩
]

theorem screenB592400Block13664_13696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13664 screenB592400Boundary13696 screenB592400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13664 screenB592400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13696_13728 : List CellEndpoint := [
  ⟨3598847,3880118⟩,
  ⟨3598808,3880083⟩,
  ⟨3598769,3880047⟩,
  ⟨3598729,3880012⟩,
  ⟨3598690,3879976⟩,
  ⟨3598650,3879941⟩,
  ⟨3598611,3879905⟩,
  ⟨3598572,3879870⟩,
  ⟨3598532,3879834⟩,
  ⟨3598493,3879799⟩,
  ⟨3598454,3879763⟩,
  ⟨3598414,3879728⟩,
  ⟨3598375,3879692⟩,
  ⟨3598336,3879657⟩,
  ⟨3598296,3879621⟩,
  ⟨3598257,3879586⟩,
  ⟨3598218,3879550⟩,
  ⟨3598178,3879515⟩,
  ⟨3598139,3879479⟩,
  ⟨3598100,3879444⟩,
  ⟨3598060,3879408⟩,
  ⟨3598021,3879373⟩,
  ⟨3597982,3879337⟩,
  ⟨3597942,3879302⟩,
  ⟨3597903,3879267⟩,
  ⟨3597864,3879231⟩,
  ⟨3597824,3879196⟩,
  ⟨3597785,3879160⟩,
  ⟨3597746,3879125⟩,
  ⟨3597707,3879089⟩,
  ⟨3597667,3879054⟩,
  ⟨3597628,3879018⟩
]

theorem screenB592400Block13696_13728 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13696 screenB592400Boundary13728 screenB592400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13696 screenB592400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13728_13760 : List CellEndpoint := [
  ⟨3597589,3878983⟩,
  ⟨3597549,3878947⟩,
  ⟨3597510,3878912⟩,
  ⟨3597471,3878877⟩,
  ⟨3597431,3878841⟩,
  ⟨3597392,3878806⟩,
  ⟨3597353,3878770⟩,
  ⟨3597314,3878735⟩,
  ⟨3597274,3878699⟩,
  ⟨3597235,3878664⟩,
  ⟨3597196,3878629⟩,
  ⟨3597157,3878593⟩,
  ⟨3597117,3878558⟩,
  ⟨3597078,3878522⟩,
  ⟨3597039,3878487⟩,
  ⟨3596999,3878452⟩,
  ⟨3596960,3878416⟩,
  ⟨3596921,3878381⟩,
  ⟨3596882,3878345⟩,
  ⟨3596842,3878310⟩,
  ⟨3596803,3878274⟩,
  ⟨3596764,3878239⟩,
  ⟨3596725,3878204⟩,
  ⟨3596685,3878168⟩,
  ⟨3596646,3878133⟩,
  ⟨3596607,3878098⟩,
  ⟨3596568,3878062⟩,
  ⟨3596528,3878027⟩,
  ⟨3596489,3877991⟩,
  ⟨3596450,3877956⟩,
  ⟨3596411,3877921⟩,
  ⟨3596371,3877885⟩
]

theorem screenB592400Block13728_13760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13728 screenB592400Boundary13760 screenB592400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13728 screenB592400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13760_13792 : List CellEndpoint := [
  ⟨3596332,3877850⟩,
  ⟨3596293,3877815⟩,
  ⟨3596254,3877779⟩,
  ⟨3596215,3877744⟩,
  ⟨3596175,3877708⟩,
  ⟨3596136,3877673⟩,
  ⟨3596097,3877638⟩,
  ⟨3596058,3877602⟩,
  ⟨3596019,3877567⟩,
  ⟨3595979,3877532⟩,
  ⟨3595940,3877496⟩,
  ⟨3595901,3877461⟩,
  ⟨3595862,3877426⟩,
  ⟨3595823,3877390⟩,
  ⟨3595783,3877355⟩,
  ⟨3595744,3877320⟩,
  ⟨3595705,3877284⟩,
  ⟨3595666,3877249⟩,
  ⟨3595627,3877214⟩,
  ⟨3595587,3877178⟩,
  ⟨3595548,3877143⟩,
  ⟨3595509,3877108⟩,
  ⟨3595470,3877072⟩,
  ⟨3595431,3877037⟩,
  ⟨3595392,3877002⟩,
  ⟨3595352,3876966⟩,
  ⟨3595313,3876931⟩,
  ⟨3595274,3876896⟩,
  ⟨3595235,3876860⟩,
  ⟨3595196,3876825⟩,
  ⟨3595157,3876790⟩,
  ⟨3595117,3876754⟩
]

theorem screenB592400Block13760_13792 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13760 screenB592400Boundary13792 screenB592400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13760 screenB592400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13792_13824 : List CellEndpoint := [
  ⟨3595078,3876719⟩,
  ⟨3595039,3876684⟩,
  ⟨3595000,3876649⟩,
  ⟨3594961,3876613⟩,
  ⟨3594922,3876578⟩,
  ⟨3594882,3876543⟩,
  ⟨3594843,3876507⟩,
  ⟨3594804,3876472⟩,
  ⟨3594765,3876437⟩,
  ⟨3594726,3876402⟩,
  ⟨3594687,3876366⟩,
  ⟨3594648,3876331⟩,
  ⟨3594609,3876296⟩,
  ⟨3594569,3876260⟩,
  ⟨3594530,3876225⟩,
  ⟨3594491,3876190⟩,
  ⟨3594452,3876155⟩,
  ⟨3594413,3876119⟩,
  ⟨3594374,3876084⟩,
  ⟨3594335,3876049⟩,
  ⟨3594296,3876014⟩,
  ⟨3594256,3875978⟩,
  ⟨3594217,3875943⟩,
  ⟨3594178,3875908⟩,
  ⟨3594139,3875873⟩,
  ⟨3594100,3875837⟩,
  ⟨3594061,3875802⟩,
  ⟨3594022,3875767⟩,
  ⟨3593983,3875732⟩,
  ⟨3593944,3875696⟩,
  ⟨3593905,3875661⟩,
  ⟨3593865,3875626⟩
]

theorem screenB592400Block13792_13824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13792 screenB592400Boundary13824 screenB592400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13792 screenB592400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13824_13856 : List CellEndpoint := [
  ⟨3593826,3875591⟩,
  ⟨3593787,3875556⟩,
  ⟨3593748,3875520⟩,
  ⟨3593709,3875485⟩,
  ⟨3593670,3875450⟩,
  ⟨3593631,3875415⟩,
  ⟨3593592,3875379⟩,
  ⟨3593553,3875344⟩,
  ⟨3593514,3875309⟩,
  ⟨3593475,3875274⟩,
  ⟨3593436,3875239⟩,
  ⟨3593397,3875203⟩,
  ⟨3593358,3875168⟩,
  ⟨3593318,3875133⟩,
  ⟨3593279,3875098⟩,
  ⟨3593240,3875063⟩,
  ⟨3593201,3875027⟩,
  ⟨3593162,3874992⟩,
  ⟨3593123,3874957⟩,
  ⟨3593084,3874922⟩,
  ⟨3593045,3874887⟩,
  ⟨3593006,3874852⟩,
  ⟨3592967,3874816⟩,
  ⟨3592928,3874781⟩,
  ⟨3592889,3874746⟩,
  ⟨3592850,3874711⟩,
  ⟨3592811,3874676⟩,
  ⟨3592772,3874641⟩,
  ⟨3592733,3874605⟩,
  ⟨3592694,3874570⟩,
  ⟨3592655,3874535⟩,
  ⟨3592616,3874500⟩
]

theorem screenB592400Block13824_13856 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13824 screenB592400Boundary13856 screenB592400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13824 screenB592400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13856_13888 : List CellEndpoint := [
  ⟨3592577,3874465⟩,
  ⟨3592538,3874430⟩,
  ⟨3592499,3874394⟩,
  ⟨3592460,3874359⟩,
  ⟨3592421,3874324⟩,
  ⟨3592382,3874289⟩,
  ⟨3592343,3874254⟩,
  ⟨3592304,3874219⟩,
  ⟨3592265,3874184⟩,
  ⟨3592226,3874148⟩,
  ⟨3592187,3874113⟩,
  ⟨3592148,3874078⟩,
  ⟨3592109,3874043⟩,
  ⟨3592070,3874008⟩,
  ⟨3592031,3873973⟩,
  ⟨3591992,3873938⟩,
  ⟨3591953,3873903⟩,
  ⟨3591914,3873867⟩,
  ⟨3591875,3873832⟩,
  ⟨3591836,3873797⟩,
  ⟨3591797,3873762⟩,
  ⟨3591758,3873727⟩,
  ⟨3591719,3873692⟩,
  ⟨3591680,3873657⟩,
  ⟨3591641,3873622⟩,
  ⟨3591602,3873587⟩,
  ⟨3591563,3873552⟩,
  ⟨3591524,3873516⟩,
  ⟨3591485,3873481⟩,
  ⟨3591447,3873446⟩,
  ⟨3591408,3873411⟩,
  ⟨3591369,3873376⟩
]

theorem screenB592400Block13856_13888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13856 screenB592400Boundary13888 screenB592400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13856 screenB592400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13888_13920 : List CellEndpoint := [
  ⟨3591330,3873341⟩,
  ⟨3591291,3873306⟩,
  ⟨3591252,3873271⟩,
  ⟨3591213,3873236⟩,
  ⟨3591174,3873201⟩,
  ⟨3591135,3873166⟩,
  ⟨3591096,3873131⟩,
  ⟨3591057,3873095⟩,
  ⟨3591018,3873060⟩,
  ⟨3590979,3873025⟩,
  ⟨3590940,3872990⟩,
  ⟨3590901,3872955⟩,
  ⟨3590863,3872920⟩,
  ⟨3590824,3872885⟩,
  ⟨3590785,3872850⟩,
  ⟨3590746,3872815⟩,
  ⟨3590707,3872780⟩,
  ⟨3590668,3872745⟩,
  ⟨3590629,3872710⟩,
  ⟨3590590,3872675⟩,
  ⟨3590551,3872640⟩,
  ⟨3590512,3872605⟩,
  ⟨3590473,3872570⟩,
  ⟨3590435,3872535⟩,
  ⟨3590396,3872500⟩,
  ⟨3590357,3872465⟩,
  ⟨3590318,3872430⟩,
  ⟨3590279,3872395⟩,
  ⟨3590240,3872360⟩,
  ⟨3590201,3872325⟩,
  ⟨3590162,3872290⟩,
  ⟨3590124,3872255⟩
]

theorem screenB592400Block13888_13920 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13888 screenB592400Boundary13920 screenB592400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13888 screenB592400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13920_13952 : List CellEndpoint := [
  ⟨3590085,3872220⟩,
  ⟨3590046,3872185⟩,
  ⟨3590007,3872150⟩,
  ⟨3589968,3872115⟩,
  ⟨3589929,3872080⟩,
  ⟨3589890,3872045⟩,
  ⟨3589851,3872010⟩,
  ⟨3589813,3871975⟩,
  ⟨3589774,3871940⟩,
  ⟨3589735,3871905⟩,
  ⟨3589696,3871870⟩,
  ⟨3589657,3871835⟩,
  ⟨3589618,3871800⟩,
  ⟨3589579,3871765⟩,
  ⟨3589541,3871730⟩,
  ⟨3589502,3871695⟩,
  ⟨3589463,3871660⟩,
  ⟨3589424,3871625⟩,
  ⟨3589385,3871590⟩,
  ⟨3589346,3871555⟩,
  ⟨3589308,3871520⟩,
  ⟨3589269,3871485⟩,
  ⟨3589230,3871450⟩,
  ⟨3589191,3871415⟩,
  ⟨3589152,3871380⟩,
  ⟨3589114,3871345⟩,
  ⟨3589075,3871310⟩,
  ⟨3589036,3871275⟩,
  ⟨3588997,3871240⟩,
  ⟨3588958,3871205⟩,
  ⟨3588919,3871170⟩,
  ⟨3588881,3871135⟩
]

theorem screenB592400Block13920_13952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13920 screenB592400Boundary13952 screenB592400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13920 screenB592400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13952_13984 : List CellEndpoint := [
  ⟨3588842,3871100⟩,
  ⟨3588803,3871065⟩,
  ⟨3588764,3871030⟩,
  ⟨3588725,3870996⟩,
  ⟨3588687,3870961⟩,
  ⟨3588648,3870926⟩,
  ⟨3588609,3870891⟩,
  ⟨3588570,3870856⟩,
  ⟨3588531,3870821⟩,
  ⟨3588493,3870786⟩,
  ⟨3588454,3870751⟩,
  ⟨3588415,3870716⟩,
  ⟨3588376,3870681⟩,
  ⟨3588338,3870646⟩,
  ⟨3588299,3870611⟩,
  ⟨3588260,3870577⟩,
  ⟨3588221,3870542⟩,
  ⟨3588182,3870507⟩,
  ⟨3588144,3870472⟩,
  ⟨3588105,3870437⟩,
  ⟨3588066,3870402⟩,
  ⟨3588027,3870367⟩,
  ⟨3587989,3870332⟩,
  ⟨3587950,3870297⟩,
  ⟨3587911,3870262⟩,
  ⟨3587872,3870228⟩,
  ⟨3587834,3870193⟩,
  ⟨3587795,3870158⟩,
  ⟨3587756,3870123⟩,
  ⟨3587717,3870088⟩,
  ⟨3587679,3870053⟩,
  ⟨3587640,3870018⟩
]

theorem screenB592400Block13952_13984 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13952 screenB592400Boundary13984 screenB592400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13952 screenB592400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13984_14016 : List CellEndpoint := [
  ⟨3587601,3869983⟩,
  ⟨3587563,3869949⟩,
  ⟨3587524,3869914⟩,
  ⟨3587485,3869879⟩,
  ⟨3587446,3869844⟩,
  ⟨3587408,3869809⟩,
  ⟨3587369,3869774⟩,
  ⟨3587330,3869739⟩,
  ⟨3587291,3869705⟩,
  ⟨3587253,3869670⟩,
  ⟨3587214,3869635⟩,
  ⟨3587175,3869600⟩,
  ⟨3587137,3869565⟩,
  ⟨3587098,3869530⟩,
  ⟨3587059,3869496⟩,
  ⟨3587021,3869461⟩,
  ⟨3586982,3869426⟩,
  ⟨3586943,3869391⟩,
  ⟨3586904,3869356⟩,
  ⟨3586866,3869321⟩,
  ⟨3586827,3869287⟩,
  ⟨3586788,3869252⟩,
  ⟨3586750,3869217⟩,
  ⟨3586711,3869182⟩,
  ⟨3586672,3869147⟩,
  ⟨3586634,3869112⟩,
  ⟨3586595,3869078⟩,
  ⟨3586556,3869043⟩,
  ⟨3586518,3869008⟩,
  ⟨3586479,3868973⟩,
  ⟨3586440,3868938⟩,
  ⟨3586402,3868904⟩
]

theorem screenB592400Block13984_14016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13984 screenB592400Boundary14016 screenB592400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 13984 screenB592400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14016_14048 : List CellEndpoint := [
  ⟨3586363,3868869⟩,
  ⟨3586324,3868834⟩,
  ⟨3586286,3868799⟩,
  ⟨3586247,3868764⟩,
  ⟨3586208,3868730⟩,
  ⟨3586170,3868695⟩,
  ⟨3586131,3868660⟩,
  ⟨3586092,3868625⟩,
  ⟨3586054,3868591⟩,
  ⟨3586015,3868556⟩,
  ⟨3585977,3868521⟩,
  ⟨3585938,3868486⟩,
  ⟨3585899,3868451⟩,
  ⟨3585861,3868417⟩,
  ⟨3585822,3868382⟩,
  ⟨3585783,3868347⟩,
  ⟨3585745,3868312⟩,
  ⟨3585706,3868278⟩,
  ⟨3585667,3868243⟩,
  ⟨3585629,3868208⟩,
  ⟨3585590,3868173⟩,
  ⟨3585552,3868139⟩,
  ⟨3585513,3868104⟩,
  ⟨3585474,3868069⟩,
  ⟨3585436,3868034⟩,
  ⟨3585397,3868000⟩,
  ⟨3585359,3867965⟩,
  ⟨3585320,3867930⟩,
  ⟨3585281,3867895⟩,
  ⟨3585243,3867861⟩,
  ⟨3585204,3867826⟩,
  ⟨3585166,3867791⟩
]

theorem screenB592400Block14016_14048 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14016 screenB592400Boundary14048 screenB592400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14016 screenB592400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14048_14080 : List CellEndpoint := [
  ⟨3585127,3867756⟩,
  ⟨3585088,3867722⟩,
  ⟨3585050,3867687⟩,
  ⟨3585011,3867652⟩,
  ⟨3584973,3867618⟩,
  ⟨3584934,3867583⟩,
  ⟨3584896,3867548⟩,
  ⟨3584857,3867513⟩,
  ⟨3584818,3867479⟩,
  ⟨3584780,3867444⟩,
  ⟨3584741,3867409⟩,
  ⟨3584703,3867375⟩,
  ⟨3584664,3867340⟩,
  ⟨3584626,3867305⟩,
  ⟨3584587,3867270⟩,
  ⟨3584548,3867236⟩,
  ⟨3584510,3867201⟩,
  ⟨3584471,3867166⟩,
  ⟨3584433,3867132⟩,
  ⟨3584394,3867097⟩,
  ⟨3584356,3867062⟩,
  ⟨3584317,3867028⟩,
  ⟨3584278,3866993⟩,
  ⟨3584240,3866958⟩,
  ⟨3584201,3866924⟩,
  ⟨3584163,3866889⟩,
  ⟨3584124,3866854⟩,
  ⟨3584086,3866820⟩,
  ⟨3584047,3866785⟩,
  ⟨3584009,3866750⟩,
  ⟨3583970,3866716⟩,
  ⟨3583932,3866681⟩
]

theorem screenB592400Block14048_14080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14048 screenB592400Boundary14080 screenB592400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14048 screenB592400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14080_14112 : List CellEndpoint := [
  ⟨3583893,3866646⟩,
  ⟨3583855,3866612⟩,
  ⟨3583816,3866577⟩,
  ⟨3583778,3866542⟩,
  ⟨3583739,3866508⟩,
  ⟨3583701,3866473⟩,
  ⟨3583662,3866438⟩,
  ⟨3583623,3866404⟩,
  ⟨3583585,3866369⟩,
  ⟨3583546,3866334⟩,
  ⟨3583508,3866300⟩,
  ⟨3583469,3866265⟩,
  ⟨3583431,3866231⟩,
  ⟨3583392,3866196⟩,
  ⟨3583354,3866161⟩,
  ⟨3583315,3866127⟩,
  ⟨3583277,3866092⟩,
  ⟨3583238,3866057⟩,
  ⟨3583200,3866023⟩,
  ⟨3583161,3865988⟩,
  ⟨3583123,3865954⟩,
  ⟨3583085,3865919⟩,
  ⟨3583046,3865884⟩,
  ⟨3583008,3865850⟩,
  ⟨3582969,3865815⟩,
  ⟨3582931,3865781⟩,
  ⟨3582892,3865746⟩,
  ⟨3582854,3865711⟩,
  ⟨3582815,3865677⟩,
  ⟨3582777,3865642⟩,
  ⟨3582738,3865608⟩,
  ⟨3582700,3865573⟩
]

theorem screenB592400Block14080_14112 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14080 screenB592400Boundary14112 screenB592400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14080 screenB592400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14112_14144 : List CellEndpoint := [
  ⟨3582661,3865538⟩,
  ⟨3582623,3865504⟩,
  ⟨3582584,3865469⟩,
  ⟨3582546,3865435⟩,
  ⟨3582507,3865400⟩,
  ⟨3582469,3865366⟩,
  ⟨3582431,3865331⟩,
  ⟨3582392,3865296⟩,
  ⟨3582354,3865262⟩,
  ⟨3582315,3865227⟩,
  ⟨3582277,3865193⟩,
  ⟨3582238,3865158⟩,
  ⟨3582200,3865124⟩,
  ⟨3582162,3865089⟩,
  ⟨3582123,3865054⟩,
  ⟨3582085,3865020⟩,
  ⟨3582046,3864985⟩,
  ⟨3582008,3864951⟩,
  ⟨3581969,3864916⟩,
  ⟨3581931,3864882⟩,
  ⟨3581893,3864847⟩,
  ⟨3581854,3864813⟩,
  ⟨3581816,3864778⟩,
  ⟨3581777,3864743⟩,
  ⟨3581739,3864709⟩,
  ⟨3581701,3864674⟩,
  ⟨3581662,3864640⟩,
  ⟨3581624,3864605⟩,
  ⟨3581585,3864571⟩,
  ⟨3581547,3864536⟩,
  ⟨3581509,3864502⟩,
  ⟨3581470,3864467⟩
]

theorem screenB592400Block14112_14144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14112 screenB592400Boundary14144 screenB592400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14112 screenB592400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14144_14176 : List CellEndpoint := [
  ⟨3581432,3864433⟩,
  ⟨3581393,3864398⟩,
  ⟨3581355,3864364⟩,
  ⟨3581317,3864329⟩,
  ⟨3581278,3864295⟩,
  ⟨3581240,3864260⟩,
  ⟨3581201,3864226⟩,
  ⟨3581163,3864191⟩,
  ⟨3581125,3864157⟩,
  ⟨3581086,3864122⟩,
  ⟨3581048,3864088⟩,
  ⟨3581010,3864053⟩,
  ⟨3580971,3864019⟩,
  ⟨3580933,3863984⟩,
  ⟨3580895,3863950⟩,
  ⟨3580856,3863915⟩,
  ⟨3580818,3863881⟩,
  ⟨3580779,3863846⟩,
  ⟨3580741,3863812⟩,
  ⟨3580703,3863777⟩,
  ⟨3580664,3863743⟩,
  ⟨3580626,3863708⟩,
  ⟨3580588,3863674⟩,
  ⟨3580549,3863639⟩,
  ⟨3580511,3863605⟩,
  ⟨3580473,3863570⟩,
  ⟨3580434,3863536⟩,
  ⟨3580396,3863502⟩,
  ⟨3580358,3863467⟩,
  ⟨3580319,3863433⟩,
  ⟨3580281,3863398⟩,
  ⟨3580243,3863364⟩
]

theorem screenB592400Block14144_14176 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14144 screenB592400Boundary14176 screenB592400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14144 screenB592400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14176_14208 : List CellEndpoint := [
  ⟨3580204,3863329⟩,
  ⟨3580166,3863295⟩,
  ⟨3580128,3863260⟩,
  ⟨3580089,3863226⟩,
  ⟨3580051,3863192⟩,
  ⟨3580013,3863157⟩,
  ⟨3579975,3863123⟩,
  ⟨3579936,3863088⟩,
  ⟨3579898,3863054⟩,
  ⟨3579860,3863019⟩,
  ⟨3579821,3862985⟩,
  ⟨3579783,3862950⟩,
  ⟨3579745,3862916⟩,
  ⟨3579706,3862882⟩,
  ⟨3579668,3862847⟩,
  ⟨3579630,3862813⟩,
  ⟨3579592,3862778⟩,
  ⟨3579553,3862744⟩,
  ⟨3579515,3862710⟩,
  ⟨3579477,3862675⟩,
  ⟨3579439,3862641⟩,
  ⟨3579400,3862606⟩,
  ⟨3579362,3862572⟩,
  ⟨3579324,3862538⟩,
  ⟨3579285,3862503⟩,
  ⟨3579247,3862469⟩,
  ⟨3579209,3862434⟩,
  ⟨3579171,3862400⟩,
  ⟨3579132,3862366⟩,
  ⟨3579094,3862331⟩,
  ⟨3579056,3862297⟩,
  ⟨3579018,3862262⟩
]

theorem screenB592400Block14176_14208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14176 screenB592400Boundary14208 screenB592400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14176 screenB592400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14208_14240 : List CellEndpoint := [
  ⟨3578979,3862228⟩,
  ⟨3578941,3862194⟩,
  ⟨3578903,3862159⟩,
  ⟨3578865,3862125⟩,
  ⟨3578826,3862091⟩,
  ⟨3578788,3862056⟩,
  ⟨3578750,3862022⟩,
  ⟨3578712,3861987⟩,
  ⟨3578673,3861953⟩,
  ⟨3578635,3861919⟩,
  ⟨3578597,3861884⟩,
  ⟨3578559,3861850⟩,
  ⟨3578521,3861816⟩,
  ⟨3578482,3861781⟩,
  ⟨3578444,3861747⟩,
  ⟨3578406,3861713⟩,
  ⟨3578368,3861678⟩,
  ⟨3578329,3861644⟩,
  ⟨3578291,3861610⟩,
  ⟨3578253,3861575⟩,
  ⟨3578215,3861541⟩,
  ⟨3578177,3861507⟩,
  ⟨3578138,3861472⟩,
  ⟨3578100,3861438⟩,
  ⟨3578062,3861404⟩,
  ⟨3578024,3861369⟩,
  ⟨3577986,3861335⟩,
  ⟨3577947,3861301⟩,
  ⟨3577909,3861266⟩,
  ⟨3577871,3861232⟩,
  ⟨3577833,3861198⟩,
  ⟨3577795,3861163⟩
]

theorem screenB592400Block14208_14240 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14208 screenB592400Boundary14240 screenB592400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14208 screenB592400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14240_14272 : List CellEndpoint := [
  ⟨3577756,3861129⟩,
  ⟨3577718,3861095⟩,
  ⟨3577680,3861060⟩,
  ⟨3577642,3861026⟩,
  ⟨3577604,3860992⟩,
  ⟨3577565,3860957⟩,
  ⟨3577527,3860923⟩,
  ⟨3577489,3860889⟩,
  ⟨3577451,3860855⟩,
  ⟨3577413,3860820⟩,
  ⟨3577375,3860786⟩,
  ⟨3577336,3860752⟩,
  ⟨3577298,3860717⟩,
  ⟨3577260,3860683⟩,
  ⟨3577222,3860649⟩,
  ⟨3577184,3860615⟩,
  ⟨3577146,3860580⟩,
  ⟨3577107,3860546⟩,
  ⟨3577069,3860512⟩,
  ⟨3577031,3860477⟩,
  ⟨3576993,3860443⟩,
  ⟨3576955,3860409⟩,
  ⟨3576917,3860375⟩,
  ⟨3576879,3860340⟩,
  ⟨3576840,3860306⟩,
  ⟨3576802,3860272⟩,
  ⟨3576764,3860238⟩,
  ⟨3576726,3860203⟩,
  ⟨3576688,3860169⟩,
  ⟨3576650,3860135⟩,
  ⟨3576612,3860101⟩,
  ⟨3576574,3860066⟩
]

theorem screenB592400Block14240_14272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14240 screenB592400Boundary14272 screenB592400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14240 screenB592400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14272_14304 : List CellEndpoint := [
  ⟨3576535,3860032⟩,
  ⟨3576497,3859998⟩,
  ⟨3576459,3859964⟩,
  ⟨3576421,3859929⟩,
  ⟨3576383,3859895⟩,
  ⟨3576345,3859861⟩,
  ⟨3576307,3859827⟩,
  ⟨3576269,3859792⟩,
  ⟨3576231,3859758⟩,
  ⟨3576192,3859724⟩,
  ⟨3576154,3859690⟩,
  ⟨3576116,3859656⟩,
  ⟨3576078,3859621⟩,
  ⟨3576040,3859587⟩,
  ⟨3576002,3859553⟩,
  ⟨3575964,3859519⟩,
  ⟨3575926,3859484⟩,
  ⟨3575888,3859450⟩,
  ⟨3575850,3859416⟩,
  ⟨3575812,3859382⟩,
  ⟨3575773,3859348⟩,
  ⟨3575735,3859313⟩,
  ⟨3575697,3859279⟩,
  ⟨3575659,3859245⟩,
  ⟨3575621,3859211⟩,
  ⟨3575583,3859177⟩,
  ⟨3575545,3859143⟩,
  ⟨3575507,3859108⟩,
  ⟨3575469,3859074⟩,
  ⟨3575431,3859040⟩,
  ⟨3575393,3859006⟩,
  ⟨3575355,3858972⟩
]

theorem screenB592400Block14272_14304 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14272 screenB592400Boundary14304 screenB592400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14272 screenB592400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows14304_14336 : List CellEndpoint := [
  ⟨3575317,3858937⟩,
  ⟨3575279,3858903⟩,
  ⟨3575241,3858869⟩,
  ⟨3575203,3858835⟩,
  ⟨3575164,3858801⟩,
  ⟨3575126,3858767⟩,
  ⟨3575088,3858732⟩,
  ⟨3575050,3858698⟩,
  ⟨3575012,3858664⟩,
  ⟨3574974,3858630⟩,
  ⟨3574936,3858596⟩,
  ⟨3574898,3858562⟩,
  ⟨3574860,3858527⟩,
  ⟨3574822,3858493⟩,
  ⟨3574784,3858459⟩,
  ⟨3574746,3858425⟩,
  ⟨3574708,3858391⟩,
  ⟨3574670,3858357⟩,
  ⟨3574632,3858323⟩,
  ⟨3574594,3858288⟩,
  ⟨3574556,3858254⟩,
  ⟨3574518,3858220⟩,
  ⟨3574480,3858186⟩,
  ⟨3574442,3858152⟩,
  ⟨3574404,3858118⟩,
  ⟨3574366,3858084⟩,
  ⟨3574328,3858050⟩,
  ⟨3574290,3858015⟩,
  ⟨3574252,3857981⟩,
  ⟨3574214,3857947⟩,
  ⟨3574176,3857913⟩,
  ⟨3574138,3857879⟩
]

theorem screenB592400Block14304_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14304 screenB592400Boundary14336 screenB592400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 485000 200 184 2200000 14304 screenB592400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB592400Rows13312_13376 : List CellEndpoint := screenB592400Rows13312_13344++screenB592400Rows13344_13376
theorem screenB592400Block13312_13376 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary13376 screenB592400Rows13312_13376 :=
  screenB592400Block13312_13344.append screenB592400Block13344_13376

def screenB592400Rows13376_13440 : List CellEndpoint := screenB592400Rows13376_13408++screenB592400Rows13408_13440
theorem screenB592400Block13376_13440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13376 screenB592400Boundary13440 screenB592400Rows13376_13440 :=
  screenB592400Block13376_13408.append screenB592400Block13408_13440

def screenB592400Rows13312_13440 : List CellEndpoint := screenB592400Rows13312_13376++screenB592400Rows13376_13440
theorem screenB592400Block13312_13440 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary13440 screenB592400Rows13312_13440 :=
  screenB592400Block13312_13376.append screenB592400Block13376_13440

def screenB592400Rows13440_13504 : List CellEndpoint := screenB592400Rows13440_13472++screenB592400Rows13472_13504
theorem screenB592400Block13440_13504 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13440 screenB592400Boundary13504 screenB592400Rows13440_13504 :=
  screenB592400Block13440_13472.append screenB592400Block13472_13504

def screenB592400Rows13504_13568 : List CellEndpoint := screenB592400Rows13504_13536++screenB592400Rows13536_13568
theorem screenB592400Block13504_13568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13504 screenB592400Boundary13568 screenB592400Rows13504_13568 :=
  screenB592400Block13504_13536.append screenB592400Block13536_13568

def screenB592400Rows13440_13568 : List CellEndpoint := screenB592400Rows13440_13504++screenB592400Rows13504_13568
theorem screenB592400Block13440_13568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13440 screenB592400Boundary13568 screenB592400Rows13440_13568 :=
  screenB592400Block13440_13504.append screenB592400Block13504_13568

def screenB592400Rows13312_13568 : List CellEndpoint := screenB592400Rows13312_13440++screenB592400Rows13440_13568
theorem screenB592400Block13312_13568 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary13568 screenB592400Rows13312_13568 :=
  screenB592400Block13312_13440.append screenB592400Block13440_13568

def screenB592400Rows13568_13632 : List CellEndpoint := screenB592400Rows13568_13600++screenB592400Rows13600_13632
theorem screenB592400Block13568_13632 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13568 screenB592400Boundary13632 screenB592400Rows13568_13632 :=
  screenB592400Block13568_13600.append screenB592400Block13600_13632

def screenB592400Rows13632_13696 : List CellEndpoint := screenB592400Rows13632_13664++screenB592400Rows13664_13696
theorem screenB592400Block13632_13696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13632 screenB592400Boundary13696 screenB592400Rows13632_13696 :=
  screenB592400Block13632_13664.append screenB592400Block13664_13696

def screenB592400Rows13568_13696 : List CellEndpoint := screenB592400Rows13568_13632++screenB592400Rows13632_13696
theorem screenB592400Block13568_13696 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13568 screenB592400Boundary13696 screenB592400Rows13568_13696 :=
  screenB592400Block13568_13632.append screenB592400Block13632_13696

def screenB592400Rows13696_13760 : List CellEndpoint := screenB592400Rows13696_13728++screenB592400Rows13728_13760
theorem screenB592400Block13696_13760 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13696 screenB592400Boundary13760 screenB592400Rows13696_13760 :=
  screenB592400Block13696_13728.append screenB592400Block13728_13760

def screenB592400Rows13760_13824 : List CellEndpoint := screenB592400Rows13760_13792++screenB592400Rows13792_13824
theorem screenB592400Block13760_13824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13760 screenB592400Boundary13824 screenB592400Rows13760_13824 :=
  screenB592400Block13760_13792.append screenB592400Block13792_13824

def screenB592400Rows13696_13824 : List CellEndpoint := screenB592400Rows13696_13760++screenB592400Rows13760_13824
theorem screenB592400Block13696_13824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13696 screenB592400Boundary13824 screenB592400Rows13696_13824 :=
  screenB592400Block13696_13760.append screenB592400Block13760_13824

def screenB592400Rows13568_13824 : List CellEndpoint := screenB592400Rows13568_13696++screenB592400Rows13696_13824
theorem screenB592400Block13568_13824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13568 screenB592400Boundary13824 screenB592400Rows13568_13824 :=
  screenB592400Block13568_13696.append screenB592400Block13696_13824

def screenB592400Rows13312_13824 : List CellEndpoint := screenB592400Rows13312_13568++screenB592400Rows13568_13824
theorem screenB592400Block13312_13824 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary13824 screenB592400Rows13312_13824 :=
  screenB592400Block13312_13568.append screenB592400Block13568_13824

def screenB592400Rows13824_13888 : List CellEndpoint := screenB592400Rows13824_13856++screenB592400Rows13856_13888
theorem screenB592400Block13824_13888 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13824 screenB592400Boundary13888 screenB592400Rows13824_13888 :=
  screenB592400Block13824_13856.append screenB592400Block13856_13888

def screenB592400Rows13888_13952 : List CellEndpoint := screenB592400Rows13888_13920++screenB592400Rows13920_13952
theorem screenB592400Block13888_13952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13888 screenB592400Boundary13952 screenB592400Rows13888_13952 :=
  screenB592400Block13888_13920.append screenB592400Block13920_13952

def screenB592400Rows13824_13952 : List CellEndpoint := screenB592400Rows13824_13888++screenB592400Rows13888_13952
theorem screenB592400Block13824_13952 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13824 screenB592400Boundary13952 screenB592400Rows13824_13952 :=
  screenB592400Block13824_13888.append screenB592400Block13888_13952

def screenB592400Rows13952_14016 : List CellEndpoint := screenB592400Rows13952_13984++screenB592400Rows13984_14016
theorem screenB592400Block13952_14016 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13952 screenB592400Boundary14016 screenB592400Rows13952_14016 :=
  screenB592400Block13952_13984.append screenB592400Block13984_14016

def screenB592400Rows14016_14080 : List CellEndpoint := screenB592400Rows14016_14048++screenB592400Rows14048_14080
theorem screenB592400Block14016_14080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14016 screenB592400Boundary14080 screenB592400Rows14016_14080 :=
  screenB592400Block14016_14048.append screenB592400Block14048_14080

def screenB592400Rows13952_14080 : List CellEndpoint := screenB592400Rows13952_14016++screenB592400Rows14016_14080
theorem screenB592400Block13952_14080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13952 screenB592400Boundary14080 screenB592400Rows13952_14080 :=
  screenB592400Block13952_14016.append screenB592400Block14016_14080

def screenB592400Rows13824_14080 : List CellEndpoint := screenB592400Rows13824_13952++screenB592400Rows13952_14080
theorem screenB592400Block13824_14080 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13824 screenB592400Boundary14080 screenB592400Rows13824_14080 :=
  screenB592400Block13824_13952.append screenB592400Block13952_14080

def screenB592400Rows14080_14144 : List CellEndpoint := screenB592400Rows14080_14112++screenB592400Rows14112_14144
theorem screenB592400Block14080_14144 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14080 screenB592400Boundary14144 screenB592400Rows14080_14144 :=
  screenB592400Block14080_14112.append screenB592400Block14112_14144

def screenB592400Rows14144_14208 : List CellEndpoint := screenB592400Rows14144_14176++screenB592400Rows14176_14208
theorem screenB592400Block14144_14208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14144 screenB592400Boundary14208 screenB592400Rows14144_14208 :=
  screenB592400Block14144_14176.append screenB592400Block14176_14208

def screenB592400Rows14080_14208 : List CellEndpoint := screenB592400Rows14080_14144++screenB592400Rows14144_14208
theorem screenB592400Block14080_14208 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14080 screenB592400Boundary14208 screenB592400Rows14080_14208 :=
  screenB592400Block14080_14144.append screenB592400Block14144_14208

def screenB592400Rows14208_14272 : List CellEndpoint := screenB592400Rows14208_14240++screenB592400Rows14240_14272
theorem screenB592400Block14208_14272 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14208 screenB592400Boundary14272 screenB592400Rows14208_14272 :=
  screenB592400Block14208_14240.append screenB592400Block14240_14272

def screenB592400Rows14272_14336 : List CellEndpoint := screenB592400Rows14272_14304++screenB592400Rows14304_14336
theorem screenB592400Block14272_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14272 screenB592400Boundary14336 screenB592400Rows14272_14336 :=
  screenB592400Block14272_14304.append screenB592400Block14304_14336

def screenB592400Rows14208_14336 : List CellEndpoint := screenB592400Rows14208_14272++screenB592400Rows14272_14336
theorem screenB592400Block14208_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14208 screenB592400Boundary14336 screenB592400Rows14208_14336 :=
  screenB592400Block14208_14272.append screenB592400Block14272_14336

def screenB592400Rows14080_14336 : List CellEndpoint := screenB592400Rows14080_14208++screenB592400Rows14208_14336
theorem screenB592400Block14080_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary14080 screenB592400Boundary14336 screenB592400Rows14080_14336 :=
  screenB592400Block14080_14208.append screenB592400Block14208_14336

def screenB592400Rows13824_14336 : List CellEndpoint := screenB592400Rows13824_14080++screenB592400Rows14080_14336
theorem screenB592400Block13824_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13824 screenB592400Boundary14336 screenB592400Rows13824_14336 :=
  screenB592400Block13824_14080.append screenB592400Block14080_14336

def screenB592400Rows13312_14336 : List CellEndpoint := screenB592400Rows13312_13824++screenB592400Rows13824_14336
theorem screenB592400Block13312_14336 : GridCertificateBlock screenB592400Parameters screenB592400Boundary13312 screenB592400Boundary14336 screenB592400Rows13312_14336 :=
  screenB592400Block13312_13824.append screenB592400Block13824_14336

end V8.RealModel.ScreenGrid
