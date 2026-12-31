import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows11264_11296 : List CellEndpoint := [
  ⟨3617773,3895843⟩,
  ⟨3617726,3895800⟩,
  ⟨3617679,3895757⟩,
  ⟨3617632,3895714⟩,
  ⟨3617584,3895671⟩,
  ⟨3617537,3895628⟩,
  ⟨3617490,3895585⟩,
  ⟨3617443,3895542⟩,
  ⟨3617396,3895499⟩,
  ⟨3617349,3895456⟩,
  ⟨3617302,3895413⟩,
  ⟨3617254,3895370⟩,
  ⟨3617207,3895327⟩,
  ⟨3617160,3895284⟩,
  ⟨3617113,3895241⟩,
  ⟨3617066,3895198⟩,
  ⟨3617019,3895155⟩,
  ⟨3616972,3895112⟩,
  ⟨3616925,3895069⟩,
  ⟨3616878,3895026⟩,
  ⟨3616830,3894983⟩,
  ⟨3616783,3894940⟩,
  ⟨3616736,3894897⟩,
  ⟨3616689,3894854⟩,
  ⟨3616642,3894811⟩,
  ⟨3616595,3894768⟩,
  ⟨3616548,3894725⟩,
  ⟨3616501,3894682⟩,
  ⟨3616454,3894639⟩,
  ⟨3616407,3894596⟩,
  ⟨3616360,3894553⟩,
  ⟨3616313,3894511⟩
]

theorem screenA433200Block11264_11296 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary11296 screenA433200Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11264 screenA433200Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11296_11328 : List CellEndpoint := [
  ⟨3616266,3894468⟩,
  ⟨3616218,3894425⟩,
  ⟨3616171,3894382⟩,
  ⟨3616124,3894339⟩,
  ⟨3616077,3894296⟩,
  ⟨3616030,3894253⟩,
  ⟨3615983,3894210⟩,
  ⟨3615936,3894167⟩,
  ⟨3615889,3894124⟩,
  ⟨3615842,3894081⟩,
  ⟨3615795,3894039⟩,
  ⟨3615748,3893996⟩,
  ⟨3615701,3893953⟩,
  ⟨3615654,3893910⟩,
  ⟨3615607,3893867⟩,
  ⟨3615560,3893824⟩,
  ⟨3615513,3893781⟩,
  ⟨3615466,3893738⟩,
  ⟨3615419,3893696⟩,
  ⟨3615372,3893653⟩,
  ⟨3615325,3893610⟩,
  ⟨3615278,3893567⟩,
  ⟨3615231,3893524⟩,
  ⟨3615184,3893481⟩,
  ⟨3615137,3893438⟩,
  ⟨3615090,3893396⟩,
  ⟨3615043,3893353⟩,
  ⟨3614996,3893310⟩,
  ⟨3614949,3893267⟩,
  ⟨3614902,3893224⟩,
  ⟨3614855,3893182⟩,
  ⟨3614808,3893139⟩
]

theorem screenA433200Block11296_11328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11296 screenA433200Boundary11328 screenA433200Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11296 screenA433200Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11328_11360 : List CellEndpoint := [
  ⟨3614761,3893096⟩,
  ⟨3614714,3893053⟩,
  ⟨3614667,3893010⟩,
  ⟨3614620,3892967⟩,
  ⟨3614573,3892925⟩,
  ⟨3614526,3892882⟩,
  ⟨3614479,3892839⟩,
  ⟨3614433,3892796⟩,
  ⟨3614386,3892753⟩,
  ⟨3614339,3892711⟩,
  ⟨3614292,3892668⟩,
  ⟨3614245,3892625⟩,
  ⟨3614198,3892582⟩,
  ⟨3614151,3892540⟩,
  ⟨3614104,3892497⟩,
  ⟨3614057,3892454⟩,
  ⟨3614010,3892411⟩,
  ⟨3613963,3892369⟩,
  ⟨3613916,3892326⟩,
  ⟨3613869,3892283⟩,
  ⟨3613823,3892240⟩,
  ⟨3613776,3892198⟩,
  ⟨3613729,3892155⟩,
  ⟨3613682,3892112⟩,
  ⟨3613635,3892069⟩,
  ⟨3613588,3892027⟩,
  ⟨3613541,3891984⟩,
  ⟨3613494,3891941⟩,
  ⟨3613448,3891898⟩,
  ⟨3613401,3891856⟩,
  ⟨3613354,3891813⟩,
  ⟨3613307,3891770⟩
]

theorem screenA433200Block11328_11360 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11328 screenA433200Boundary11360 screenA433200Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11328 screenA433200Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11360_11392 : List CellEndpoint := [
  ⟨3613260,3891728⟩,
  ⟨3613213,3891685⟩,
  ⟨3613166,3891642⟩,
  ⟨3613120,3891599⟩,
  ⟨3613073,3891557⟩,
  ⟨3613026,3891514⟩,
  ⟨3612979,3891471⟩,
  ⟨3612932,3891429⟩,
  ⟨3612885,3891386⟩,
  ⟨3612839,3891343⟩,
  ⟨3612792,3891301⟩,
  ⟨3612745,3891258⟩,
  ⟨3612698,3891215⟩,
  ⟨3612651,3891173⟩,
  ⟨3612605,3891130⟩,
  ⟨3612558,3891087⟩,
  ⟨3612511,3891045⟩,
  ⟨3612464,3891002⟩,
  ⟨3612417,3890959⟩,
  ⟨3612371,3890917⟩,
  ⟨3612324,3890874⟩,
  ⟨3612277,3890831⟩,
  ⟨3612230,3890789⟩,
  ⟨3612183,3890746⟩,
  ⟨3612137,3890704⟩,
  ⟨3612090,3890661⟩,
  ⟨3612043,3890618⟩,
  ⟨3611996,3890576⟩,
  ⟨3611950,3890533⟩,
  ⟨3611903,3890490⟩,
  ⟨3611856,3890448⟩,
  ⟨3611809,3890405⟩
]

theorem screenA433200Block11360_11392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11360 screenA433200Boundary11392 screenA433200Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11360 screenA433200Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11392_11424 : List CellEndpoint := [
  ⟨3611763,3890363⟩,
  ⟨3611716,3890320⟩,
  ⟨3611669,3890277⟩,
  ⟨3611622,3890235⟩,
  ⟨3611576,3890192⟩,
  ⟨3611529,3890150⟩,
  ⟨3611482,3890107⟩,
  ⟨3611436,3890065⟩,
  ⟨3611389,3890022⟩,
  ⟨3611342,3889979⟩,
  ⟨3611295,3889937⟩,
  ⟨3611249,3889894⟩,
  ⟨3611202,3889852⟩,
  ⟨3611155,3889809⟩,
  ⟨3611109,3889767⟩,
  ⟨3611062,3889724⟩,
  ⟨3611015,3889682⟩,
  ⟨3610969,3889639⟩,
  ⟨3610922,3889596⟩,
  ⟨3610875,3889554⟩,
  ⟨3610828,3889511⟩,
  ⟨3610782,3889469⟩,
  ⟨3610735,3889426⟩,
  ⟨3610688,3889384⟩,
  ⟨3610642,3889341⟩,
  ⟨3610595,3889299⟩,
  ⟨3610548,3889256⟩,
  ⟨3610502,3889214⟩,
  ⟨3610455,3889171⟩,
  ⟨3610408,3889129⟩,
  ⟨3610362,3889086⟩,
  ⟨3610315,3889044⟩
]

theorem screenA433200Block11392_11424 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11392 screenA433200Boundary11424 screenA433200Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11392 screenA433200Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11424_11456 : List CellEndpoint := [
  ⟨3610269,3889001⟩,
  ⟨3610222,3888959⟩,
  ⟨3610175,3888916⟩,
  ⟨3610129,3888874⟩,
  ⟨3610082,3888831⟩,
  ⟨3610035,3888789⟩,
  ⟨3609989,3888746⟩,
  ⟨3609942,3888704⟩,
  ⟨3609895,3888661⟩,
  ⟨3609849,3888619⟩,
  ⟨3609802,3888576⟩,
  ⟨3609756,3888534⟩,
  ⟨3609709,3888491⟩,
  ⟨3609662,3888449⟩,
  ⟨3609616,3888407⟩,
  ⟨3609569,3888364⟩,
  ⟨3609523,3888322⟩,
  ⟨3609476,3888279⟩,
  ⟨3609429,3888237⟩,
  ⟨3609383,3888194⟩,
  ⟨3609336,3888152⟩,
  ⟨3609290,3888110⟩,
  ⟨3609243,3888067⟩,
  ⟨3609197,3888025⟩,
  ⟨3609150,3887982⟩,
  ⟨3609103,3887940⟩,
  ⟨3609057,3887897⟩,
  ⟨3609010,3887855⟩,
  ⟨3608964,3887813⟩,
  ⟨3608917,3887770⟩,
  ⟨3608871,3887728⟩,
  ⟨3608824,3887685⟩
]

theorem screenA433200Block11424_11456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11424 screenA433200Boundary11456 screenA433200Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11424 screenA433200Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11456_11488 : List CellEndpoint := [
  ⟨3608778,3887643⟩,
  ⟨3608731,3887601⟩,
  ⟨3608684,3887558⟩,
  ⟨3608638,3887516⟩,
  ⟨3608591,3887474⟩,
  ⟨3608545,3887431⟩,
  ⟨3608498,3887389⟩,
  ⟨3608452,3887346⟩,
  ⟨3608405,3887304⟩,
  ⟨3608359,3887262⟩,
  ⟨3608312,3887219⟩,
  ⟨3608266,3887177⟩,
  ⟨3608219,3887135⟩,
  ⟨3608173,3887092⟩,
  ⟨3608126,3887050⟩,
  ⟨3608080,3887008⟩,
  ⟨3608033,3886965⟩,
  ⟨3607987,3886923⟩,
  ⟨3607940,3886881⟩,
  ⟨3607894,3886838⟩,
  ⟨3607847,3886796⟩,
  ⟨3607801,3886754⟩,
  ⟨3607754,3886711⟩,
  ⟨3607708,3886669⟩,
  ⟨3607661,3886627⟩,
  ⟨3607615,3886584⟩,
  ⟨3607568,3886542⟩,
  ⟨3607522,3886500⟩,
  ⟨3607476,3886457⟩,
  ⟨3607429,3886415⟩,
  ⟨3607383,3886373⟩,
  ⟨3607336,3886331⟩
]

theorem screenA433200Block11456_11488 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11456 screenA433200Boundary11488 screenA433200Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11456 screenA433200Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11488_11520 : List CellEndpoint := [
  ⟨3607290,3886288⟩,
  ⟨3607243,3886246⟩,
  ⟨3607197,3886204⟩,
  ⟨3607150,3886161⟩,
  ⟨3607104,3886119⟩,
  ⟨3607058,3886077⟩,
  ⟨3607011,3886035⟩,
  ⟨3606965,3885992⟩,
  ⟨3606918,3885950⟩,
  ⟨3606872,3885908⟩,
  ⟨3606826,3885866⟩,
  ⟨3606779,3885823⟩,
  ⟨3606733,3885781⟩,
  ⟨3606686,3885739⟩,
  ⟨3606640,3885697⟩,
  ⟨3606594,3885654⟩,
  ⟨3606547,3885612⟩,
  ⟨3606501,3885570⟩,
  ⟨3606454,3885528⟩,
  ⟨3606408,3885486⟩,
  ⟨3606362,3885443⟩,
  ⟨3606315,3885401⟩,
  ⟨3606269,3885359⟩,
  ⟨3606223,3885317⟩,
  ⟨3606176,3885274⟩,
  ⟨3606130,3885232⟩,
  ⟨3606083,3885190⟩,
  ⟨3606037,3885148⟩,
  ⟨3605991,3885106⟩,
  ⟨3605944,3885063⟩,
  ⟨3605898,3885021⟩,
  ⟨3605852,3884979⟩
]

theorem screenA433200Block11488_11520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11488 screenA433200Boundary11520 screenA433200Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11488 screenA433200Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11520_11552 : List CellEndpoint := [
  ⟨3605805,3884937⟩,
  ⟨3605759,3884895⟩,
  ⟨3605713,3884853⟩,
  ⟨3605666,3884810⟩,
  ⟨3605620,3884768⟩,
  ⟨3605574,3884726⟩,
  ⟨3605527,3884684⟩,
  ⟨3605481,3884642⟩,
  ⟨3605435,3884600⟩,
  ⟨3605389,3884557⟩,
  ⟨3605342,3884515⟩,
  ⟨3605296,3884473⟩,
  ⟨3605250,3884431⟩,
  ⟨3605203,3884389⟩,
  ⟨3605157,3884347⟩,
  ⟨3605111,3884305⟩,
  ⟨3605064,3884262⟩,
  ⟨3605018,3884220⟩,
  ⟨3604972,3884178⟩,
  ⟨3604926,3884136⟩,
  ⟨3604879,3884094⟩,
  ⟨3604833,3884052⟩,
  ⟨3604787,3884010⟩,
  ⟨3604741,3883968⟩,
  ⟨3604694,3883926⟩,
  ⟨3604648,3883883⟩,
  ⟨3604602,3883841⟩,
  ⟨3604556,3883799⟩,
  ⟨3604509,3883757⟩,
  ⟨3604463,3883715⟩,
  ⟨3604417,3883673⟩,
  ⟨3604371,3883631⟩
]

theorem screenA433200Block11520_11552 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11520 screenA433200Boundary11552 screenA433200Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11520 screenA433200Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11552_11584 : List CellEndpoint := [
  ⟨3604324,3883589⟩,
  ⟨3604278,3883547⟩,
  ⟨3604232,3883505⟩,
  ⟨3604186,3883463⟩,
  ⟨3604139,3883421⟩,
  ⟨3604093,3883379⟩,
  ⟨3604047,3883336⟩,
  ⟨3604001,3883294⟩,
  ⟨3603955,3883252⟩,
  ⟨3603908,3883210⟩,
  ⟨3603862,3883168⟩,
  ⟨3603816,3883126⟩,
  ⟨3603770,3883084⟩,
  ⟨3603724,3883042⟩,
  ⟨3603678,3883000⟩,
  ⟨3603631,3882958⟩,
  ⟨3603585,3882916⟩,
  ⟨3603539,3882874⟩,
  ⟨3603493,3882832⟩,
  ⟨3603447,3882790⟩,
  ⟨3603400,3882748⟩,
  ⟨3603354,3882706⟩,
  ⟨3603308,3882664⟩,
  ⟨3603262,3882622⟩,
  ⟨3603216,3882580⟩,
  ⟨3603170,3882538⟩,
  ⟨3603123,3882496⟩,
  ⟨3603077,3882454⟩,
  ⟨3603031,3882412⟩,
  ⟨3602985,3882370⟩,
  ⟨3602939,3882328⟩,
  ⟨3602893,3882286⟩
]

theorem screenA433200Block11552_11584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11552 screenA433200Boundary11584 screenA433200Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11552 screenA433200Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11584_11616 : List CellEndpoint := [
  ⟨3602847,3882244⟩,
  ⟨3602800,3882202⟩,
  ⟨3602754,3882160⟩,
  ⟨3602708,3882118⟩,
  ⟨3602662,3882076⟩,
  ⟨3602616,3882034⟩,
  ⟨3602570,3881992⟩,
  ⟨3602524,3881950⟩,
  ⟨3602478,3881908⟩,
  ⟨3602431,3881866⟩,
  ⟨3602385,3881825⟩,
  ⟨3602339,3881783⟩,
  ⟨3602293,3881741⟩,
  ⟨3602247,3881699⟩,
  ⟨3602201,3881657⟩,
  ⟨3602155,3881615⟩,
  ⟨3602109,3881573⟩,
  ⟨3602063,3881531⟩,
  ⟨3602017,3881489⟩,
  ⟨3601971,3881447⟩,
  ⟨3601924,3881405⟩,
  ⟨3601878,3881363⟩,
  ⟨3601832,3881321⟩,
  ⟨3601786,3881280⟩,
  ⟨3601740,3881238⟩,
  ⟨3601694,3881196⟩,
  ⟨3601648,3881154⟩,
  ⟨3601602,3881112⟩,
  ⟨3601556,3881070⟩,
  ⟨3601510,3881028⟩,
  ⟨3601464,3880986⟩,
  ⟨3601418,3880944⟩
]

theorem screenA433200Block11584_11616 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11584 screenA433200Boundary11616 screenA433200Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11584 screenA433200Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11616_11648 : List CellEndpoint := [
  ⟨3601372,3880903⟩,
  ⟨3601326,3880861⟩,
  ⟨3601280,3880819⟩,
  ⟨3601234,3880777⟩,
  ⟨3601188,3880735⟩,
  ⟨3601142,3880693⟩,
  ⟨3601096,3880651⟩,
  ⟨3601050,3880610⟩,
  ⟨3601004,3880568⟩,
  ⟨3600958,3880526⟩,
  ⟨3600912,3880484⟩,
  ⟨3600866,3880442⟩,
  ⟨3600820,3880400⟩,
  ⟨3600774,3880359⟩,
  ⟨3600728,3880317⟩,
  ⟨3600682,3880275⟩,
  ⟨3600636,3880233⟩,
  ⟨3600590,3880191⟩,
  ⟨3600544,3880149⟩,
  ⟨3600498,3880108⟩,
  ⟨3600452,3880066⟩,
  ⟨3600406,3880024⟩,
  ⟨3600360,3879982⟩,
  ⟨3600314,3879940⟩,
  ⟨3600268,3879899⟩,
  ⟨3600222,3879857⟩,
  ⟨3600176,3879815⟩,
  ⟨3600130,3879773⟩,
  ⟨3600084,3879732⟩,
  ⟨3600038,3879690⟩,
  ⟨3599992,3879648⟩,
  ⟨3599946,3879606⟩
]

theorem screenA433200Block11616_11648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11616 screenA433200Boundary11648 screenA433200Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11616 screenA433200Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11648_11680 : List CellEndpoint := [
  ⟨3599900,3879564⟩,
  ⟨3599854,3879523⟩,
  ⟨3599808,3879481⟩,
  ⟨3599762,3879439⟩,
  ⟨3599717,3879397⟩,
  ⟨3599671,3879356⟩,
  ⟨3599625,3879314⟩,
  ⟨3599579,3879272⟩,
  ⟨3599533,3879230⟩,
  ⟨3599487,3879189⟩,
  ⟨3599441,3879147⟩,
  ⟨3599395,3879105⟩,
  ⟨3599349,3879063⟩,
  ⟨3599303,3879022⟩,
  ⟨3599258,3878980⟩,
  ⟨3599212,3878938⟩,
  ⟨3599166,3878897⟩,
  ⟨3599120,3878855⟩,
  ⟨3599074,3878813⟩,
  ⟨3599028,3878771⟩,
  ⟨3598982,3878730⟩,
  ⟨3598936,3878688⟩,
  ⟨3598891,3878646⟩,
  ⟨3598845,3878605⟩,
  ⟨3598799,3878563⟩,
  ⟨3598753,3878521⟩,
  ⟨3598707,3878480⟩,
  ⟨3598661,3878438⟩,
  ⟨3598615,3878396⟩,
  ⟨3598570,3878354⟩,
  ⟨3598524,3878313⟩,
  ⟨3598478,3878271⟩
]

theorem screenA433200Block11648_11680 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11648 screenA433200Boundary11680 screenA433200Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11648 screenA433200Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11680_11712 : List CellEndpoint := [
  ⟨3598432,3878229⟩,
  ⟨3598386,3878188⟩,
  ⟨3598340,3878146⟩,
  ⟨3598295,3878104⟩,
  ⟨3598249,3878063⟩,
  ⟨3598203,3878021⟩,
  ⟨3598157,3877980⟩,
  ⟨3598111,3877938⟩,
  ⟨3598066,3877896⟩,
  ⟨3598020,3877855⟩,
  ⟨3597974,3877813⟩,
  ⟨3597928,3877771⟩,
  ⟨3597882,3877730⟩,
  ⟨3597837,3877688⟩,
  ⟨3597791,3877646⟩,
  ⟨3597745,3877605⟩,
  ⟨3597699,3877563⟩,
  ⟨3597653,3877522⟩,
  ⟨3597608,3877480⟩,
  ⟨3597562,3877438⟩,
  ⟨3597516,3877397⟩,
  ⟨3597470,3877355⟩,
  ⟨3597425,3877314⟩,
  ⟨3597379,3877272⟩,
  ⟨3597333,3877230⟩,
  ⟨3597287,3877189⟩,
  ⟨3597242,3877147⟩,
  ⟨3597196,3877106⟩,
  ⟨3597150,3877064⟩,
  ⟨3597104,3877022⟩,
  ⟨3597059,3876981⟩,
  ⟨3597013,3876939⟩
]

theorem screenA433200Block11680_11712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11680 screenA433200Boundary11712 screenA433200Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11680 screenA433200Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11712_11744 : List CellEndpoint := [
  ⟨3596967,3876898⟩,
  ⟨3596921,3876856⟩,
  ⟨3596876,3876815⟩,
  ⟨3596830,3876773⟩,
  ⟨3596784,3876732⟩,
  ⟨3596738,3876690⟩,
  ⟨3596693,3876648⟩,
  ⟨3596647,3876607⟩,
  ⟨3596601,3876565⟩,
  ⟨3596556,3876524⟩,
  ⟨3596510,3876482⟩,
  ⟨3596464,3876441⟩,
  ⟨3596418,3876399⟩,
  ⟨3596373,3876358⟩,
  ⟨3596327,3876316⟩,
  ⟨3596281,3876275⟩,
  ⟨3596236,3876233⟩,
  ⟨3596190,3876192⟩,
  ⟨3596144,3876150⟩,
  ⟨3596099,3876109⟩,
  ⟨3596053,3876067⟩,
  ⟨3596007,3876026⟩,
  ⟨3595962,3875984⟩,
  ⟨3595916,3875943⟩,
  ⟨3595870,3875901⟩,
  ⟨3595825,3875860⟩,
  ⟨3595779,3875818⟩,
  ⟨3595733,3875777⟩,
  ⟨3595688,3875735⟩,
  ⟨3595642,3875694⟩,
  ⟨3595596,3875652⟩,
  ⟨3595551,3875611⟩
]

theorem screenA433200Block11712_11744 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11712 screenA433200Boundary11744 screenA433200Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11712 screenA433200Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11744_11776 : List CellEndpoint := [
  ⟨3595505,3875569⟩,
  ⟨3595459,3875528⟩,
  ⟨3595414,3875486⟩,
  ⟨3595368,3875445⟩,
  ⟨3595323,3875403⟩,
  ⟨3595277,3875362⟩,
  ⟨3595231,3875321⟩,
  ⟨3595186,3875279⟩,
  ⟨3595140,3875238⟩,
  ⟨3595094,3875196⟩,
  ⟨3595049,3875155⟩,
  ⟨3595003,3875113⟩,
  ⟨3594958,3875072⟩,
  ⟨3594912,3875031⟩,
  ⟨3594866,3874989⟩,
  ⟨3594821,3874948⟩,
  ⟨3594775,3874906⟩,
  ⟨3594730,3874865⟩,
  ⟨3594684,3874823⟩,
  ⟨3594638,3874782⟩,
  ⟨3594593,3874741⟩,
  ⟨3594547,3874699⟩,
  ⟨3594502,3874658⟩,
  ⟨3594456,3874616⟩,
  ⟨3594411,3874575⟩,
  ⟨3594365,3874534⟩,
  ⟨3594319,3874492⟩,
  ⟨3594274,3874451⟩,
  ⟨3594228,3874410⟩,
  ⟨3594183,3874368⟩,
  ⟨3594137,3874327⟩,
  ⟨3594092,3874285⟩
]

theorem screenA433200Block11744_11776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11744 screenA433200Boundary11776 screenA433200Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11744 screenA433200Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11264_11328 : List CellEndpoint := screenA433200Rows11264_11296++screenA433200Rows11296_11328
theorem screenA433200Block11264_11328 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary11328 screenA433200Rows11264_11328 :=
  screenA433200Block11264_11296.append screenA433200Block11296_11328

def screenA433200Rows11328_11392 : List CellEndpoint := screenA433200Rows11328_11360++screenA433200Rows11360_11392
theorem screenA433200Block11328_11392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11328 screenA433200Boundary11392 screenA433200Rows11328_11392 :=
  screenA433200Block11328_11360.append screenA433200Block11360_11392

def screenA433200Rows11264_11392 : List CellEndpoint := screenA433200Rows11264_11328++screenA433200Rows11328_11392
theorem screenA433200Block11264_11392 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary11392 screenA433200Rows11264_11392 :=
  screenA433200Block11264_11328.append screenA433200Block11328_11392

def screenA433200Rows11392_11456 : List CellEndpoint := screenA433200Rows11392_11424++screenA433200Rows11424_11456
theorem screenA433200Block11392_11456 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11392 screenA433200Boundary11456 screenA433200Rows11392_11456 :=
  screenA433200Block11392_11424.append screenA433200Block11424_11456

def screenA433200Rows11456_11520 : List CellEndpoint := screenA433200Rows11456_11488++screenA433200Rows11488_11520
theorem screenA433200Block11456_11520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11456 screenA433200Boundary11520 screenA433200Rows11456_11520 :=
  screenA433200Block11456_11488.append screenA433200Block11488_11520

def screenA433200Rows11392_11520 : List CellEndpoint := screenA433200Rows11392_11456++screenA433200Rows11456_11520
theorem screenA433200Block11392_11520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11392 screenA433200Boundary11520 screenA433200Rows11392_11520 :=
  screenA433200Block11392_11456.append screenA433200Block11456_11520

def screenA433200Rows11264_11520 : List CellEndpoint := screenA433200Rows11264_11392++screenA433200Rows11392_11520
theorem screenA433200Block11264_11520 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary11520 screenA433200Rows11264_11520 :=
  screenA433200Block11264_11392.append screenA433200Block11392_11520

def screenA433200Rows11520_11584 : List CellEndpoint := screenA433200Rows11520_11552++screenA433200Rows11552_11584
theorem screenA433200Block11520_11584 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11520 screenA433200Boundary11584 screenA433200Rows11520_11584 :=
  screenA433200Block11520_11552.append screenA433200Block11552_11584

def screenA433200Rows11584_11648 : List CellEndpoint := screenA433200Rows11584_11616++screenA433200Rows11616_11648
theorem screenA433200Block11584_11648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11584 screenA433200Boundary11648 screenA433200Rows11584_11648 :=
  screenA433200Block11584_11616.append screenA433200Block11616_11648

def screenA433200Rows11520_11648 : List CellEndpoint := screenA433200Rows11520_11584++screenA433200Rows11584_11648
theorem screenA433200Block11520_11648 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11520 screenA433200Boundary11648 screenA433200Rows11520_11648 :=
  screenA433200Block11520_11584.append screenA433200Block11584_11648

def screenA433200Rows11648_11712 : List CellEndpoint := screenA433200Rows11648_11680++screenA433200Rows11680_11712
theorem screenA433200Block11648_11712 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11648 screenA433200Boundary11712 screenA433200Rows11648_11712 :=
  screenA433200Block11648_11680.append screenA433200Block11680_11712

def screenA433200Rows11712_11776 : List CellEndpoint := screenA433200Rows11712_11744++screenA433200Rows11744_11776
theorem screenA433200Block11712_11776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11712 screenA433200Boundary11776 screenA433200Rows11712_11776 :=
  screenA433200Block11712_11744.append screenA433200Block11744_11776

def screenA433200Rows11648_11776 : List CellEndpoint := screenA433200Rows11648_11712++screenA433200Rows11712_11776
theorem screenA433200Block11648_11776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11648 screenA433200Boundary11776 screenA433200Rows11648_11776 :=
  screenA433200Block11648_11712.append screenA433200Block11712_11776

def screenA433200Rows11520_11776 : List CellEndpoint := screenA433200Rows11520_11648++screenA433200Rows11648_11776
theorem screenA433200Block11520_11776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11520 screenA433200Boundary11776 screenA433200Rows11520_11776 :=
  screenA433200Block11520_11648.append screenA433200Block11648_11776

def screenA433200Rows11264_11776 : List CellEndpoint := screenA433200Rows11264_11520++screenA433200Rows11520_11776
theorem screenA433200Block11264_11776 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11264 screenA433200Boundary11776 screenA433200Rows11264_11776 :=
  screenA433200Block11264_11520.append screenA433200Block11520_11776

end V8.RealModel.ScreenGrid
