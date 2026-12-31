import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows13312_13344 : List CellEndpoint := [
  ⟨3592174,3874103⟩,
  ⟨3592133,3874066⟩,
  ⟨3592093,3874030⟩,
  ⟨3592052,3873993⟩,
  ⟨3592011,3873957⟩,
  ⟨3591971,3873920⟩,
  ⟨3591930,3873883⟩,
  ⟨3591890,3873847⟩,
  ⟨3591849,3873810⟩,
  ⟨3591808,3873774⟩,
  ⟨3591768,3873737⟩,
  ⟨3591727,3873701⟩,
  ⟨3591687,3873664⟩,
  ⟨3591646,3873627⟩,
  ⟨3591605,3873591⟩,
  ⟨3591565,3873554⟩,
  ⟨3591524,3873518⟩,
  ⟨3591484,3873481⟩,
  ⟨3591443,3873445⟩,
  ⟨3591403,3873408⟩,
  ⟨3591362,3873372⟩,
  ⟨3591322,3873335⟩,
  ⟨3591281,3873299⟩,
  ⟨3591240,3873262⟩,
  ⟨3591200,3873225⟩,
  ⟨3591159,3873189⟩,
  ⟨3591119,3873152⟩,
  ⟨3591078,3873116⟩,
  ⟨3591038,3873079⟩,
  ⟨3590997,3873043⟩,
  ⟨3590957,3873006⟩,
  ⟨3590916,3872970⟩
]

theorem screenB546400Block13312_13344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary13344 screenB546400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13312 screenB546400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13344_13376 : List CellEndpoint := [
  ⟨3590875,3872933⟩,
  ⟨3590835,3872897⟩,
  ⟨3590794,3872860⟩,
  ⟨3590754,3872824⟩,
  ⟨3590713,3872787⟩,
  ⟨3590673,3872751⟩,
  ⟨3590632,3872714⟩,
  ⟨3590592,3872678⟩,
  ⟨3590551,3872641⟩,
  ⟨3590511,3872605⟩,
  ⟨3590470,3872568⟩,
  ⟨3590430,3872532⟩,
  ⟨3590389,3872495⟩,
  ⟨3590349,3872459⟩,
  ⟨3590308,3872422⟩,
  ⟨3590268,3872386⟩,
  ⟨3590227,3872349⟩,
  ⟨3590187,3872313⟩,
  ⟨3590146,3872276⟩,
  ⟨3590106,3872240⟩,
  ⟨3590065,3872203⟩,
  ⟨3590025,3872167⟩,
  ⟨3589984,3872131⟩,
  ⟨3589944,3872094⟩,
  ⟨3589903,3872058⟩,
  ⟨3589863,3872021⟩,
  ⟨3589822,3871985⟩,
  ⟨3589782,3871948⟩,
  ⟨3589741,3871912⟩,
  ⟨3589701,3871875⟩,
  ⟨3589660,3871839⟩,
  ⟨3589620,3871802⟩
]

theorem screenB546400Block13344_13376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13344 screenB546400Boundary13376 screenB546400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13344 screenB546400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13376_13408 : List CellEndpoint := [
  ⟨3589579,3871766⟩,
  ⟨3589539,3871730⟩,
  ⟨3589499,3871693⟩,
  ⟨3589458,3871657⟩,
  ⟨3589418,3871620⟩,
  ⟨3589377,3871584⟩,
  ⟨3589337,3871547⟩,
  ⟨3589296,3871511⟩,
  ⟨3589256,3871475⟩,
  ⟨3589215,3871438⟩,
  ⟨3589175,3871402⟩,
  ⟨3589135,3871365⟩,
  ⟨3589094,3871329⟩,
  ⟨3589054,3871293⟩,
  ⟨3589013,3871256⟩,
  ⟨3588973,3871220⟩,
  ⟨3588932,3871183⟩,
  ⟨3588892,3871147⟩,
  ⟨3588852,3871111⟩,
  ⟨3588811,3871074⟩,
  ⟨3588771,3871038⟩,
  ⟨3588730,3871001⟩,
  ⟨3588690,3870965⟩,
  ⟨3588649,3870929⟩,
  ⟨3588609,3870892⟩,
  ⟨3588569,3870856⟩,
  ⟨3588528,3870819⟩,
  ⟨3588488,3870783⟩,
  ⟨3588447,3870747⟩,
  ⟨3588407,3870710⟩,
  ⟨3588367,3870674⟩,
  ⟨3588326,3870638⟩
]

theorem screenB546400Block13376_13408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13376 screenB546400Boundary13408 screenB546400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13376 screenB546400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13408_13440 : List CellEndpoint := [
  ⟨3588286,3870601⟩,
  ⟨3588245,3870565⟩,
  ⟨3588205,3870529⟩,
  ⟨3588165,3870492⟩,
  ⟨3588124,3870456⟩,
  ⟨3588084,3870419⟩,
  ⟨3588044,3870383⟩,
  ⟨3588003,3870347⟩,
  ⟨3587963,3870310⟩,
  ⟨3587923,3870274⟩,
  ⟨3587882,3870238⟩,
  ⟨3587842,3870201⟩,
  ⟨3587801,3870165⟩,
  ⟨3587761,3870129⟩,
  ⟨3587721,3870092⟩,
  ⟨3587680,3870056⟩,
  ⟨3587640,3870020⟩,
  ⟨3587600,3869983⟩,
  ⟨3587559,3869947⟩,
  ⟨3587519,3869911⟩,
  ⟨3587479,3869875⟩,
  ⟨3587438,3869838⟩,
  ⟨3587398,3869802⟩,
  ⟨3587358,3869766⟩,
  ⟨3587317,3869729⟩,
  ⟨3587277,3869693⟩,
  ⟨3587237,3869657⟩,
  ⟨3587196,3869620⟩,
  ⟨3587156,3869584⟩,
  ⟨3587116,3869548⟩,
  ⟨3587075,3869512⟩,
  ⟨3587035,3869475⟩
]

theorem screenB546400Block13408_13440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13408 screenB546400Boundary13440 screenB546400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13408 screenB546400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13440_13472 : List CellEndpoint := [
  ⟨3586995,3869439⟩,
  ⟨3586954,3869403⟩,
  ⟨3586914,3869366⟩,
  ⟨3586874,3869330⟩,
  ⟨3586834,3869294⟩,
  ⟨3586793,3869258⟩,
  ⟨3586753,3869221⟩,
  ⟨3586713,3869185⟩,
  ⟨3586672,3869149⟩,
  ⟨3586632,3869112⟩,
  ⟨3586592,3869076⟩,
  ⟨3586552,3869040⟩,
  ⟨3586511,3869004⟩,
  ⟨3586471,3868967⟩,
  ⟨3586431,3868931⟩,
  ⟨3586390,3868895⟩,
  ⟨3586350,3868859⟩,
  ⟨3586310,3868822⟩,
  ⟨3586270,3868786⟩,
  ⟨3586229,3868750⟩,
  ⟨3586189,3868714⟩,
  ⟨3586149,3868678⟩,
  ⟨3586109,3868641⟩,
  ⟨3586068,3868605⟩,
  ⟨3586028,3868569⟩,
  ⟨3585988,3868533⟩,
  ⟨3585948,3868496⟩,
  ⟨3585907,3868460⟩,
  ⟨3585867,3868424⟩,
  ⟨3585827,3868388⟩,
  ⟨3585787,3868352⟩,
  ⟨3585746,3868315⟩
]

theorem screenB546400Block13440_13472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13440 screenB546400Boundary13472 screenB546400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13440 screenB546400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13472_13504 : List CellEndpoint := [
  ⟨3585706,3868279⟩,
  ⟨3585666,3868243⟩,
  ⟨3585626,3868207⟩,
  ⟨3585586,3868170⟩,
  ⟨3585545,3868134⟩,
  ⟨3585505,3868098⟩,
  ⟨3585465,3868062⟩,
  ⟨3585425,3868026⟩,
  ⟨3585384,3867990⟩,
  ⟨3585344,3867953⟩,
  ⟨3585304,3867917⟩,
  ⟨3585264,3867881⟩,
  ⟨3585224,3867845⟩,
  ⟨3585183,3867809⟩,
  ⟨3585143,3867772⟩,
  ⟨3585103,3867736⟩,
  ⟨3585063,3867700⟩,
  ⟨3585023,3867664⟩,
  ⟨3584982,3867628⟩,
  ⟨3584942,3867592⟩,
  ⟨3584902,3867555⟩,
  ⟨3584862,3867519⟩,
  ⟨3584822,3867483⟩,
  ⟨3584781,3867447⟩,
  ⟨3584741,3867411⟩,
  ⟨3584701,3867375⟩,
  ⟨3584661,3867339⟩,
  ⟨3584621,3867302⟩,
  ⟨3584581,3867266⟩,
  ⟨3584540,3867230⟩,
  ⟨3584500,3867194⟩,
  ⟨3584460,3867158⟩
]

theorem screenB546400Block13472_13504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13472 screenB546400Boundary13504 screenB546400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13472 screenB546400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13504_13536 : List CellEndpoint := [
  ⟨3584420,3867122⟩,
  ⟨3584380,3867086⟩,
  ⟨3584340,3867049⟩,
  ⟨3584299,3867013⟩,
  ⟨3584259,3866977⟩,
  ⟨3584219,3866941⟩,
  ⟨3584179,3866905⟩,
  ⟨3584139,3866869⟩,
  ⟨3584099,3866833⟩,
  ⟨3584059,3866797⟩,
  ⟨3584018,3866761⟩,
  ⟨3583978,3866724⟩,
  ⟨3583938,3866688⟩,
  ⟨3583898,3866652⟩,
  ⟨3583858,3866616⟩,
  ⟨3583818,3866580⟩,
  ⟨3583778,3866544⟩,
  ⟨3583738,3866508⟩,
  ⟨3583697,3866472⟩,
  ⟨3583657,3866436⟩,
  ⟨3583617,3866400⟩,
  ⟨3583577,3866363⟩,
  ⟨3583537,3866327⟩,
  ⟨3583497,3866291⟩,
  ⟨3583457,3866255⟩,
  ⟨3583417,3866219⟩,
  ⟨3583377,3866183⟩,
  ⟨3583336,3866147⟩,
  ⟨3583296,3866111⟩,
  ⟨3583256,3866075⟩,
  ⟨3583216,3866039⟩,
  ⟨3583176,3866003⟩
]

theorem screenB546400Block13504_13536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13504 screenB546400Boundary13536 screenB546400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13504 screenB546400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13536_13568 : List CellEndpoint := [
  ⟨3583136,3865967⟩,
  ⟨3583096,3865931⟩,
  ⟨3583056,3865895⟩,
  ⟨3583016,3865859⟩,
  ⟨3582976,3865823⟩,
  ⟨3582936,3865786⟩,
  ⟨3582895,3865750⟩,
  ⟨3582855,3865714⟩,
  ⟨3582815,3865678⟩,
  ⟨3582775,3865642⟩,
  ⟨3582735,3865606⟩,
  ⟨3582695,3865570⟩,
  ⟨3582655,3865534⟩,
  ⟨3582615,3865498⟩,
  ⟨3582575,3865462⟩,
  ⟨3582535,3865426⟩,
  ⟨3582495,3865390⟩,
  ⟨3582455,3865354⟩,
  ⟨3582415,3865318⟩,
  ⟨3582375,3865282⟩,
  ⟨3582335,3865246⟩,
  ⟨3582295,3865210⟩,
  ⟨3582255,3865174⟩,
  ⟨3582215,3865138⟩,
  ⟨3582174,3865102⟩,
  ⟨3582134,3865066⟩,
  ⟨3582094,3865030⟩,
  ⟨3582054,3864994⟩,
  ⟨3582014,3864958⟩,
  ⟨3581974,3864922⟩,
  ⟨3581934,3864886⟩,
  ⟨3581894,3864850⟩
]

theorem screenB546400Block13536_13568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13536 screenB546400Boundary13568 screenB546400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13536 screenB546400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13568_13600 : List CellEndpoint := [
  ⟨3581854,3864814⟩,
  ⟨3581814,3864778⟩,
  ⟨3581774,3864742⟩,
  ⟨3581734,3864706⟩,
  ⟨3581694,3864670⟩,
  ⟨3581654,3864634⟩,
  ⟨3581614,3864598⟩,
  ⟨3581574,3864562⟩,
  ⟨3581534,3864526⟩,
  ⟨3581494,3864490⟩,
  ⟨3581454,3864454⟩,
  ⟨3581414,3864419⟩,
  ⟨3581374,3864383⟩,
  ⟨3581334,3864347⟩,
  ⟨3581294,3864311⟩,
  ⟨3581254,3864275⟩,
  ⟨3581214,3864239⟩,
  ⟨3581174,3864203⟩,
  ⟨3581135,3864167⟩,
  ⟨3581095,3864131⟩,
  ⟨3581055,3864095⟩,
  ⟨3581015,3864059⟩,
  ⟨3580975,3864023⟩,
  ⟨3580935,3863987⟩,
  ⟨3580895,3863951⟩,
  ⟨3580855,3863915⟩,
  ⟨3580815,3863879⟩,
  ⟨3580775,3863844⟩,
  ⟨3580735,3863808⟩,
  ⟨3580695,3863772⟩,
  ⟨3580655,3863736⟩,
  ⟨3580615,3863700⟩
]

theorem screenB546400Block13568_13600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13568 screenB546400Boundary13600 screenB546400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13568 screenB546400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13600_13632 : List CellEndpoint := [
  ⟨3580575,3863664⟩,
  ⟨3580535,3863628⟩,
  ⟨3580495,3863592⟩,
  ⟨3580455,3863556⟩,
  ⟨3580415,3863520⟩,
  ⟨3580376,3863485⟩,
  ⟨3580336,3863449⟩,
  ⟨3580296,3863413⟩,
  ⟨3580256,3863377⟩,
  ⟨3580216,3863341⟩,
  ⟨3580176,3863305⟩,
  ⟨3580136,3863269⟩,
  ⟨3580096,3863233⟩,
  ⟨3580056,3863197⟩,
  ⟨3580016,3863162⟩,
  ⟨3579976,3863126⟩,
  ⟨3579936,3863090⟩,
  ⟨3579897,3863054⟩,
  ⟨3579857,3863018⟩,
  ⟨3579817,3862982⟩,
  ⟨3579777,3862946⟩,
  ⟨3579737,3862911⟩,
  ⟨3579697,3862875⟩,
  ⟨3579657,3862839⟩,
  ⟨3579617,3862803⟩,
  ⟨3579578,3862767⟩,
  ⟨3579538,3862731⟩,
  ⟨3579498,3862695⟩,
  ⟨3579458,3862660⟩,
  ⟨3579418,3862624⟩,
  ⟨3579378,3862588⟩,
  ⟨3579338,3862552⟩
]

theorem screenB546400Block13600_13632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13600 screenB546400Boundary13632 screenB546400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13600 screenB546400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13632_13664 : List CellEndpoint := [
  ⟨3579298,3862516⟩,
  ⟨3579259,3862480⟩,
  ⟨3579219,3862445⟩,
  ⟨3579179,3862409⟩,
  ⟨3579139,3862373⟩,
  ⟨3579099,3862337⟩,
  ⟨3579059,3862301⟩,
  ⟨3579019,3862265⟩,
  ⟨3578980,3862230⟩,
  ⟨3578940,3862194⟩,
  ⟨3578900,3862158⟩,
  ⟨3578860,3862122⟩,
  ⟨3578820,3862086⟩,
  ⟨3578780,3862051⟩,
  ⟨3578741,3862015⟩,
  ⟨3578701,3861979⟩,
  ⟨3578661,3861943⟩,
  ⟨3578621,3861907⟩,
  ⟨3578581,3861872⟩,
  ⟨3578542,3861836⟩,
  ⟨3578502,3861800⟩,
  ⟨3578462,3861764⟩,
  ⟨3578422,3861729⟩,
  ⟨3578382,3861693⟩,
  ⟨3578342,3861657⟩,
  ⟨3578303,3861621⟩,
  ⟨3578263,3861585⟩,
  ⟨3578223,3861550⟩,
  ⟨3578183,3861514⟩,
  ⟨3578143,3861478⟩,
  ⟨3578104,3861442⟩,
  ⟨3578064,3861407⟩
]

theorem screenB546400Block13632_13664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13632 screenB546400Boundary13664 screenB546400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13632 screenB546400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13664_13696 : List CellEndpoint := [
  ⟨3578024,3861371⟩,
  ⟨3577984,3861335⟩,
  ⟨3577944,3861299⟩,
  ⟨3577905,3861264⟩,
  ⟨3577865,3861228⟩,
  ⟨3577825,3861192⟩,
  ⟨3577785,3861156⟩,
  ⟨3577746,3861121⟩,
  ⟨3577706,3861085⟩,
  ⟨3577666,3861049⟩,
  ⟨3577626,3861013⟩,
  ⟨3577586,3860978⟩,
  ⟨3577547,3860942⟩,
  ⟨3577507,3860906⟩,
  ⟨3577467,3860871⟩,
  ⟨3577427,3860835⟩,
  ⟨3577388,3860799⟩,
  ⟨3577348,3860763⟩,
  ⟨3577308,3860728⟩,
  ⟨3577268,3860692⟩,
  ⟨3577229,3860656⟩,
  ⟨3577189,3860621⟩,
  ⟨3577149,3860585⟩,
  ⟨3577109,3860549⟩,
  ⟨3577070,3860513⟩,
  ⟨3577030,3860478⟩,
  ⟨3576990,3860442⟩,
  ⟨3576950,3860406⟩,
  ⟨3576911,3860371⟩,
  ⟨3576871,3860335⟩,
  ⟨3576831,3860299⟩,
  ⟨3576792,3860264⟩
]

theorem screenB546400Block13664_13696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13664 screenB546400Boundary13696 screenB546400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13664 screenB546400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13696_13728 : List CellEndpoint := [
  ⟨3576752,3860228⟩,
  ⟨3576712,3860192⟩,
  ⟨3576672,3860157⟩,
  ⟨3576633,3860121⟩,
  ⟨3576593,3860085⟩,
  ⟨3576553,3860050⟩,
  ⟨3576514,3860014⟩,
  ⟨3576474,3859978⟩,
  ⟨3576434,3859943⟩,
  ⟨3576394,3859907⟩,
  ⟨3576355,3859871⟩,
  ⟨3576315,3859836⟩,
  ⟨3576275,3859800⟩,
  ⟨3576236,3859764⟩,
  ⟨3576196,3859729⟩,
  ⟨3576156,3859693⟩,
  ⟨3576117,3859657⟩,
  ⟨3576077,3859622⟩,
  ⟨3576037,3859586⟩,
  ⟨3575998,3859550⟩,
  ⟨3575958,3859515⟩,
  ⟨3575918,3859479⟩,
  ⟨3575879,3859443⟩,
  ⟨3575839,3859408⟩,
  ⟨3575799,3859372⟩,
  ⟨3575760,3859337⟩,
  ⟨3575720,3859301⟩,
  ⟨3575680,3859265⟩,
  ⟨3575641,3859230⟩,
  ⟨3575601,3859194⟩,
  ⟨3575561,3859158⟩,
  ⟨3575522,3859123⟩
]

theorem screenB546400Block13696_13728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13696 screenB546400Boundary13728 screenB546400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13696 screenB546400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13728_13760 : List CellEndpoint := [
  ⟨3575482,3859087⟩,
  ⟨3575442,3859052⟩,
  ⟨3575403,3859016⟩,
  ⟨3575363,3858980⟩,
  ⟨3575323,3858945⟩,
  ⟨3575284,3858909⟩,
  ⟨3575244,3858874⟩,
  ⟨3575204,3858838⟩,
  ⟨3575165,3858802⟩,
  ⟨3575125,3858767⟩,
  ⟨3575086,3858731⟩,
  ⟨3575046,3858696⟩,
  ⟨3575006,3858660⟩,
  ⟨3574967,3858625⟩,
  ⟨3574927,3858589⟩,
  ⟨3574888,3858553⟩,
  ⟨3574848,3858518⟩,
  ⟨3574808,3858482⟩,
  ⟨3574769,3858447⟩,
  ⟨3574729,3858411⟩,
  ⟨3574689,3858376⟩,
  ⟨3574650,3858340⟩,
  ⟨3574610,3858304⟩,
  ⟨3574571,3858269⟩,
  ⟨3574531,3858233⟩,
  ⟨3574492,3858198⟩,
  ⟨3574452,3858162⟩,
  ⟨3574412,3858127⟩,
  ⟨3574373,3858091⟩,
  ⟨3574333,3858056⟩,
  ⟨3574294,3858020⟩,
  ⟨3574254,3857985⟩
]

theorem screenB546400Block13728_13760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13728 screenB546400Boundary13760 screenB546400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13728 screenB546400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13760_13792 : List CellEndpoint := [
  ⟨3574214,3857949⟩,
  ⟨3574175,3857913⟩,
  ⟨3574135,3857878⟩,
  ⟨3574096,3857842⟩,
  ⟨3574056,3857807⟩,
  ⟨3574017,3857771⟩,
  ⟨3573977,3857736⟩,
  ⟨3573938,3857700⟩,
  ⟨3573898,3857665⟩,
  ⟨3573858,3857629⟩,
  ⟨3573819,3857594⟩,
  ⟨3573779,3857558⟩,
  ⟨3573740,3857523⟩,
  ⟨3573700,3857487⟩,
  ⟨3573661,3857452⟩,
  ⟨3573621,3857416⟩,
  ⟨3573582,3857381⟩,
  ⟨3573542,3857345⟩,
  ⟨3573503,3857310⟩,
  ⟨3573463,3857274⟩,
  ⟨3573423,3857239⟩,
  ⟨3573384,3857203⟩,
  ⟨3573344,3857168⟩,
  ⟨3573305,3857132⟩,
  ⟨3573265,3857097⟩,
  ⟨3573226,3857061⟩,
  ⟨3573186,3857026⟩,
  ⟨3573147,3856990⟩,
  ⟨3573107,3856955⟩,
  ⟨3573068,3856919⟩,
  ⟨3573028,3856884⟩,
  ⟨3572989,3856849⟩
]

theorem screenB546400Block13760_13792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13760 screenB546400Boundary13792 screenB546400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13760 screenB546400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13792_13824 : List CellEndpoint := [
  ⟨3572949,3856813⟩,
  ⟨3572910,3856778⟩,
  ⟨3572870,3856742⟩,
  ⟨3572831,3856707⟩,
  ⟨3572791,3856671⟩,
  ⟨3572752,3856636⟩,
  ⟨3572712,3856600⟩,
  ⟨3572673,3856565⟩,
  ⟨3572633,3856529⟩,
  ⟨3572594,3856494⟩,
  ⟨3572554,3856459⟩,
  ⟨3572515,3856423⟩,
  ⟨3572476,3856388⟩,
  ⟨3572436,3856352⟩,
  ⟨3572397,3856317⟩,
  ⟨3572357,3856281⟩,
  ⟨3572318,3856246⟩,
  ⟨3572278,3856211⟩,
  ⟨3572239,3856175⟩,
  ⟨3572199,3856140⟩,
  ⟨3572160,3856104⟩,
  ⟨3572120,3856069⟩,
  ⟨3572081,3856033⟩,
  ⟨3572041,3855998⟩,
  ⟨3572002,3855963⟩,
  ⟨3571963,3855927⟩,
  ⟨3571923,3855892⟩,
  ⟨3571884,3855856⟩,
  ⟨3571844,3855821⟩,
  ⟨3571805,3855786⟩,
  ⟨3571765,3855750⟩,
  ⟨3571726,3855715⟩
]

theorem screenB546400Block13792_13824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13792 screenB546400Boundary13824 screenB546400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13792 screenB546400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13824_13856 : List CellEndpoint := [
  ⟨3571686,3855679⟩,
  ⟨3571647,3855644⟩,
  ⟨3571608,3855609⟩,
  ⟨3571568,3855573⟩,
  ⟨3571529,3855538⟩,
  ⟨3571489,3855503⟩,
  ⟨3571450,3855467⟩,
  ⟨3571410,3855432⟩,
  ⟨3571371,3855396⟩,
  ⟨3571332,3855361⟩,
  ⟨3571292,3855326⟩,
  ⟨3571253,3855290⟩,
  ⟨3571213,3855255⟩,
  ⟨3571174,3855220⟩,
  ⟨3571135,3855184⟩,
  ⟨3571095,3855149⟩,
  ⟨3571056,3855114⟩,
  ⟨3571016,3855078⟩,
  ⟨3570977,3855043⟩,
  ⟨3570938,3855007⟩,
  ⟨3570898,3854972⟩,
  ⟨3570859,3854937⟩,
  ⟨3570819,3854901⟩,
  ⟨3570780,3854866⟩,
  ⟨3570741,3854831⟩,
  ⟨3570701,3854795⟩,
  ⟨3570662,3854760⟩,
  ⟨3570623,3854725⟩,
  ⟨3570583,3854689⟩,
  ⟨3570544,3854654⟩,
  ⟨3570504,3854619⟩,
  ⟨3570465,3854583⟩
]

theorem screenB546400Block13824_13856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13824 screenB546400Boundary13856 screenB546400Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13824 screenB546400Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13856_13888 : List CellEndpoint := [
  ⟨3570426,3854548⟩,
  ⟨3570386,3854513⟩,
  ⟨3570347,3854478⟩,
  ⟨3570308,3854442⟩,
  ⟨3570268,3854407⟩,
  ⟨3570229,3854372⟩,
  ⟨3570190,3854336⟩,
  ⟨3570150,3854301⟩,
  ⟨3570111,3854266⟩,
  ⟨3570072,3854230⟩,
  ⟨3570032,3854195⟩,
  ⟨3569993,3854160⟩,
  ⟨3569954,3854125⟩,
  ⟨3569914,3854089⟩,
  ⟨3569875,3854054⟩,
  ⟨3569836,3854019⟩,
  ⟨3569796,3853983⟩,
  ⟨3569757,3853948⟩,
  ⟨3569718,3853913⟩,
  ⟨3569678,3853878⟩,
  ⟨3569639,3853842⟩,
  ⟨3569600,3853807⟩,
  ⟨3569560,3853772⟩,
  ⟨3569521,3853737⟩,
  ⟨3569482,3853701⟩,
  ⟨3569442,3853666⟩,
  ⟨3569403,3853631⟩,
  ⟨3569364,3853595⟩,
  ⟨3569325,3853560⟩,
  ⟨3569285,3853525⟩,
  ⟨3569246,3853490⟩,
  ⟨3569207,3853454⟩
]

theorem screenB546400Block13856_13888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13856 screenB546400Boundary13888 screenB546400Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13856 screenB546400Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13888_13920 : List CellEndpoint := [
  ⟨3569167,3853419⟩,
  ⟨3569128,3853384⟩,
  ⟨3569089,3853349⟩,
  ⟨3569049,3853313⟩,
  ⟨3569010,3853278⟩,
  ⟨3568971,3853243⟩,
  ⟨3568932,3853208⟩,
  ⟨3568892,3853173⟩,
  ⟨3568853,3853137⟩,
  ⟨3568814,3853102⟩,
  ⟨3568775,3853067⟩,
  ⟨3568735,3853032⟩,
  ⟨3568696,3852996⟩,
  ⟨3568657,3852961⟩,
  ⟨3568618,3852926⟩,
  ⟨3568578,3852891⟩,
  ⟨3568539,3852856⟩,
  ⟨3568500,3852820⟩,
  ⟨3568461,3852785⟩,
  ⟨3568421,3852750⟩,
  ⟨3568382,3852715⟩,
  ⟨3568343,3852680⟩,
  ⟨3568304,3852644⟩,
  ⟨3568264,3852609⟩,
  ⟨3568225,3852574⟩,
  ⟨3568186,3852539⟩,
  ⟨3568147,3852504⟩,
  ⟨3568107,3852468⟩,
  ⟨3568068,3852433⟩,
  ⟨3568029,3852398⟩,
  ⟨3567990,3852363⟩,
  ⟨3567951,3852328⟩
]

theorem screenB546400Block13888_13920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13888 screenB546400Boundary13920 screenB546400Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13888 screenB546400Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13920_13952 : List CellEndpoint := [
  ⟨3567911,3852293⟩,
  ⟨3567872,3852257⟩,
  ⟨3567833,3852222⟩,
  ⟨3567794,3852187⟩,
  ⟨3567754,3852152⟩,
  ⟨3567715,3852117⟩,
  ⟨3567676,3852082⟩,
  ⟨3567637,3852046⟩,
  ⟨3567598,3852011⟩,
  ⟨3567559,3851976⟩,
  ⟨3567519,3851941⟩,
  ⟨3567480,3851906⟩,
  ⟨3567441,3851871⟩,
  ⟨3567402,3851836⟩,
  ⟨3567363,3851800⟩,
  ⟨3567323,3851765⟩,
  ⟨3567284,3851730⟩,
  ⟨3567245,3851695⟩,
  ⟨3567206,3851660⟩,
  ⟨3567167,3851625⟩,
  ⟨3567127,3851590⟩,
  ⟨3567088,3851554⟩,
  ⟨3567049,3851519⟩,
  ⟨3567010,3851484⟩,
  ⟨3566971,3851449⟩,
  ⟨3566932,3851414⟩,
  ⟨3566892,3851379⟩,
  ⟨3566853,3851344⟩,
  ⟨3566814,3851309⟩,
  ⟨3566775,3851274⟩,
  ⟨3566736,3851238⟩,
  ⟨3566697,3851203⟩
]

theorem screenB546400Block13920_13952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13920 screenB546400Boundary13952 screenB546400Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13920 screenB546400Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13952_13984 : List CellEndpoint := [
  ⟨3566658,3851168⟩,
  ⟨3566618,3851133⟩,
  ⟨3566579,3851098⟩,
  ⟨3566540,3851063⟩,
  ⟨3566501,3851028⟩,
  ⟨3566462,3850993⟩,
  ⟨3566423,3850958⟩,
  ⟨3566384,3850923⟩,
  ⟨3566344,3850887⟩,
  ⟨3566305,3850852⟩,
  ⟨3566266,3850817⟩,
  ⟨3566227,3850782⟩,
  ⟨3566188,3850747⟩,
  ⟨3566149,3850712⟩,
  ⟨3566110,3850677⟩,
  ⟨3566071,3850642⟩,
  ⟨3566032,3850607⟩,
  ⟨3565992,3850572⟩,
  ⟨3565953,3850537⟩,
  ⟨3565914,3850502⟩,
  ⟨3565875,3850467⟩,
  ⟨3565836,3850432⟩,
  ⟨3565797,3850397⟩,
  ⟨3565758,3850361⟩,
  ⟨3565719,3850326⟩,
  ⟨3565680,3850291⟩,
  ⟨3565640,3850256⟩,
  ⟨3565601,3850221⟩,
  ⟨3565562,3850186⟩,
  ⟨3565523,3850151⟩,
  ⟨3565484,3850116⟩,
  ⟨3565445,3850081⟩
]

theorem screenB546400Block13952_13984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13952 screenB546400Boundary13984 screenB546400Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13952 screenB546400Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13984_14016 : List CellEndpoint := [
  ⟨3565406,3850046⟩,
  ⟨3565367,3850011⟩,
  ⟨3565328,3849976⟩,
  ⟨3565289,3849941⟩,
  ⟨3565250,3849906⟩,
  ⟨3565211,3849871⟩,
  ⟨3565171,3849836⟩,
  ⟨3565132,3849801⟩,
  ⟨3565093,3849766⟩,
  ⟨3565054,3849731⟩,
  ⟨3565015,3849696⟩,
  ⟨3564976,3849661⟩,
  ⟨3564937,3849626⟩,
  ⟨3564898,3849591⟩,
  ⟨3564859,3849556⟩,
  ⟨3564820,3849521⟩,
  ⟨3564781,3849486⟩,
  ⟨3564742,3849451⟩,
  ⟨3564703,3849416⟩,
  ⟨3564664,3849381⟩,
  ⟨3564625,3849346⟩,
  ⟨3564586,3849311⟩,
  ⟨3564547,3849276⟩,
  ⟨3564508,3849241⟩,
  ⟨3564469,3849206⟩,
  ⟨3564430,3849171⟩,
  ⟨3564391,3849136⟩,
  ⟨3564352,3849101⟩,
  ⟨3564313,3849066⟩,
  ⟨3564274,3849031⟩,
  ⟨3564234,3848996⟩,
  ⟨3564195,3848961⟩
]

theorem screenB546400Block13984_14016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13984 screenB546400Boundary14016 screenB546400Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13984 screenB546400Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14016_14048 : List CellEndpoint := [
  ⟨3564156,3848926⟩,
  ⟨3564117,3848891⟩,
  ⟨3564078,3848856⟩,
  ⟨3564039,3848821⟩,
  ⟨3564000,3848786⟩,
  ⟨3563961,3848752⟩,
  ⟨3563922,3848717⟩,
  ⟨3563883,3848682⟩,
  ⟨3563844,3848647⟩,
  ⟨3563805,3848612⟩,
  ⟨3563766,3848577⟩,
  ⟨3563728,3848542⟩,
  ⟨3563689,3848507⟩,
  ⟨3563650,3848472⟩,
  ⟨3563611,3848437⟩,
  ⟨3563572,3848402⟩,
  ⟨3563533,3848367⟩,
  ⟨3563494,3848332⟩,
  ⟨3563455,3848297⟩,
  ⟨3563416,3848262⟩,
  ⟨3563377,3848228⟩,
  ⟨3563338,3848193⟩,
  ⟨3563299,3848158⟩,
  ⟨3563260,3848123⟩,
  ⟨3563221,3848088⟩,
  ⟨3563182,3848053⟩,
  ⟨3563143,3848018⟩,
  ⟨3563104,3847983⟩,
  ⟨3563065,3847948⟩,
  ⟨3563026,3847913⟩,
  ⟨3562987,3847879⟩,
  ⟨3562948,3847844⟩
]

theorem screenB546400Block14016_14048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14016 screenB546400Boundary14048 screenB546400Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14016 screenB546400Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14048_14080 : List CellEndpoint := [
  ⟨3562909,3847809⟩,
  ⟨3562870,3847774⟩,
  ⟨3562831,3847739⟩,
  ⟨3562793,3847704⟩,
  ⟨3562754,3847669⟩,
  ⟨3562715,3847634⟩,
  ⟨3562676,3847599⟩,
  ⟨3562637,3847565⟩,
  ⟨3562598,3847530⟩,
  ⟨3562559,3847495⟩,
  ⟨3562520,3847460⟩,
  ⟨3562481,3847425⟩,
  ⟨3562442,3847390⟩,
  ⟨3562403,3847355⟩,
  ⟨3562364,3847321⟩,
  ⟨3562326,3847286⟩,
  ⟨3562287,3847251⟩,
  ⟨3562248,3847216⟩,
  ⟨3562209,3847181⟩,
  ⟨3562170,3847146⟩,
  ⟨3562131,3847111⟩,
  ⟨3562092,3847077⟩,
  ⟨3562053,3847042⟩,
  ⟨3562014,3847007⟩,
  ⟨3561976,3846972⟩,
  ⟨3561937,3846937⟩,
  ⟨3561898,3846902⟩,
  ⟨3561859,3846868⟩,
  ⟨3561820,3846833⟩,
  ⟨3561781,3846798⟩,
  ⟨3561742,3846763⟩,
  ⟨3561703,3846728⟩
]

theorem screenB546400Block14048_14080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14048 screenB546400Boundary14080 screenB546400Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14048 screenB546400Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14080_14112 : List CellEndpoint := [
  ⟨3561664,3846693⟩,
  ⟨3561626,3846659⟩,
  ⟨3561587,3846624⟩,
  ⟨3561548,3846589⟩,
  ⟨3561509,3846554⟩,
  ⟨3561470,3846519⟩,
  ⟨3561431,3846485⟩,
  ⟨3561392,3846450⟩,
  ⟨3561354,3846415⟩,
  ⟨3561315,3846380⟩,
  ⟨3561276,3846345⟩,
  ⟨3561237,3846311⟩,
  ⟨3561198,3846276⟩,
  ⟨3561159,3846241⟩,
  ⟨3561121,3846206⟩,
  ⟨3561082,3846171⟩,
  ⟨3561043,3846137⟩,
  ⟨3561004,3846102⟩,
  ⟨3560965,3846067⟩,
  ⟨3560926,3846032⟩,
  ⟨3560888,3845998⟩,
  ⟨3560849,3845963⟩,
  ⟨3560810,3845928⟩,
  ⟨3560771,3845893⟩,
  ⟨3560732,3845858⟩,
  ⟨3560693,3845824⟩,
  ⟨3560655,3845789⟩,
  ⟨3560616,3845754⟩,
  ⟨3560577,3845719⟩,
  ⟨3560538,3845685⟩,
  ⟨3560499,3845650⟩,
  ⟨3560461,3845615⟩
]

theorem screenB546400Block14080_14112 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14080 screenB546400Boundary14112 screenB546400Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14080 screenB546400Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14112_14144 : List CellEndpoint := [
  ⟨3560422,3845580⟩,
  ⟨3560383,3845546⟩,
  ⟨3560344,3845511⟩,
  ⟨3560305,3845476⟩,
  ⟨3560267,3845441⟩,
  ⟨3560228,3845407⟩,
  ⟨3560189,3845372⟩,
  ⟨3560150,3845337⟩,
  ⟨3560111,3845302⟩,
  ⟨3560073,3845268⟩,
  ⟨3560034,3845233⟩,
  ⟨3559995,3845198⟩,
  ⟨3559956,3845164⟩,
  ⟨3559918,3845129⟩,
  ⟨3559879,3845094⟩,
  ⟨3559840,3845059⟩,
  ⟨3559801,3845025⟩,
  ⟨3559763,3844990⟩,
  ⟨3559724,3844955⟩,
  ⟨3559685,3844921⟩,
  ⟨3559646,3844886⟩,
  ⟨3559608,3844851⟩,
  ⟨3559569,3844816⟩,
  ⟨3559530,3844782⟩,
  ⟨3559491,3844747⟩,
  ⟨3559453,3844712⟩,
  ⟨3559414,3844678⟩,
  ⟨3559375,3844643⟩,
  ⟨3559336,3844608⟩,
  ⟨3559298,3844574⟩,
  ⟨3559259,3844539⟩,
  ⟨3559220,3844504⟩
]

theorem screenB546400Block14112_14144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14112 screenB546400Boundary14144 screenB546400Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14112 screenB546400Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14144_14176 : List CellEndpoint := [
  ⟨3559181,3844470⟩,
  ⟨3559143,3844435⟩,
  ⟨3559104,3844400⟩,
  ⟨3559065,3844366⟩,
  ⟨3559026,3844331⟩,
  ⟨3558988,3844296⟩,
  ⟨3558949,3844262⟩,
  ⟨3558910,3844227⟩,
  ⟨3558872,3844192⟩,
  ⟨3558833,3844158⟩,
  ⟨3558794,3844123⟩,
  ⟨3558755,3844088⟩,
  ⟨3558717,3844054⟩,
  ⟨3558678,3844019⟩,
  ⟨3558639,3843984⟩,
  ⟨3558601,3843950⟩,
  ⟨3558562,3843915⟩,
  ⟨3558523,3843880⟩,
  ⟨3558484,3843846⟩,
  ⟨3558446,3843811⟩,
  ⟨3558407,3843776⟩,
  ⟨3558368,3843742⟩,
  ⟨3558330,3843707⟩,
  ⟨3558291,3843673⟩,
  ⟨3558252,3843638⟩,
  ⟨3558214,3843603⟩,
  ⟨3558175,3843569⟩,
  ⟨3558136,3843534⟩,
  ⟨3558098,3843499⟩,
  ⟨3558059,3843465⟩,
  ⟨3558020,3843430⟩,
  ⟨3557982,3843396⟩
]

theorem screenB546400Block14144_14176 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14144 screenB546400Boundary14176 screenB546400Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14144 screenB546400Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14176_14208 : List CellEndpoint := [
  ⟨3557943,3843361⟩,
  ⟨3557904,3843326⟩,
  ⟨3557866,3843292⟩,
  ⟨3557827,3843257⟩,
  ⟨3557788,3843223⟩,
  ⟨3557750,3843188⟩,
  ⟨3557711,3843153⟩,
  ⟨3557672,3843119⟩,
  ⟨3557634,3843084⟩,
  ⟨3557595,3843050⟩,
  ⟨3557556,3843015⟩,
  ⟨3557518,3842980⟩,
  ⟨3557479,3842946⟩,
  ⟨3557440,3842911⟩,
  ⟨3557402,3842877⟩,
  ⟨3557363,3842842⟩,
  ⟨3557325,3842808⟩,
  ⟨3557286,3842773⟩,
  ⟨3557247,3842738⟩,
  ⟨3557209,3842704⟩,
  ⟨3557170,3842669⟩,
  ⟨3557131,3842635⟩,
  ⟨3557093,3842600⟩,
  ⟨3557054,3842566⟩,
  ⟨3557016,3842531⟩,
  ⟨3556977,3842496⟩,
  ⟨3556938,3842462⟩,
  ⟨3556900,3842427⟩,
  ⟨3556861,3842393⟩,
  ⟨3556823,3842358⟩,
  ⟨3556784,3842324⟩,
  ⟨3556745,3842289⟩
]

theorem screenB546400Block14176_14208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14176 screenB546400Boundary14208 screenB546400Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14176 screenB546400Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14208_14240 : List CellEndpoint := [
  ⟨3556707,3842255⟩,
  ⟨3556668,3842220⟩,
  ⟨3556630,3842186⟩,
  ⟨3556591,3842151⟩,
  ⟨3556552,3842116⟩,
  ⟨3556514,3842082⟩,
  ⟨3556475,3842047⟩,
  ⟨3556437,3842013⟩,
  ⟨3556398,3841978⟩,
  ⟨3556359,3841944⟩,
  ⟨3556321,3841909⟩,
  ⟨3556282,3841875⟩,
  ⟨3556244,3841840⟩,
  ⟨3556205,3841806⟩,
  ⟨3556167,3841771⟩,
  ⟨3556128,3841737⟩,
  ⟨3556089,3841702⟩,
  ⟨3556051,3841668⟩,
  ⟨3556012,3841633⟩,
  ⟨3555974,3841599⟩,
  ⟨3555935,3841564⟩,
  ⟨3555897,3841530⟩,
  ⟨3555858,3841495⟩,
  ⟨3555820,3841461⟩,
  ⟨3555781,3841426⟩,
  ⟨3555742,3841392⟩,
  ⟨3555704,3841357⟩,
  ⟨3555665,3841323⟩,
  ⟨3555627,3841288⟩,
  ⟨3555588,3841254⟩,
  ⟨3555550,3841219⟩,
  ⟨3555511,3841185⟩
]

theorem screenB546400Block14208_14240 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14208 screenB546400Boundary14240 screenB546400Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14208 screenB546400Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14240_14272 : List CellEndpoint := [
  ⟨3555473,3841150⟩,
  ⟨3555434,3841116⟩,
  ⟨3555396,3841081⟩,
  ⟨3555357,3841047⟩,
  ⟨3555319,3841013⟩,
  ⟨3555280,3840978⟩,
  ⟨3555242,3840944⟩,
  ⟨3555203,3840909⟩,
  ⟨3555165,3840875⟩,
  ⟨3555126,3840840⟩,
  ⟨3555088,3840806⟩,
  ⟨3555049,3840771⟩,
  ⟨3555011,3840737⟩,
  ⟨3554972,3840702⟩,
  ⟨3554934,3840668⟩,
  ⟨3554895,3840634⟩,
  ⟨3554857,3840599⟩,
  ⟨3554818,3840565⟩,
  ⟨3554780,3840530⟩,
  ⟨3554741,3840496⟩,
  ⟨3554703,3840461⟩,
  ⟨3554664,3840427⟩,
  ⟨3554626,3840393⟩,
  ⟨3554587,3840358⟩,
  ⟨3554549,3840324⟩,
  ⟨3554510,3840289⟩,
  ⟨3554472,3840255⟩,
  ⟨3554433,3840220⟩,
  ⟨3554395,3840186⟩,
  ⟨3554356,3840152⟩,
  ⟨3554318,3840117⟩,
  ⟨3554279,3840083⟩
]

theorem screenB546400Block14240_14272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14240 screenB546400Boundary14272 screenB546400Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14240 screenB546400Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14272_14304 : List CellEndpoint := [
  ⟨3554241,3840048⟩,
  ⟨3554202,3840014⟩,
  ⟨3554164,3839980⟩,
  ⟨3554126,3839945⟩,
  ⟨3554087,3839911⟩,
  ⟨3554049,3839876⟩,
  ⟨3554010,3839842⟩,
  ⟨3553972,3839808⟩,
  ⟨3553933,3839773⟩,
  ⟨3553895,3839739⟩,
  ⟨3553856,3839705⟩,
  ⟨3553818,3839670⟩,
  ⟨3553780,3839636⟩,
  ⟨3553741,3839601⟩,
  ⟨3553703,3839567⟩,
  ⟨3553664,3839533⟩,
  ⟨3553626,3839498⟩,
  ⟨3553587,3839464⟩,
  ⟨3553549,3839430⟩,
  ⟨3553511,3839395⟩,
  ⟨3553472,3839361⟩,
  ⟨3553434,3839326⟩,
  ⟨3553395,3839292⟩,
  ⟨3553357,3839258⟩,
  ⟨3553319,3839223⟩,
  ⟨3553280,3839189⟩,
  ⟨3553242,3839155⟩,
  ⟨3553203,3839120⟩,
  ⟨3553165,3839086⟩,
  ⟨3553127,3839052⟩,
  ⟨3553088,3839017⟩,
  ⟨3553050,3838983⟩
]

theorem screenB546400Block14272_14304 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14272 screenB546400Boundary14304 screenB546400Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14272 screenB546400Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows14304_14336 : List CellEndpoint := [
  ⟨3553011,3838949⟩,
  ⟨3552973,3838914⟩,
  ⟨3552935,3838880⟩,
  ⟨3552896,3838846⟩,
  ⟨3552858,3838811⟩,
  ⟨3552819,3838777⟩,
  ⟨3552781,3838743⟩,
  ⟨3552743,3838708⟩,
  ⟨3552704,3838674⟩,
  ⟨3552666,3838640⟩,
  ⟨3552627,3838605⟩,
  ⟨3552589,3838571⟩,
  ⟨3552551,3838537⟩,
  ⟨3552512,3838502⟩,
  ⟨3552474,3838468⟩,
  ⟨3552436,3838434⟩,
  ⟨3552397,3838400⟩,
  ⟨3552359,3838365⟩,
  ⟨3552321,3838331⟩,
  ⟨3552282,3838297⟩,
  ⟨3552244,3838262⟩,
  ⟨3552206,3838228⟩,
  ⟨3552167,3838194⟩,
  ⟨3552129,3838160⟩,
  ⟨3552090,3838125⟩,
  ⟨3552052,3838091⟩,
  ⟨3552014,3838057⟩,
  ⟨3551975,3838022⟩,
  ⟨3551937,3837988⟩,
  ⟨3551899,3837954⟩,
  ⟨3551860,3837920⟩,
  ⟨3551822,3837885⟩
]

theorem screenB546400Block14304_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14304 screenB546400Boundary14336 screenB546400Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 14304 screenB546400Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13312_13376 : List CellEndpoint := screenB546400Rows13312_13344++screenB546400Rows13344_13376
theorem screenB546400Block13312_13376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary13376 screenB546400Rows13312_13376 :=
  screenB546400Block13312_13344.append screenB546400Block13344_13376

def screenB546400Rows13376_13440 : List CellEndpoint := screenB546400Rows13376_13408++screenB546400Rows13408_13440
theorem screenB546400Block13376_13440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13376 screenB546400Boundary13440 screenB546400Rows13376_13440 :=
  screenB546400Block13376_13408.append screenB546400Block13408_13440

def screenB546400Rows13312_13440 : List CellEndpoint := screenB546400Rows13312_13376++screenB546400Rows13376_13440
theorem screenB546400Block13312_13440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary13440 screenB546400Rows13312_13440 :=
  screenB546400Block13312_13376.append screenB546400Block13376_13440

def screenB546400Rows13440_13504 : List CellEndpoint := screenB546400Rows13440_13472++screenB546400Rows13472_13504
theorem screenB546400Block13440_13504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13440 screenB546400Boundary13504 screenB546400Rows13440_13504 :=
  screenB546400Block13440_13472.append screenB546400Block13472_13504

def screenB546400Rows13504_13568 : List CellEndpoint := screenB546400Rows13504_13536++screenB546400Rows13536_13568
theorem screenB546400Block13504_13568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13504 screenB546400Boundary13568 screenB546400Rows13504_13568 :=
  screenB546400Block13504_13536.append screenB546400Block13536_13568

def screenB546400Rows13440_13568 : List CellEndpoint := screenB546400Rows13440_13504++screenB546400Rows13504_13568
theorem screenB546400Block13440_13568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13440 screenB546400Boundary13568 screenB546400Rows13440_13568 :=
  screenB546400Block13440_13504.append screenB546400Block13504_13568

def screenB546400Rows13312_13568 : List CellEndpoint := screenB546400Rows13312_13440++screenB546400Rows13440_13568
theorem screenB546400Block13312_13568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary13568 screenB546400Rows13312_13568 :=
  screenB546400Block13312_13440.append screenB546400Block13440_13568

def screenB546400Rows13568_13632 : List CellEndpoint := screenB546400Rows13568_13600++screenB546400Rows13600_13632
theorem screenB546400Block13568_13632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13568 screenB546400Boundary13632 screenB546400Rows13568_13632 :=
  screenB546400Block13568_13600.append screenB546400Block13600_13632

def screenB546400Rows13632_13696 : List CellEndpoint := screenB546400Rows13632_13664++screenB546400Rows13664_13696
theorem screenB546400Block13632_13696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13632 screenB546400Boundary13696 screenB546400Rows13632_13696 :=
  screenB546400Block13632_13664.append screenB546400Block13664_13696

def screenB546400Rows13568_13696 : List CellEndpoint := screenB546400Rows13568_13632++screenB546400Rows13632_13696
theorem screenB546400Block13568_13696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13568 screenB546400Boundary13696 screenB546400Rows13568_13696 :=
  screenB546400Block13568_13632.append screenB546400Block13632_13696

def screenB546400Rows13696_13760 : List CellEndpoint := screenB546400Rows13696_13728++screenB546400Rows13728_13760
theorem screenB546400Block13696_13760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13696 screenB546400Boundary13760 screenB546400Rows13696_13760 :=
  screenB546400Block13696_13728.append screenB546400Block13728_13760

def screenB546400Rows13760_13824 : List CellEndpoint := screenB546400Rows13760_13792++screenB546400Rows13792_13824
theorem screenB546400Block13760_13824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13760 screenB546400Boundary13824 screenB546400Rows13760_13824 :=
  screenB546400Block13760_13792.append screenB546400Block13792_13824

def screenB546400Rows13696_13824 : List CellEndpoint := screenB546400Rows13696_13760++screenB546400Rows13760_13824
theorem screenB546400Block13696_13824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13696 screenB546400Boundary13824 screenB546400Rows13696_13824 :=
  screenB546400Block13696_13760.append screenB546400Block13760_13824

def screenB546400Rows13568_13824 : List CellEndpoint := screenB546400Rows13568_13696++screenB546400Rows13696_13824
theorem screenB546400Block13568_13824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13568 screenB546400Boundary13824 screenB546400Rows13568_13824 :=
  screenB546400Block13568_13696.append screenB546400Block13696_13824

def screenB546400Rows13312_13824 : List CellEndpoint := screenB546400Rows13312_13568++screenB546400Rows13568_13824
theorem screenB546400Block13312_13824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary13824 screenB546400Rows13312_13824 :=
  screenB546400Block13312_13568.append screenB546400Block13568_13824

def screenB546400Rows13824_13888 : List CellEndpoint := screenB546400Rows13824_13856++screenB546400Rows13856_13888
theorem screenB546400Block13824_13888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13824 screenB546400Boundary13888 screenB546400Rows13824_13888 :=
  screenB546400Block13824_13856.append screenB546400Block13856_13888

def screenB546400Rows13888_13952 : List CellEndpoint := screenB546400Rows13888_13920++screenB546400Rows13920_13952
theorem screenB546400Block13888_13952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13888 screenB546400Boundary13952 screenB546400Rows13888_13952 :=
  screenB546400Block13888_13920.append screenB546400Block13920_13952

def screenB546400Rows13824_13952 : List CellEndpoint := screenB546400Rows13824_13888++screenB546400Rows13888_13952
theorem screenB546400Block13824_13952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13824 screenB546400Boundary13952 screenB546400Rows13824_13952 :=
  screenB546400Block13824_13888.append screenB546400Block13888_13952

def screenB546400Rows13952_14016 : List CellEndpoint := screenB546400Rows13952_13984++screenB546400Rows13984_14016
theorem screenB546400Block13952_14016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13952 screenB546400Boundary14016 screenB546400Rows13952_14016 :=
  screenB546400Block13952_13984.append screenB546400Block13984_14016

def screenB546400Rows14016_14080 : List CellEndpoint := screenB546400Rows14016_14048++screenB546400Rows14048_14080
theorem screenB546400Block14016_14080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14016 screenB546400Boundary14080 screenB546400Rows14016_14080 :=
  screenB546400Block14016_14048.append screenB546400Block14048_14080

def screenB546400Rows13952_14080 : List CellEndpoint := screenB546400Rows13952_14016++screenB546400Rows14016_14080
theorem screenB546400Block13952_14080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13952 screenB546400Boundary14080 screenB546400Rows13952_14080 :=
  screenB546400Block13952_14016.append screenB546400Block14016_14080

def screenB546400Rows13824_14080 : List CellEndpoint := screenB546400Rows13824_13952++screenB546400Rows13952_14080
theorem screenB546400Block13824_14080 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13824 screenB546400Boundary14080 screenB546400Rows13824_14080 :=
  screenB546400Block13824_13952.append screenB546400Block13952_14080

def screenB546400Rows14080_14144 : List CellEndpoint := screenB546400Rows14080_14112++screenB546400Rows14112_14144
theorem screenB546400Block14080_14144 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14080 screenB546400Boundary14144 screenB546400Rows14080_14144 :=
  screenB546400Block14080_14112.append screenB546400Block14112_14144

def screenB546400Rows14144_14208 : List CellEndpoint := screenB546400Rows14144_14176++screenB546400Rows14176_14208
theorem screenB546400Block14144_14208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14144 screenB546400Boundary14208 screenB546400Rows14144_14208 :=
  screenB546400Block14144_14176.append screenB546400Block14176_14208

def screenB546400Rows14080_14208 : List CellEndpoint := screenB546400Rows14080_14144++screenB546400Rows14144_14208
theorem screenB546400Block14080_14208 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14080 screenB546400Boundary14208 screenB546400Rows14080_14208 :=
  screenB546400Block14080_14144.append screenB546400Block14144_14208

def screenB546400Rows14208_14272 : List CellEndpoint := screenB546400Rows14208_14240++screenB546400Rows14240_14272
theorem screenB546400Block14208_14272 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14208 screenB546400Boundary14272 screenB546400Rows14208_14272 :=
  screenB546400Block14208_14240.append screenB546400Block14240_14272

def screenB546400Rows14272_14336 : List CellEndpoint := screenB546400Rows14272_14304++screenB546400Rows14304_14336
theorem screenB546400Block14272_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14272 screenB546400Boundary14336 screenB546400Rows14272_14336 :=
  screenB546400Block14272_14304.append screenB546400Block14304_14336

def screenB546400Rows14208_14336 : List CellEndpoint := screenB546400Rows14208_14272++screenB546400Rows14272_14336
theorem screenB546400Block14208_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14208 screenB546400Boundary14336 screenB546400Rows14208_14336 :=
  screenB546400Block14208_14272.append screenB546400Block14272_14336

def screenB546400Rows14080_14336 : List CellEndpoint := screenB546400Rows14080_14208++screenB546400Rows14208_14336
theorem screenB546400Block14080_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary14080 screenB546400Boundary14336 screenB546400Rows14080_14336 :=
  screenB546400Block14080_14208.append screenB546400Block14208_14336

def screenB546400Rows13824_14336 : List CellEndpoint := screenB546400Rows13824_14080++screenB546400Rows14080_14336
theorem screenB546400Block13824_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13824 screenB546400Boundary14336 screenB546400Rows13824_14336 :=
  screenB546400Block13824_14080.append screenB546400Block14080_14336

def screenB546400Rows13312_14336 : List CellEndpoint := screenB546400Rows13312_13824++screenB546400Rows13824_14336
theorem screenB546400Block13312_14336 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13312 screenB546400Boundary14336 screenB546400Rows13312_14336 :=
  screenB546400Block13312_13824.append screenB546400Block13824_14336

end V8.RealModel.ScreenGrid
