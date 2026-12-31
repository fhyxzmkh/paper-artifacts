import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows13312_13344 : List CellEndpoint := [
  ⟨3587287,3869702⟩,
  ⟨3587246,3869666⟩,
  ⟨3587205,3869629⟩,
  ⟨3587165,3869592⟩,
  ⟨3587124,3869556⟩,
  ⟨3587083,3869519⟩,
  ⟨3587043,3869482⟩,
  ⟨3587002,3869446⟩,
  ⟨3586961,3869409⟩,
  ⟨3586921,3869373⟩,
  ⟨3586880,3869336⟩,
  ⟨3586839,3869299⟩,
  ⟨3586799,3869263⟩,
  ⟨3586758,3869226⟩,
  ⟨3586717,3869190⟩,
  ⟨3586677,3869153⟩,
  ⟨3586636,3869116⟩,
  ⟨3586595,3869080⟩,
  ⟨3586555,3869043⟩,
  ⟨3586514,3869007⟩,
  ⟨3586474,3868970⟩,
  ⟨3586433,3868934⟩,
  ⟨3586392,3868897⟩,
  ⟨3586352,3868860⟩,
  ⟨3586311,3868824⟩,
  ⟨3586270,3868787⟩,
  ⟨3586230,3868751⟩,
  ⟨3586189,3868714⟩,
  ⟨3586148,3868678⟩,
  ⟨3586108,3868641⟩,
  ⟨3586067,3868604⟩,
  ⟨3586027,3868568⟩
]

theorem screenB536700Block13312_13344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary13344 screenB536700Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13312 screenB536700Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13344_13376 : List CellEndpoint := [
  ⟨3585986,3868531⟩,
  ⟨3585945,3868495⟩,
  ⟨3585905,3868458⟩,
  ⟨3585864,3868422⟩,
  ⟨3585824,3868385⟩,
  ⟨3585783,3868349⟩,
  ⟨3585742,3868312⟩,
  ⟨3585702,3868275⟩,
  ⟨3585661,3868239⟩,
  ⟨3585621,3868202⟩,
  ⟨3585580,3868166⟩,
  ⟨3585539,3868129⟩,
  ⟨3585499,3868093⟩,
  ⟨3585458,3868056⟩,
  ⟨3585418,3868020⟩,
  ⟨3585377,3867983⟩,
  ⟨3585337,3867947⟩,
  ⟨3585296,3867910⟩,
  ⟨3585255,3867874⟩,
  ⟨3585215,3867837⟩,
  ⟨3585174,3867801⟩,
  ⟨3585134,3867764⟩,
  ⟨3585093,3867728⟩,
  ⟨3585053,3867691⟩,
  ⟨3585012,3867655⟩,
  ⟨3584971,3867618⟩,
  ⟨3584931,3867582⟩,
  ⟨3584890,3867545⟩,
  ⟨3584850,3867509⟩,
  ⟨3584809,3867472⟩,
  ⟨3584769,3867436⟩,
  ⟨3584728,3867399⟩
]

theorem screenB536700Block13344_13376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13344 screenB536700Boundary13376 screenB536700Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13344 screenB536700Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13376_13408 : List CellEndpoint := [
  ⟨3584688,3867363⟩,
  ⟨3584647,3867326⟩,
  ⟨3584607,3867290⟩,
  ⟨3584566,3867253⟩,
  ⟨3584525,3867217⟩,
  ⟨3584485,3867181⟩,
  ⟨3584444,3867144⟩,
  ⟨3584404,3867108⟩,
  ⟨3584363,3867071⟩,
  ⟨3584323,3867035⟩,
  ⟨3584282,3866998⟩,
  ⟨3584242,3866962⟩,
  ⟨3584201,3866925⟩,
  ⟨3584161,3866889⟩,
  ⟨3584120,3866852⟩,
  ⟨3584080,3866816⟩,
  ⟨3584039,3866780⟩,
  ⟨3583999,3866743⟩,
  ⟨3583958,3866707⟩,
  ⟨3583918,3866670⟩,
  ⟨3583877,3866634⟩,
  ⟨3583837,3866597⟩,
  ⟨3583796,3866561⟩,
  ⟨3583756,3866525⟩,
  ⟨3583715,3866488⟩,
  ⟨3583675,3866452⟩,
  ⟨3583634,3866415⟩,
  ⟨3583594,3866379⟩,
  ⟨3583553,3866343⟩,
  ⟨3583513,3866306⟩,
  ⟨3583472,3866270⟩,
  ⟨3583432,3866233⟩
]

theorem screenB536700Block13376_13408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13376 screenB536700Boundary13408 screenB536700Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13376 screenB536700Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13408_13440 : List CellEndpoint := [
  ⟨3583392,3866197⟩,
  ⟨3583351,3866161⟩,
  ⟨3583311,3866124⟩,
  ⟨3583270,3866088⟩,
  ⟨3583230,3866051⟩,
  ⟨3583189,3866015⟩,
  ⟨3583149,3865979⟩,
  ⟨3583108,3865942⟩,
  ⟨3583068,3865906⟩,
  ⟨3583027,3865869⟩,
  ⟨3582987,3865833⟩,
  ⟨3582947,3865797⟩,
  ⟨3582906,3865760⟩,
  ⟨3582866,3865724⟩,
  ⟨3582825,3865688⟩,
  ⟨3582785,3865651⟩,
  ⟨3582744,3865615⟩,
  ⟨3582704,3865578⟩,
  ⟨3582663,3865542⟩,
  ⟨3582623,3865506⟩,
  ⟨3582583,3865469⟩,
  ⟨3582542,3865433⟩,
  ⟨3582502,3865397⟩,
  ⟨3582461,3865360⟩,
  ⟨3582421,3865324⟩,
  ⟨3582381,3865288⟩,
  ⟨3582340,3865251⟩,
  ⟨3582300,3865215⟩,
  ⟨3582259,3865179⟩,
  ⟨3582219,3865142⟩,
  ⟨3582179,3865106⟩,
  ⟨3582138,3865070⟩
]

theorem screenB536700Block13408_13440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13408 screenB536700Boundary13440 screenB536700Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13408 screenB536700Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13440_13472 : List CellEndpoint := [
  ⟨3582098,3865033⟩,
  ⟨3582057,3864997⟩,
  ⟨3582017,3864961⟩,
  ⟨3581977,3864924⟩,
  ⟨3581936,3864888⟩,
  ⟨3581896,3864852⟩,
  ⟨3581855,3864816⟩,
  ⟨3581815,3864779⟩,
  ⟨3581775,3864743⟩,
  ⟨3581734,3864707⟩,
  ⟨3581694,3864670⟩,
  ⟨3581654,3864634⟩,
  ⟨3581613,3864598⟩,
  ⟨3581573,3864561⟩,
  ⟨3581533,3864525⟩,
  ⟨3581492,3864489⟩,
  ⟨3581452,3864453⟩,
  ⟨3581412,3864416⟩,
  ⟨3581371,3864380⟩,
  ⟨3581331,3864344⟩,
  ⟨3581290,3864307⟩,
  ⟨3581250,3864271⟩,
  ⟨3581210,3864235⟩,
  ⟨3581169,3864199⟩,
  ⟨3581129,3864162⟩,
  ⟨3581089,3864126⟩,
  ⟨3581048,3864090⟩,
  ⟨3581008,3864054⟩,
  ⟨3580968,3864017⟩,
  ⟨3580928,3863981⟩,
  ⟨3580887,3863945⟩,
  ⟨3580847,3863909⟩
]

theorem screenB536700Block13440_13472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13440 screenB536700Boundary13472 screenB536700Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13440 screenB536700Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13472_13504 : List CellEndpoint := [
  ⟨3580807,3863872⟩,
  ⟨3580766,3863836⟩,
  ⟨3580726,3863800⟩,
  ⟨3580686,3863764⟩,
  ⟨3580645,3863727⟩,
  ⟨3580605,3863691⟩,
  ⟨3580565,3863655⟩,
  ⟨3580524,3863619⟩,
  ⟨3580484,3863583⟩,
  ⟨3580444,3863546⟩,
  ⟨3580404,3863510⟩,
  ⟨3580363,3863474⟩,
  ⟨3580323,3863438⟩,
  ⟨3580283,3863401⟩,
  ⟨3580242,3863365⟩,
  ⟨3580202,3863329⟩,
  ⟨3580162,3863293⟩,
  ⟨3580122,3863257⟩,
  ⟨3580081,3863220⟩,
  ⟨3580041,3863184⟩,
  ⟨3580001,3863148⟩,
  ⟨3579961,3863112⟩,
  ⟨3579920,3863076⟩,
  ⟨3579880,3863039⟩,
  ⟨3579840,3863003⟩,
  ⟨3579800,3862967⟩,
  ⟨3579759,3862931⟩,
  ⟨3579719,3862895⟩,
  ⟨3579679,3862858⟩,
  ⟨3579639,3862822⟩,
  ⟨3579598,3862786⟩,
  ⟨3579558,3862750⟩
]

theorem screenB536700Block13472_13504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13472 screenB536700Boundary13504 screenB536700Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13472 screenB536700Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13504_13536 : List CellEndpoint := [
  ⟨3579518,3862714⟩,
  ⟨3579478,3862678⟩,
  ⟨3579437,3862641⟩,
  ⟨3579397,3862605⟩,
  ⟨3579357,3862569⟩,
  ⟨3579317,3862533⟩,
  ⟨3579276,3862497⟩,
  ⟨3579236,3862461⟩,
  ⟨3579196,3862425⟩,
  ⟨3579156,3862388⟩,
  ⟨3579116,3862352⟩,
  ⟨3579075,3862316⟩,
  ⟨3579035,3862280⟩,
  ⟨3578995,3862244⟩,
  ⟨3578955,3862208⟩,
  ⟨3578915,3862172⟩,
  ⟨3578874,3862135⟩,
  ⟨3578834,3862099⟩,
  ⟨3578794,3862063⟩,
  ⟨3578754,3862027⟩,
  ⟨3578714,3861991⟩,
  ⟨3578673,3861955⟩,
  ⟨3578633,3861919⟩,
  ⟨3578593,3861883⟩,
  ⟨3578553,3861846⟩,
  ⟨3578513,3861810⟩,
  ⟨3578473,3861774⟩,
  ⟨3578432,3861738⟩,
  ⟨3578392,3861702⟩,
  ⟨3578352,3861666⟩,
  ⟨3578312,3861630⟩,
  ⟨3578272,3861594⟩
]

theorem screenB536700Block13504_13536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13504 screenB536700Boundary13536 screenB536700Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13504 screenB536700Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13536_13568 : List CellEndpoint := [
  ⟨3578232,3861558⟩,
  ⟨3578191,3861522⟩,
  ⟨3578151,3861485⟩,
  ⟨3578111,3861449⟩,
  ⟨3578071,3861413⟩,
  ⟨3578031,3861377⟩,
  ⟨3577991,3861341⟩,
  ⟨3577950,3861305⟩,
  ⟨3577910,3861269⟩,
  ⟨3577870,3861233⟩,
  ⟨3577830,3861197⟩,
  ⟨3577790,3861161⟩,
  ⟨3577750,3861125⟩,
  ⟨3577710,3861089⟩,
  ⟨3577669,3861053⟩,
  ⟨3577629,3861017⟩,
  ⟨3577589,3860980⟩,
  ⟨3577549,3860944⟩,
  ⟨3577509,3860908⟩,
  ⟨3577469,3860872⟩,
  ⟨3577429,3860836⟩,
  ⟨3577389,3860800⟩,
  ⟨3577348,3860764⟩,
  ⟨3577308,3860728⟩,
  ⟨3577268,3860692⟩,
  ⟨3577228,3860656⟩,
  ⟨3577188,3860620⟩,
  ⟨3577148,3860584⟩,
  ⟨3577108,3860548⟩,
  ⟨3577068,3860512⟩,
  ⟨3577028,3860476⟩,
  ⟨3576987,3860440⟩
]

theorem screenB536700Block13536_13568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13536 screenB536700Boundary13568 screenB536700Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13536 screenB536700Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13568_13600 : List CellEndpoint := [
  ⟨3576947,3860404⟩,
  ⟨3576907,3860368⟩,
  ⟨3576867,3860332⟩,
  ⟨3576827,3860296⟩,
  ⟨3576787,3860260⟩,
  ⟨3576747,3860224⟩,
  ⟨3576707,3860188⟩,
  ⟨3576667,3860152⟩,
  ⟨3576627,3860116⟩,
  ⟨3576587,3860080⟩,
  ⟨3576547,3860044⟩,
  ⟨3576506,3860008⟩,
  ⟨3576466,3859972⟩,
  ⟨3576426,3859936⟩,
  ⟨3576386,3859900⟩,
  ⟨3576346,3859864⟩,
  ⟨3576306,3859828⟩,
  ⟨3576266,3859792⟩,
  ⟨3576226,3859756⟩,
  ⟨3576186,3859720⟩,
  ⟨3576146,3859684⟩,
  ⟨3576106,3859648⟩,
  ⟨3576066,3859612⟩,
  ⟨3576026,3859576⟩,
  ⟨3575986,3859540⟩,
  ⟨3575946,3859504⟩,
  ⟨3575906,3859468⟩,
  ⟨3575866,3859432⟩,
  ⟨3575826,3859396⟩,
  ⟨3575786,3859360⟩,
  ⟨3575746,3859324⟩,
  ⟨3575706,3859288⟩
]

theorem screenB536700Block13568_13600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13568 screenB536700Boundary13600 screenB536700Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13568 screenB536700Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13600_13632 : List CellEndpoint := [
  ⟨3575666,3859253⟩,
  ⟨3575626,3859217⟩,
  ⟨3575586,3859181⟩,
  ⟨3575546,3859145⟩,
  ⟨3575506,3859109⟩,
  ⟨3575466,3859073⟩,
  ⟨3575426,3859037⟩,
  ⟨3575386,3859001⟩,
  ⟨3575346,3858965⟩,
  ⟨3575306,3858929⟩,
  ⟨3575266,3858893⟩,
  ⟨3575226,3858857⟩,
  ⟨3575186,3858821⟩,
  ⟨3575146,3858786⟩,
  ⟨3575106,3858750⟩,
  ⟨3575066,3858714⟩,
  ⟨3575026,3858678⟩,
  ⟨3574986,3858642⟩,
  ⟨3574946,3858606⟩,
  ⟨3574906,3858570⟩,
  ⟨3574866,3858534⟩,
  ⟨3574826,3858498⟩,
  ⟨3574786,3858462⟩,
  ⟨3574746,3858427⟩,
  ⟨3574706,3858391⟩,
  ⟨3574666,3858355⟩,
  ⟨3574626,3858319⟩,
  ⟨3574586,3858283⟩,
  ⟨3574546,3858247⟩,
  ⟨3574506,3858211⟩,
  ⟨3574466,3858175⟩,
  ⟨3574426,3858139⟩
]

theorem screenB536700Block13600_13632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13600 screenB536700Boundary13632 screenB536700Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13600 screenB536700Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13632_13664 : List CellEndpoint := [
  ⟨3574386,3858104⟩,
  ⟨3574346,3858068⟩,
  ⟨3574306,3858032⟩,
  ⟨3574266,3857996⟩,
  ⟨3574227,3857960⟩,
  ⟨3574187,3857924⟩,
  ⟨3574147,3857888⟩,
  ⟨3574107,3857853⟩,
  ⟨3574067,3857817⟩,
  ⟨3574027,3857781⟩,
  ⟨3573987,3857745⟩,
  ⟨3573947,3857709⟩,
  ⟨3573907,3857673⟩,
  ⟨3573867,3857638⟩,
  ⟨3573827,3857602⟩,
  ⟨3573787,3857566⟩,
  ⟨3573748,3857530⟩,
  ⟨3573708,3857494⟩,
  ⟨3573668,3857458⟩,
  ⟨3573628,3857423⟩,
  ⟨3573588,3857387⟩,
  ⟨3573548,3857351⟩,
  ⟨3573508,3857315⟩,
  ⟨3573468,3857279⟩,
  ⟨3573428,3857243⟩,
  ⟨3573389,3857208⟩,
  ⟨3573349,3857172⟩,
  ⟨3573309,3857136⟩,
  ⟨3573269,3857100⟩,
  ⟨3573229,3857064⟩,
  ⟨3573189,3857029⟩,
  ⟨3573149,3856993⟩
]

theorem screenB536700Block13632_13664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13632 screenB536700Boundary13664 screenB536700Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13632 screenB536700Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13664_13696 : List CellEndpoint := [
  ⟨3573109,3856957⟩,
  ⟨3573070,3856921⟩,
  ⟨3573030,3856885⟩,
  ⟨3572990,3856850⟩,
  ⟨3572950,3856814⟩,
  ⟨3572910,3856778⟩,
  ⟨3572870,3856742⟩,
  ⟨3572830,3856707⟩,
  ⟨3572791,3856671⟩,
  ⟨3572751,3856635⟩,
  ⟨3572711,3856599⟩,
  ⟨3572671,3856563⟩,
  ⟨3572631,3856528⟩,
  ⟨3572591,3856492⟩,
  ⟨3572552,3856456⟩,
  ⟨3572512,3856420⟩,
  ⟨3572472,3856385⟩,
  ⟨3572432,3856349⟩,
  ⟨3572392,3856313⟩,
  ⟨3572352,3856277⟩,
  ⟨3572313,3856242⟩,
  ⟨3572273,3856206⟩,
  ⟨3572233,3856170⟩,
  ⟨3572193,3856134⟩,
  ⟨3572153,3856099⟩,
  ⟨3572113,3856063⟩,
  ⟨3572074,3856027⟩,
  ⟨3572034,3855992⟩,
  ⟨3571994,3855956⟩,
  ⟨3571954,3855920⟩,
  ⟨3571914,3855884⟩,
  ⟨3571875,3855849⟩
]

theorem screenB536700Block13664_13696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13664 screenB536700Boundary13696 screenB536700Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13664 screenB536700Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13696_13728 : List CellEndpoint := [
  ⟨3571835,3855813⟩,
  ⟨3571795,3855777⟩,
  ⟨3571755,3855741⟩,
  ⟨3571715,3855706⟩,
  ⟨3571676,3855670⟩,
  ⟨3571636,3855634⟩,
  ⟨3571596,3855599⟩,
  ⟨3571556,3855563⟩,
  ⟨3571516,3855527⟩,
  ⟨3571477,3855492⟩,
  ⟨3571437,3855456⟩,
  ⟨3571397,3855420⟩,
  ⟨3571357,3855384⟩,
  ⟨3571318,3855349⟩,
  ⟨3571278,3855313⟩,
  ⟨3571238,3855277⟩,
  ⟨3571198,3855242⟩,
  ⟨3571159,3855206⟩,
  ⟨3571119,3855170⟩,
  ⟨3571079,3855135⟩,
  ⟨3571039,3855099⟩,
  ⟨3571000,3855063⟩,
  ⟨3570960,3855028⟩,
  ⟨3570920,3854992⟩,
  ⟨3570880,3854956⟩,
  ⟨3570841,3854921⟩,
  ⟨3570801,3854885⟩,
  ⟨3570761,3854849⟩,
  ⟨3570721,3854814⟩,
  ⟨3570682,3854778⟩,
  ⟨3570642,3854742⟩,
  ⟨3570602,3854707⟩
]

theorem screenB536700Block13696_13728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13696 screenB536700Boundary13728 screenB536700Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13696 screenB536700Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13728_13760 : List CellEndpoint := [
  ⟨3570562,3854671⟩,
  ⟨3570523,3854635⟩,
  ⟨3570483,3854600⟩,
  ⟨3570443,3854564⟩,
  ⟨3570403,3854529⟩,
  ⟨3570364,3854493⟩,
  ⟨3570324,3854457⟩,
  ⟨3570284,3854422⟩,
  ⟨3570245,3854386⟩,
  ⟨3570205,3854350⟩,
  ⟨3570165,3854315⟩,
  ⟨3570126,3854279⟩,
  ⟨3570086,3854244⟩,
  ⟨3570046,3854208⟩,
  ⟨3570006,3854172⟩,
  ⟨3569967,3854137⟩,
  ⟨3569927,3854101⟩,
  ⟨3569887,3854065⟩,
  ⟨3569848,3854030⟩,
  ⟨3569808,3853994⟩,
  ⟨3569768,3853959⟩,
  ⟨3569729,3853923⟩,
  ⟨3569689,3853887⟩,
  ⟨3569649,3853852⟩,
  ⟨3569610,3853816⟩,
  ⟨3569570,3853781⟩,
  ⟨3569530,3853745⟩,
  ⟨3569491,3853710⟩,
  ⟨3569451,3853674⟩,
  ⟨3569411,3853638⟩,
  ⟨3569372,3853603⟩,
  ⟨3569332,3853567⟩
]

theorem screenB536700Block13728_13760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13728 screenB536700Boundary13760 screenB536700Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13728 screenB536700Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13760_13792 : List CellEndpoint := [
  ⟨3569292,3853532⟩,
  ⟨3569253,3853496⟩,
  ⟨3569213,3853461⟩,
  ⟨3569173,3853425⟩,
  ⟨3569134,3853389⟩,
  ⟨3569094,3853354⟩,
  ⟨3569054,3853318⟩,
  ⟨3569015,3853283⟩,
  ⟨3568975,3853247⟩,
  ⟨3568936,3853212⟩,
  ⟨3568896,3853176⟩,
  ⟨3568856,3853141⟩,
  ⟨3568817,3853105⟩,
  ⟨3568777,3853069⟩,
  ⟨3568737,3853034⟩,
  ⟨3568698,3852998⟩,
  ⟨3568658,3852963⟩,
  ⟨3568619,3852927⟩,
  ⟨3568579,3852892⟩,
  ⟨3568539,3852856⟩,
  ⟨3568500,3852821⟩,
  ⟨3568460,3852785⟩,
  ⟨3568421,3852750⟩,
  ⟨3568381,3852714⟩,
  ⟨3568341,3852679⟩,
  ⟨3568302,3852643⟩,
  ⟨3568262,3852608⟩,
  ⟨3568223,3852572⟩,
  ⟨3568183,3852537⟩,
  ⟨3568143,3852501⟩,
  ⟨3568104,3852466⟩,
  ⟨3568064,3852430⟩
]

theorem screenB536700Block13760_13792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13760 screenB536700Boundary13792 screenB536700Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13760 screenB536700Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13792_13824 : List CellEndpoint := [
  ⟨3568025,3852395⟩,
  ⟨3567985,3852359⟩,
  ⟨3567946,3852324⟩,
  ⟨3567906,3852288⟩,
  ⟨3567866,3852253⟩,
  ⟨3567827,3852217⟩,
  ⟨3567787,3852182⟩,
  ⟨3567748,3852146⟩,
  ⟨3567708,3852111⟩,
  ⟨3567669,3852075⟩,
  ⟨3567629,3852040⟩,
  ⟨3567590,3852004⟩,
  ⟨3567550,3851969⟩,
  ⟨3567510,3851933⟩,
  ⟨3567471,3851898⟩,
  ⟨3567431,3851862⟩,
  ⟨3567392,3851827⟩,
  ⟨3567352,3851791⟩,
  ⟨3567313,3851756⟩,
  ⟨3567273,3851721⟩,
  ⟨3567234,3851685⟩,
  ⟨3567194,3851650⟩,
  ⟨3567155,3851614⟩,
  ⟨3567115,3851579⟩,
  ⟨3567076,3851543⟩,
  ⟨3567036,3851508⟩,
  ⟨3566996,3851472⟩,
  ⟨3566957,3851437⟩,
  ⟨3566917,3851402⟩,
  ⟨3566878,3851366⟩,
  ⟨3566838,3851331⟩,
  ⟨3566799,3851295⟩
]

theorem screenB536700Block13792_13824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13792 screenB536700Boundary13824 screenB536700Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13792 screenB536700Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13824_13856 : List CellEndpoint := [
  ⟨3566759,3851260⟩,
  ⟨3566720,3851224⟩,
  ⟨3566680,3851189⟩,
  ⟨3566641,3851154⟩,
  ⟨3566601,3851118⟩,
  ⟨3566562,3851083⟩,
  ⟨3566522,3851047⟩,
  ⟨3566483,3851012⟩,
  ⟨3566443,3850976⟩,
  ⟨3566404,3850941⟩,
  ⟨3566364,3850906⟩,
  ⟨3566325,3850870⟩,
  ⟨3566285,3850835⟩,
  ⟨3566246,3850799⟩,
  ⟨3566207,3850764⟩,
  ⟨3566167,3850729⟩,
  ⟨3566128,3850693⟩,
  ⟨3566088,3850658⟩,
  ⟨3566049,3850623⟩,
  ⟨3566009,3850587⟩,
  ⟨3565970,3850552⟩,
  ⟨3565930,3850516⟩,
  ⟨3565891,3850481⟩,
  ⟨3565851,3850446⟩,
  ⟨3565812,3850410⟩,
  ⟨3565772,3850375⟩,
  ⟨3565733,3850340⟩,
  ⟨3565693,3850304⟩,
  ⟨3565654,3850269⟩,
  ⟨3565615,3850233⟩,
  ⟨3565575,3850198⟩,
  ⟨3565536,3850163⟩
]

theorem screenB536700Block13824_13856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13824 screenB536700Boundary13856 screenB536700Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13824 screenB536700Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13856_13888 : List CellEndpoint := [
  ⟨3565496,3850127⟩,
  ⟨3565457,3850092⟩,
  ⟨3565417,3850057⟩,
  ⟨3565378,3850021⟩,
  ⟨3565338,3849986⟩,
  ⟨3565299,3849951⟩,
  ⟨3565260,3849915⟩,
  ⟨3565220,3849880⟩,
  ⟨3565181,3849845⟩,
  ⟨3565141,3849809⟩,
  ⟨3565102,3849774⟩,
  ⟨3565063,3849739⟩,
  ⟨3565023,3849703⟩,
  ⟨3564984,3849668⟩,
  ⟨3564944,3849633⟩,
  ⟨3564905,3849597⟩,
  ⟨3564865,3849562⟩,
  ⟨3564826,3849527⟩,
  ⟨3564787,3849491⟩,
  ⟨3564747,3849456⟩,
  ⟨3564708,3849421⟩,
  ⟨3564668,3849385⟩,
  ⟨3564629,3849350⟩,
  ⟨3564590,3849315⟩,
  ⟨3564550,3849280⟩,
  ⟨3564511,3849244⟩,
  ⟨3564472,3849209⟩,
  ⟨3564432,3849174⟩,
  ⟨3564393,3849138⟩,
  ⟨3564353,3849103⟩,
  ⟨3564314,3849068⟩,
  ⟨3564275,3849033⟩
]

theorem screenB536700Block13856_13888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13856 screenB536700Boundary13888 screenB536700Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13856 screenB536700Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13888_13920 : List CellEndpoint := [
  ⟨3564235,3848997⟩,
  ⟨3564196,3848962⟩,
  ⟨3564157,3848927⟩,
  ⟨3564117,3848891⟩,
  ⟨3564078,3848856⟩,
  ⟨3564038,3848821⟩,
  ⟨3563999,3848786⟩,
  ⟨3563960,3848750⟩,
  ⟨3563920,3848715⟩,
  ⟨3563881,3848680⟩,
  ⟨3563842,3848645⟩,
  ⟨3563802,3848609⟩,
  ⟨3563763,3848574⟩,
  ⟨3563724,3848539⟩,
  ⟨3563684,3848504⟩,
  ⟨3563645,3848468⟩,
  ⟨3563606,3848433⟩,
  ⟨3563566,3848398⟩,
  ⟨3563527,3848363⟩,
  ⟨3563488,3848327⟩,
  ⟨3563448,3848292⟩,
  ⟨3563409,3848257⟩,
  ⟨3563370,3848222⟩,
  ⟨3563330,3848186⟩,
  ⟨3563291,3848151⟩,
  ⟨3563252,3848116⟩,
  ⟨3563212,3848081⟩,
  ⟨3563173,3848045⟩,
  ⟨3563134,3848010⟩,
  ⟨3563095,3847975⟩,
  ⟨3563055,3847940⟩,
  ⟨3563016,3847905⟩
]

theorem screenB536700Block13888_13920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13888 screenB536700Boundary13920 screenB536700Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13888 screenB536700Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13920_13952 : List CellEndpoint := [
  ⟨3562977,3847869⟩,
  ⟨3562937,3847834⟩,
  ⟨3562898,3847799⟩,
  ⟨3562859,3847764⟩,
  ⟨3562820,3847729⟩,
  ⟨3562780,3847693⟩,
  ⟨3562741,3847658⟩,
  ⟨3562702,3847623⟩,
  ⟨3562662,3847588⟩,
  ⟨3562623,3847553⟩,
  ⟨3562584,3847517⟩,
  ⟨3562545,3847482⟩,
  ⟨3562505,3847447⟩,
  ⟨3562466,3847412⟩,
  ⟨3562427,3847377⟩,
  ⟨3562388,3847342⟩,
  ⟨3562348,3847306⟩,
  ⟨3562309,3847271⟩,
  ⟨3562270,3847236⟩,
  ⟨3562231,3847201⟩,
  ⟨3562191,3847166⟩,
  ⟨3562152,3847131⟩,
  ⟨3562113,3847095⟩,
  ⟨3562074,3847060⟩,
  ⟨3562034,3847025⟩,
  ⟨3561995,3846990⟩,
  ⟨3561956,3846955⟩,
  ⟨3561917,3846920⟩,
  ⟨3561877,3846884⟩,
  ⟨3561838,3846849⟩,
  ⟨3561799,3846814⟩,
  ⟨3561760,3846779⟩
]

theorem screenB536700Block13920_13952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13920 screenB536700Boundary13952 screenB536700Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13920 screenB536700Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13952_13984 : List CellEndpoint := [
  ⟨3561720,3846744⟩,
  ⟨3561681,3846709⟩,
  ⟨3561642,3846674⟩,
  ⟨3561603,3846638⟩,
  ⟨3561564,3846603⟩,
  ⟨3561524,3846568⟩,
  ⟨3561485,3846533⟩,
  ⟨3561446,3846498⟩,
  ⟨3561407,3846463⟩,
  ⟨3561368,3846428⟩,
  ⟨3561328,3846393⟩,
  ⟨3561289,3846358⟩,
  ⟨3561250,3846322⟩,
  ⟨3561211,3846287⟩,
  ⟨3561172,3846252⟩,
  ⟨3561132,3846217⟩,
  ⟨3561093,3846182⟩,
  ⟨3561054,3846147⟩,
  ⟨3561015,3846112⟩,
  ⟨3560976,3846077⟩,
  ⟨3560936,3846042⟩,
  ⟨3560897,3846007⟩,
  ⟨3560858,3845971⟩,
  ⟨3560819,3845936⟩,
  ⟨3560780,3845901⟩,
  ⟨3560741,3845866⟩,
  ⟨3560701,3845831⟩,
  ⟨3560662,3845796⟩,
  ⟨3560623,3845761⟩,
  ⟨3560584,3845726⟩,
  ⟨3560545,3845691⟩,
  ⟨3560506,3845656⟩
]

theorem screenB536700Block13952_13984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13952 screenB536700Boundary13984 screenB536700Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13952 screenB536700Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13984_14016 : List CellEndpoint := [
  ⟨3560466,3845621⟩,
  ⟨3560427,3845586⟩,
  ⟨3560388,3845551⟩,
  ⟨3560349,3845515⟩,
  ⟨3560310,3845480⟩,
  ⟨3560271,3845445⟩,
  ⟨3560232,3845410⟩,
  ⟨3560192,3845375⟩,
  ⟨3560153,3845340⟩,
  ⟨3560114,3845305⟩,
  ⟨3560075,3845270⟩,
  ⟨3560036,3845235⟩,
  ⟨3559997,3845200⟩,
  ⟨3559958,3845165⟩,
  ⟨3559918,3845130⟩,
  ⟨3559879,3845095⟩,
  ⟨3559840,3845060⟩,
  ⟨3559801,3845025⟩,
  ⟨3559762,3844990⟩,
  ⟨3559723,3844955⟩,
  ⟨3559684,3844920⟩,
  ⟨3559645,3844885⟩,
  ⟨3559606,3844850⟩,
  ⟨3559566,3844815⟩,
  ⟨3559527,3844780⟩,
  ⟨3559488,3844745⟩,
  ⟨3559449,3844710⟩,
  ⟨3559410,3844675⟩,
  ⟨3559371,3844640⟩,
  ⟨3559332,3844605⟩,
  ⟨3559293,3844570⟩,
  ⟨3559254,3844535⟩
]

theorem screenB536700Block13984_14016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13984 screenB536700Boundary14016 screenB536700Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 13984 screenB536700Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14016_14048 : List CellEndpoint := [
  ⟨3559215,3844500⟩,
  ⟨3559176,3844465⟩,
  ⟨3559136,3844430⟩,
  ⟨3559097,3844395⟩,
  ⟨3559058,3844360⟩,
  ⟨3559019,3844325⟩,
  ⟨3558980,3844290⟩,
  ⟨3558941,3844255⟩,
  ⟨3558902,3844220⟩,
  ⟨3558863,3844185⟩,
  ⟨3558824,3844150⟩,
  ⟨3558785,3844115⟩,
  ⟨3558746,3844080⟩,
  ⟨3558707,3844045⟩,
  ⟨3558668,3844010⟩,
  ⟨3558629,3843975⟩,
  ⟨3558589,3843940⟩,
  ⟨3558550,3843905⟩,
  ⟨3558511,3843870⟩,
  ⟨3558472,3843835⟩,
  ⟨3558433,3843800⟩,
  ⟨3558394,3843765⟩,
  ⟨3558355,3843730⟩,
  ⟨3558316,3843695⟩,
  ⟨3558277,3843660⟩,
  ⟨3558238,3843626⟩,
  ⟨3558199,3843591⟩,
  ⟨3558160,3843556⟩,
  ⟨3558121,3843521⟩,
  ⟨3558082,3843486⟩,
  ⟨3558043,3843451⟩,
  ⟨3558004,3843416⟩
]

theorem screenB536700Block14016_14048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14016 screenB536700Boundary14048 screenB536700Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14016 screenB536700Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14048_14080 : List CellEndpoint := [
  ⟨3557965,3843381⟩,
  ⟨3557926,3843346⟩,
  ⟨3557887,3843311⟩,
  ⟨3557848,3843276⟩,
  ⟨3557809,3843241⟩,
  ⟨3557770,3843206⟩,
  ⟨3557731,3843171⟩,
  ⟨3557692,3843137⟩,
  ⟨3557653,3843102⟩,
  ⟨3557614,3843067⟩,
  ⟨3557575,3843032⟩,
  ⟨3557536,3842997⟩,
  ⟨3557497,3842962⟩,
  ⟨3557458,3842927⟩,
  ⟨3557419,3842892⟩,
  ⟨3557380,3842857⟩,
  ⟨3557341,3842822⟩,
  ⟨3557302,3842788⟩,
  ⟨3557263,3842753⟩,
  ⟨3557224,3842718⟩,
  ⟨3557185,3842683⟩,
  ⟨3557146,3842648⟩,
  ⟨3557107,3842613⟩,
  ⟨3557068,3842578⟩,
  ⟨3557029,3842543⟩,
  ⟨3556990,3842509⟩,
  ⟨3556951,3842474⟩,
  ⟨3556912,3842439⟩,
  ⟨3556873,3842404⟩,
  ⟨3556834,3842369⟩,
  ⟨3556795,3842334⟩,
  ⟨3556756,3842299⟩
]

theorem screenB536700Block14048_14080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14048 screenB536700Boundary14080 screenB536700Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14048 screenB536700Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14080_14112 : List CellEndpoint := [
  ⟨3556718,3842265⟩,
  ⟨3556679,3842230⟩,
  ⟨3556640,3842195⟩,
  ⟨3556601,3842160⟩,
  ⟨3556562,3842125⟩,
  ⟨3556523,3842090⟩,
  ⟨3556484,3842055⟩,
  ⟨3556445,3842021⟩,
  ⟨3556406,3841986⟩,
  ⟨3556367,3841951⟩,
  ⟨3556328,3841916⟩,
  ⟨3556289,3841881⟩,
  ⟨3556250,3841846⟩,
  ⟨3556211,3841812⟩,
  ⟨3556172,3841777⟩,
  ⟨3556134,3841742⟩,
  ⟨3556095,3841707⟩,
  ⟨3556056,3841672⟩,
  ⟨3556017,3841638⟩,
  ⟨3555978,3841603⟩,
  ⟨3555939,3841568⟩,
  ⟨3555900,3841533⟩,
  ⟨3555861,3841498⟩,
  ⟨3555822,3841463⟩,
  ⟨3555783,3841429⟩,
  ⟨3555744,3841394⟩,
  ⟨3555706,3841359⟩,
  ⟨3555667,3841324⟩,
  ⟨3555628,3841289⟩,
  ⟨3555589,3841255⟩,
  ⟨3555550,3841220⟩,
  ⟨3555511,3841185⟩
]

theorem screenB536700Block14080_14112 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14080 screenB536700Boundary14112 screenB536700Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14080 screenB536700Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14112_14144 : List CellEndpoint := [
  ⟨3555472,3841150⟩,
  ⟨3555433,3841116⟩,
  ⟨3555395,3841081⟩,
  ⟨3555356,3841046⟩,
  ⟨3555317,3841011⟩,
  ⟨3555278,3840976⟩,
  ⟨3555239,3840942⟩,
  ⟨3555200,3840907⟩,
  ⟨3555161,3840872⟩,
  ⟨3555122,3840837⟩,
  ⟨3555084,3840803⟩,
  ⟨3555045,3840768⟩,
  ⟨3555006,3840733⟩,
  ⟨3554967,3840698⟩,
  ⟨3554928,3840664⟩,
  ⟨3554889,3840629⟩,
  ⟨3554851,3840594⟩,
  ⟨3554812,3840559⟩,
  ⟨3554773,3840525⟩,
  ⟨3554734,3840490⟩,
  ⟨3554695,3840455⟩,
  ⟨3554656,3840420⟩,
  ⟨3554617,3840386⟩,
  ⟨3554579,3840351⟩,
  ⟨3554540,3840316⟩,
  ⟨3554501,3840281⟩,
  ⟨3554462,3840247⟩,
  ⟨3554423,3840212⟩,
  ⟨3554385,3840177⟩,
  ⟨3554346,3840143⟩,
  ⟨3554307,3840108⟩,
  ⟨3554268,3840073⟩
]

theorem screenB536700Block14112_14144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14112 screenB536700Boundary14144 screenB536700Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14112 screenB536700Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14144_14176 : List CellEndpoint := [
  ⟨3554229,3840038⟩,
  ⟨3554191,3840004⟩,
  ⟨3554152,3839969⟩,
  ⟨3554113,3839934⟩,
  ⟨3554074,3839900⟩,
  ⟨3554035,3839865⟩,
  ⟨3553997,3839830⟩,
  ⟨3553958,3839795⟩,
  ⟨3553919,3839761⟩,
  ⟨3553880,3839726⟩,
  ⟨3553841,3839691⟩,
  ⟨3553803,3839657⟩,
  ⟨3553764,3839622⟩,
  ⟨3553725,3839587⟩,
  ⟨3553686,3839553⟩,
  ⟨3553647,3839518⟩,
  ⟨3553609,3839483⟩,
  ⟨3553570,3839449⟩,
  ⟨3553531,3839414⟩,
  ⟨3553492,3839379⟩,
  ⟨3553454,3839345⟩,
  ⟨3553415,3839310⟩,
  ⟨3553376,3839275⟩,
  ⟨3553337,3839241⟩,
  ⟨3553299,3839206⟩,
  ⟨3553260,3839171⟩,
  ⟨3553221,3839137⟩,
  ⟨3553182,3839102⟩,
  ⟨3553144,3839067⟩,
  ⟨3553105,3839033⟩,
  ⟨3553066,3838998⟩,
  ⟨3553027,3838963⟩
]

theorem screenB536700Block14144_14176 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14144 screenB536700Boundary14176 screenB536700Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14144 screenB536700Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14176_14208 : List CellEndpoint := [
  ⟨3552989,3838929⟩,
  ⟨3552950,3838894⟩,
  ⟨3552911,3838859⟩,
  ⟨3552872,3838825⟩,
  ⟨3552834,3838790⟩,
  ⟨3552795,3838755⟩,
  ⟨3552756,3838721⟩,
  ⟨3552717,3838686⟩,
  ⟨3552679,3838652⟩,
  ⟨3552640,3838617⟩,
  ⟨3552601,3838582⟩,
  ⟨3552563,3838548⟩,
  ⟨3552524,3838513⟩,
  ⟨3552485,3838478⟩,
  ⟨3552446,3838444⟩,
  ⟨3552408,3838409⟩,
  ⟨3552369,3838375⟩,
  ⟨3552330,3838340⟩,
  ⟨3552292,3838305⟩,
  ⟨3552253,3838271⟩,
  ⟨3552214,3838236⟩,
  ⟨3552176,3838202⟩,
  ⟨3552137,3838167⟩,
  ⟨3552098,3838132⟩,
  ⟨3552059,3838098⟩,
  ⟨3552021,3838063⟩,
  ⟨3551982,3838029⟩,
  ⟨3551943,3837994⟩,
  ⟨3551905,3837959⟩,
  ⟨3551866,3837925⟩,
  ⟨3551827,3837890⟩,
  ⟨3551789,3837856⟩
]

theorem screenB536700Block14176_14208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14176 screenB536700Boundary14208 screenB536700Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14176 screenB536700Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14208_14240 : List CellEndpoint := [
  ⟨3551750,3837821⟩,
  ⟨3551711,3837787⟩,
  ⟨3551673,3837752⟩,
  ⟨3551634,3837717⟩,
  ⟨3551595,3837683⟩,
  ⟨3551557,3837648⟩,
  ⟨3551518,3837614⟩,
  ⟨3551479,3837579⟩,
  ⟨3551441,3837545⟩,
  ⟨3551402,3837510⟩,
  ⟨3551363,3837475⟩,
  ⟨3551325,3837441⟩,
  ⟨3551286,3837406⟩,
  ⟨3551247,3837372⟩,
  ⟨3551209,3837337⟩,
  ⟨3551170,3837303⟩,
  ⟨3551131,3837268⟩,
  ⟨3551093,3837234⟩,
  ⟨3551054,3837199⟩,
  ⟨3551016,3837165⟩,
  ⟨3550977,3837130⟩,
  ⟨3550938,3837095⟩,
  ⟨3550900,3837061⟩,
  ⟨3550861,3837026⟩,
  ⟨3550822,3836992⟩,
  ⟨3550784,3836957⟩,
  ⟨3550745,3836923⟩,
  ⟨3550707,3836888⟩,
  ⟨3550668,3836854⟩,
  ⟨3550629,3836819⟩,
  ⟨3550591,3836785⟩,
  ⟨3550552,3836750⟩
]

theorem screenB536700Block14208_14240 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14208 screenB536700Boundary14240 screenB536700Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14208 screenB536700Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14240_14272 : List CellEndpoint := [
  ⟨3550513,3836716⟩,
  ⟨3550475,3836681⟩,
  ⟨3550436,3836647⟩,
  ⟨3550398,3836612⟩,
  ⟨3550359,3836578⟩,
  ⟨3550320,3836543⟩,
  ⟨3550282,3836509⟩,
  ⟨3550243,3836474⟩,
  ⟨3550205,3836440⟩,
  ⟨3550166,3836405⟩,
  ⟨3550127,3836371⟩,
  ⟨3550089,3836336⟩,
  ⟨3550050,3836302⟩,
  ⟨3550012,3836267⟩,
  ⟨3549973,3836233⟩,
  ⟨3549935,3836198⟩,
  ⟨3549896,3836164⟩,
  ⟨3549857,3836129⟩,
  ⟨3549819,3836095⟩,
  ⟨3549780,3836061⟩,
  ⟨3549742,3836026⟩,
  ⟨3549703,3835992⟩,
  ⟨3549665,3835957⟩,
  ⟨3549626,3835923⟩,
  ⟨3549587,3835888⟩,
  ⟨3549549,3835854⟩,
  ⟨3549510,3835819⟩,
  ⟨3549472,3835785⟩,
  ⟨3549433,3835750⟩,
  ⟨3549395,3835716⟩,
  ⟨3549356,3835682⟩,
  ⟨3549318,3835647⟩
]

theorem screenB536700Block14240_14272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14240 screenB536700Boundary14272 screenB536700Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14240 screenB536700Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14272_14304 : List CellEndpoint := [
  ⟨3549279,3835613⟩,
  ⟨3549241,3835578⟩,
  ⟨3549202,3835544⟩,
  ⟨3549164,3835509⟩,
  ⟨3549125,3835475⟩,
  ⟨3549086,3835440⟩,
  ⟨3549048,3835406⟩,
  ⟨3549009,3835372⟩,
  ⟨3548971,3835337⟩,
  ⟨3548932,3835303⟩,
  ⟨3548894,3835268⟩,
  ⟨3548855,3835234⟩,
  ⟨3548817,3835200⟩,
  ⟨3548778,3835165⟩,
  ⟨3548740,3835131⟩,
  ⟨3548701,3835096⟩,
  ⟨3548663,3835062⟩,
  ⟨3548624,3835028⟩,
  ⟨3548586,3834993⟩,
  ⟨3548547,3834959⟩,
  ⟨3548509,3834924⟩,
  ⟨3548470,3834890⟩,
  ⟨3548432,3834856⟩,
  ⟨3548393,3834821⟩,
  ⟨3548355,3834787⟩,
  ⟨3548316,3834752⟩,
  ⟨3548278,3834718⟩,
  ⟨3548239,3834684⟩,
  ⟨3548201,3834649⟩,
  ⟨3548162,3834615⟩,
  ⟨3548124,3834580⟩,
  ⟨3548086,3834546⟩
]

theorem screenB536700Block14272_14304 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14272 screenB536700Boundary14304 screenB536700Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14272 screenB536700Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows14304_14336 : List CellEndpoint := [
  ⟨3548047,3834512⟩,
  ⟨3548009,3834477⟩,
  ⟨3547970,3834443⟩,
  ⟨3547932,3834409⟩,
  ⟨3547893,3834374⟩,
  ⟨3547855,3834340⟩,
  ⟨3547816,3834306⟩,
  ⟨3547778,3834271⟩,
  ⟨3547739,3834237⟩,
  ⟨3547701,3834202⟩,
  ⟨3547662,3834168⟩,
  ⟨3547624,3834134⟩,
  ⟨3547586,3834099⟩,
  ⟨3547547,3834065⟩,
  ⟨3547509,3834031⟩,
  ⟨3547470,3833996⟩,
  ⟨3547432,3833962⟩,
  ⟨3547393,3833928⟩,
  ⟨3547355,3833893⟩,
  ⟨3547317,3833859⟩,
  ⟨3547278,3833825⟩,
  ⟨3547240,3833790⟩,
  ⟨3547201,3833756⟩,
  ⟨3547163,3833722⟩,
  ⟨3547124,3833687⟩,
  ⟨3547086,3833653⟩,
  ⟨3547048,3833619⟩,
  ⟨3547009,3833585⟩,
  ⟨3546971,3833550⟩,
  ⟨3546932,3833516⟩,
  ⟨3546894,3833482⟩,
  ⟨3546856,3833447⟩
]

theorem screenB536700Block14304_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14304 screenB536700Boundary14336 screenB536700Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 14304 screenB536700Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows13312_13376 : List CellEndpoint := screenB536700Rows13312_13344++screenB536700Rows13344_13376
theorem screenB536700Block13312_13376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary13376 screenB536700Rows13312_13376 :=
  screenB536700Block13312_13344.append screenB536700Block13344_13376

def screenB536700Rows13376_13440 : List CellEndpoint := screenB536700Rows13376_13408++screenB536700Rows13408_13440
theorem screenB536700Block13376_13440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13376 screenB536700Boundary13440 screenB536700Rows13376_13440 :=
  screenB536700Block13376_13408.append screenB536700Block13408_13440

def screenB536700Rows13312_13440 : List CellEndpoint := screenB536700Rows13312_13376++screenB536700Rows13376_13440
theorem screenB536700Block13312_13440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary13440 screenB536700Rows13312_13440 :=
  screenB536700Block13312_13376.append screenB536700Block13376_13440

def screenB536700Rows13440_13504 : List CellEndpoint := screenB536700Rows13440_13472++screenB536700Rows13472_13504
theorem screenB536700Block13440_13504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13440 screenB536700Boundary13504 screenB536700Rows13440_13504 :=
  screenB536700Block13440_13472.append screenB536700Block13472_13504

def screenB536700Rows13504_13568 : List CellEndpoint := screenB536700Rows13504_13536++screenB536700Rows13536_13568
theorem screenB536700Block13504_13568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13504 screenB536700Boundary13568 screenB536700Rows13504_13568 :=
  screenB536700Block13504_13536.append screenB536700Block13536_13568

def screenB536700Rows13440_13568 : List CellEndpoint := screenB536700Rows13440_13504++screenB536700Rows13504_13568
theorem screenB536700Block13440_13568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13440 screenB536700Boundary13568 screenB536700Rows13440_13568 :=
  screenB536700Block13440_13504.append screenB536700Block13504_13568

def screenB536700Rows13312_13568 : List CellEndpoint := screenB536700Rows13312_13440++screenB536700Rows13440_13568
theorem screenB536700Block13312_13568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary13568 screenB536700Rows13312_13568 :=
  screenB536700Block13312_13440.append screenB536700Block13440_13568

def screenB536700Rows13568_13632 : List CellEndpoint := screenB536700Rows13568_13600++screenB536700Rows13600_13632
theorem screenB536700Block13568_13632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13568 screenB536700Boundary13632 screenB536700Rows13568_13632 :=
  screenB536700Block13568_13600.append screenB536700Block13600_13632

def screenB536700Rows13632_13696 : List CellEndpoint := screenB536700Rows13632_13664++screenB536700Rows13664_13696
theorem screenB536700Block13632_13696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13632 screenB536700Boundary13696 screenB536700Rows13632_13696 :=
  screenB536700Block13632_13664.append screenB536700Block13664_13696

def screenB536700Rows13568_13696 : List CellEndpoint := screenB536700Rows13568_13632++screenB536700Rows13632_13696
theorem screenB536700Block13568_13696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13568 screenB536700Boundary13696 screenB536700Rows13568_13696 :=
  screenB536700Block13568_13632.append screenB536700Block13632_13696

def screenB536700Rows13696_13760 : List CellEndpoint := screenB536700Rows13696_13728++screenB536700Rows13728_13760
theorem screenB536700Block13696_13760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13696 screenB536700Boundary13760 screenB536700Rows13696_13760 :=
  screenB536700Block13696_13728.append screenB536700Block13728_13760

def screenB536700Rows13760_13824 : List CellEndpoint := screenB536700Rows13760_13792++screenB536700Rows13792_13824
theorem screenB536700Block13760_13824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13760 screenB536700Boundary13824 screenB536700Rows13760_13824 :=
  screenB536700Block13760_13792.append screenB536700Block13792_13824

def screenB536700Rows13696_13824 : List CellEndpoint := screenB536700Rows13696_13760++screenB536700Rows13760_13824
theorem screenB536700Block13696_13824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13696 screenB536700Boundary13824 screenB536700Rows13696_13824 :=
  screenB536700Block13696_13760.append screenB536700Block13760_13824

def screenB536700Rows13568_13824 : List CellEndpoint := screenB536700Rows13568_13696++screenB536700Rows13696_13824
theorem screenB536700Block13568_13824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13568 screenB536700Boundary13824 screenB536700Rows13568_13824 :=
  screenB536700Block13568_13696.append screenB536700Block13696_13824

def screenB536700Rows13312_13824 : List CellEndpoint := screenB536700Rows13312_13568++screenB536700Rows13568_13824
theorem screenB536700Block13312_13824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary13824 screenB536700Rows13312_13824 :=
  screenB536700Block13312_13568.append screenB536700Block13568_13824

def screenB536700Rows13824_13888 : List CellEndpoint := screenB536700Rows13824_13856++screenB536700Rows13856_13888
theorem screenB536700Block13824_13888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13824 screenB536700Boundary13888 screenB536700Rows13824_13888 :=
  screenB536700Block13824_13856.append screenB536700Block13856_13888

def screenB536700Rows13888_13952 : List CellEndpoint := screenB536700Rows13888_13920++screenB536700Rows13920_13952
theorem screenB536700Block13888_13952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13888 screenB536700Boundary13952 screenB536700Rows13888_13952 :=
  screenB536700Block13888_13920.append screenB536700Block13920_13952

def screenB536700Rows13824_13952 : List CellEndpoint := screenB536700Rows13824_13888++screenB536700Rows13888_13952
theorem screenB536700Block13824_13952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13824 screenB536700Boundary13952 screenB536700Rows13824_13952 :=
  screenB536700Block13824_13888.append screenB536700Block13888_13952

def screenB536700Rows13952_14016 : List CellEndpoint := screenB536700Rows13952_13984++screenB536700Rows13984_14016
theorem screenB536700Block13952_14016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13952 screenB536700Boundary14016 screenB536700Rows13952_14016 :=
  screenB536700Block13952_13984.append screenB536700Block13984_14016

def screenB536700Rows14016_14080 : List CellEndpoint := screenB536700Rows14016_14048++screenB536700Rows14048_14080
theorem screenB536700Block14016_14080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14016 screenB536700Boundary14080 screenB536700Rows14016_14080 :=
  screenB536700Block14016_14048.append screenB536700Block14048_14080

def screenB536700Rows13952_14080 : List CellEndpoint := screenB536700Rows13952_14016++screenB536700Rows14016_14080
theorem screenB536700Block13952_14080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13952 screenB536700Boundary14080 screenB536700Rows13952_14080 :=
  screenB536700Block13952_14016.append screenB536700Block14016_14080

def screenB536700Rows13824_14080 : List CellEndpoint := screenB536700Rows13824_13952++screenB536700Rows13952_14080
theorem screenB536700Block13824_14080 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13824 screenB536700Boundary14080 screenB536700Rows13824_14080 :=
  screenB536700Block13824_13952.append screenB536700Block13952_14080

def screenB536700Rows14080_14144 : List CellEndpoint := screenB536700Rows14080_14112++screenB536700Rows14112_14144
theorem screenB536700Block14080_14144 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14080 screenB536700Boundary14144 screenB536700Rows14080_14144 :=
  screenB536700Block14080_14112.append screenB536700Block14112_14144

def screenB536700Rows14144_14208 : List CellEndpoint := screenB536700Rows14144_14176++screenB536700Rows14176_14208
theorem screenB536700Block14144_14208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14144 screenB536700Boundary14208 screenB536700Rows14144_14208 :=
  screenB536700Block14144_14176.append screenB536700Block14176_14208

def screenB536700Rows14080_14208 : List CellEndpoint := screenB536700Rows14080_14144++screenB536700Rows14144_14208
theorem screenB536700Block14080_14208 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14080 screenB536700Boundary14208 screenB536700Rows14080_14208 :=
  screenB536700Block14080_14144.append screenB536700Block14144_14208

def screenB536700Rows14208_14272 : List CellEndpoint := screenB536700Rows14208_14240++screenB536700Rows14240_14272
theorem screenB536700Block14208_14272 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14208 screenB536700Boundary14272 screenB536700Rows14208_14272 :=
  screenB536700Block14208_14240.append screenB536700Block14240_14272

def screenB536700Rows14272_14336 : List CellEndpoint := screenB536700Rows14272_14304++screenB536700Rows14304_14336
theorem screenB536700Block14272_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14272 screenB536700Boundary14336 screenB536700Rows14272_14336 :=
  screenB536700Block14272_14304.append screenB536700Block14304_14336

def screenB536700Rows14208_14336 : List CellEndpoint := screenB536700Rows14208_14272++screenB536700Rows14272_14336
theorem screenB536700Block14208_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14208 screenB536700Boundary14336 screenB536700Rows14208_14336 :=
  screenB536700Block14208_14272.append screenB536700Block14272_14336

def screenB536700Rows14080_14336 : List CellEndpoint := screenB536700Rows14080_14208++screenB536700Rows14208_14336
theorem screenB536700Block14080_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary14080 screenB536700Boundary14336 screenB536700Rows14080_14336 :=
  screenB536700Block14080_14208.append screenB536700Block14208_14336

def screenB536700Rows13824_14336 : List CellEndpoint := screenB536700Rows13824_14080++screenB536700Rows14080_14336
theorem screenB536700Block13824_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13824 screenB536700Boundary14336 screenB536700Rows13824_14336 :=
  screenB536700Block13824_14080.append screenB536700Block14080_14336

def screenB536700Rows13312_14336 : List CellEndpoint := screenB536700Rows13312_13824++screenB536700Rows13824_14336
theorem screenB536700Block13312_14336 : GridCertificateBlock screenB536700Parameters screenB536700Boundary13312 screenB536700Boundary14336 screenB536700Rows13312_14336 :=
  screenB536700Block13312_13824.append screenB536700Block13824_14336

end V8.RealModel.ScreenGrid
