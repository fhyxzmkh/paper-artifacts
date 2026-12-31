import V8Math.ScreenB541500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB541500Rows13312_13344 : List CellEndpoint := [
  ⟨3589743,3871913⟩,
  ⟨3589702,3871876⟩,
  ⟨3589661,3871840⟩,
  ⟨3589621,3871803⟩,
  ⟨3589580,3871767⟩,
  ⟨3589539,3871730⟩,
  ⟨3589499,3871693⟩,
  ⟨3589458,3871657⟩,
  ⟨3589417,3871620⟩,
  ⟨3589377,3871584⟩,
  ⟨3589336,3871547⟩,
  ⟨3589296,3871511⟩,
  ⟨3589255,3871474⟩,
  ⟨3589214,3871437⟩,
  ⟨3589174,3871401⟩,
  ⟨3589133,3871364⟩,
  ⟨3589092,3871328⟩,
  ⟨3589052,3871291⟩,
  ⟨3589011,3871254⟩,
  ⟨3588971,3871218⟩,
  ⟨3588930,3871181⟩,
  ⟨3588889,3871145⟩,
  ⟨3588849,3871108⟩,
  ⟨3588808,3871072⟩,
  ⟨3588768,3871035⟩,
  ⟨3588727,3870999⟩,
  ⟨3588686,3870962⟩,
  ⟨3588646,3870925⟩,
  ⟨3588605,3870889⟩,
  ⟨3588565,3870852⟩,
  ⟨3588524,3870816⟩,
  ⟨3588483,3870779⟩
]

theorem screenB541500Block13312_13344 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary13344 screenB541500Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13312 screenB541500Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13344_13376 : List CellEndpoint := [
  ⟨3588443,3870743⟩,
  ⟨3588402,3870706⟩,
  ⟨3588362,3870670⟩,
  ⟨3588321,3870633⟩,
  ⟨3588281,3870597⟩,
  ⟨3588240,3870560⟩,
  ⟨3588199,3870524⟩,
  ⟨3588159,3870487⟩,
  ⟨3588118,3870451⟩,
  ⟨3588078,3870414⟩,
  ⟨3588037,3870378⟩,
  ⟨3587997,3870341⟩,
  ⟨3587956,3870305⟩,
  ⟨3587916,3870268⟩,
  ⟨3587875,3870232⟩,
  ⟨3587834,3870195⟩,
  ⟨3587794,3870159⟩,
  ⟨3587753,3870122⟩,
  ⟨3587713,3870086⟩,
  ⟨3587672,3870049⟩,
  ⟨3587632,3870013⟩,
  ⟨3587591,3869976⟩,
  ⟨3587551,3869940⟩,
  ⟨3587510,3869903⟩,
  ⟨3587470,3869867⟩,
  ⟨3587429,3869830⟩,
  ⟨3587389,3869794⟩,
  ⟨3587348,3869757⟩,
  ⟨3587308,3869721⟩,
  ⟨3587267,3869684⟩,
  ⟨3587227,3869648⟩,
  ⟨3587186,3869611⟩
]

theorem screenB541500Block13344_13376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13344 screenB541500Boundary13376 screenB541500Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13344 screenB541500Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13376_13408 : List CellEndpoint := [
  ⟨3587146,3869575⟩,
  ⟨3587105,3869538⟩,
  ⟨3587065,3869502⟩,
  ⟨3587024,3869466⟩,
  ⟨3586984,3869429⟩,
  ⟨3586943,3869393⟩,
  ⟨3586903,3869356⟩,
  ⟨3586862,3869320⟩,
  ⟨3586822,3869283⟩,
  ⟨3586781,3869247⟩,
  ⟨3586741,3869211⟩,
  ⟨3586700,3869174⟩,
  ⟨3586660,3869138⟩,
  ⟨3586619,3869101⟩,
  ⟨3586579,3869065⟩,
  ⟨3586538,3869028⟩,
  ⟨3586498,3868992⟩,
  ⟨3586458,3868956⟩,
  ⟨3586417,3868919⟩,
  ⟨3586377,3868883⟩,
  ⟨3586336,3868846⟩,
  ⟨3586296,3868810⟩,
  ⟨3586255,3868773⟩,
  ⟨3586215,3868737⟩,
  ⟨3586174,3868701⟩,
  ⟨3586134,3868664⟩,
  ⟨3586094,3868628⟩,
  ⟨3586053,3868592⟩,
  ⟨3586013,3868555⟩,
  ⟨3585972,3868519⟩,
  ⟨3585932,3868482⟩,
  ⟨3585891,3868446⟩
]

theorem screenB541500Block13376_13408 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13376 screenB541500Boundary13408 screenB541500Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13376 screenB541500Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13408_13440 : List CellEndpoint := [
  ⟨3585851,3868410⟩,
  ⟨3585811,3868373⟩,
  ⟨3585770,3868337⟩,
  ⟨3585730,3868300⟩,
  ⟨3585689,3868264⟩,
  ⟨3585649,3868228⟩,
  ⟨3585609,3868191⟩,
  ⟨3585568,3868155⟩,
  ⟨3585528,3868119⟩,
  ⟨3585487,3868082⟩,
  ⟨3585447,3868046⟩,
  ⟨3585406,3868010⟩,
  ⟨3585366,3867973⟩,
  ⟨3585326,3867937⟩,
  ⟨3585285,3867901⟩,
  ⟨3585245,3867864⟩,
  ⟨3585205,3867828⟩,
  ⟨3585164,3867791⟩,
  ⟨3585124,3867755⟩,
  ⟨3585083,3867719⟩,
  ⟨3585043,3867682⟩,
  ⟨3585003,3867646⟩,
  ⟨3584962,3867610⟩,
  ⟨3584922,3867574⟩,
  ⟨3584882,3867537⟩,
  ⟨3584841,3867501⟩,
  ⟨3584801,3867465⟩,
  ⟨3584760,3867428⟩,
  ⟨3584720,3867392⟩,
  ⟨3584680,3867356⟩,
  ⟨3584639,3867319⟩,
  ⟨3584599,3867283⟩
]

theorem screenB541500Block13408_13440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13408 screenB541500Boundary13440 screenB541500Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13408 screenB541500Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13440_13472 : List CellEndpoint := [
  ⟨3584559,3867247⟩,
  ⟨3584518,3867210⟩,
  ⟨3584478,3867174⟩,
  ⟨3584438,3867138⟩,
  ⟨3584397,3867102⟩,
  ⟨3584357,3867065⟩,
  ⟨3584317,3867029⟩,
  ⟨3584276,3866993⟩,
  ⟨3584236,3866956⟩,
  ⟨3584196,3866920⟩,
  ⟨3584155,3866884⟩,
  ⟨3584115,3866848⟩,
  ⟨3584075,3866811⟩,
  ⟨3584034,3866775⟩,
  ⟨3583994,3866739⟩,
  ⟨3583954,3866702⟩,
  ⟨3583913,3866666⟩,
  ⟨3583873,3866630⟩,
  ⟨3583833,3866594⟩,
  ⟨3583792,3866557⟩,
  ⟨3583752,3866521⟩,
  ⟨3583712,3866485⟩,
  ⟨3583672,3866449⟩,
  ⟨3583631,3866412⟩,
  ⟨3583591,3866376⟩,
  ⟨3583551,3866340⟩,
  ⟨3583510,3866304⟩,
  ⟨3583470,3866267⟩,
  ⟨3583430,3866231⟩,
  ⟨3583390,3866195⟩,
  ⟨3583349,3866159⟩,
  ⟨3583309,3866122⟩
]

theorem screenB541500Block13440_13472 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13440 screenB541500Boundary13472 screenB541500Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13440 screenB541500Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13472_13504 : List CellEndpoint := [
  ⟨3583269,3866086⟩,
  ⟨3583228,3866050⟩,
  ⟨3583188,3866014⟩,
  ⟨3583148,3865978⟩,
  ⟨3583108,3865941⟩,
  ⟨3583067,3865905⟩,
  ⟨3583027,3865869⟩,
  ⟨3582987,3865833⟩,
  ⟨3582947,3865797⟩,
  ⟨3582906,3865760⟩,
  ⟨3582866,3865724⟩,
  ⟨3582826,3865688⟩,
  ⟨3582786,3865652⟩,
  ⟨3582745,3865616⟩,
  ⟨3582705,3865579⟩,
  ⟨3582665,3865543⟩,
  ⟨3582625,3865507⟩,
  ⟨3582584,3865471⟩,
  ⟨3582544,3865435⟩,
  ⟨3582504,3865398⟩,
  ⟨3582464,3865362⟩,
  ⟨3582423,3865326⟩,
  ⟨3582383,3865290⟩,
  ⟨3582343,3865254⟩,
  ⟨3582303,3865218⟩,
  ⟨3582262,3865181⟩,
  ⟨3582222,3865145⟩,
  ⟨3582182,3865109⟩,
  ⟨3582142,3865073⟩,
  ⟨3582102,3865037⟩,
  ⟨3582061,3865001⟩,
  ⟨3582021,3864964⟩
]

theorem screenB541500Block13472_13504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13472 screenB541500Boundary13504 screenB541500Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13472 screenB541500Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13504_13536 : List CellEndpoint := [
  ⟨3581981,3864928⟩,
  ⟨3581941,3864892⟩,
  ⟨3581901,3864856⟩,
  ⟨3581860,3864820⟩,
  ⟨3581820,3864784⟩,
  ⟨3581780,3864748⟩,
  ⟨3581740,3864711⟩,
  ⟨3581700,3864675⟩,
  ⟨3581660,3864639⟩,
  ⟨3581619,3864603⟩,
  ⟨3581579,3864567⟩,
  ⟨3581539,3864531⟩,
  ⟨3581499,3864495⟩,
  ⟨3581459,3864459⟩,
  ⟨3581418,3864422⟩,
  ⟨3581378,3864386⟩,
  ⟨3581338,3864350⟩,
  ⟨3581298,3864314⟩,
  ⟨3581258,3864278⟩,
  ⟨3581218,3864242⟩,
  ⟨3581178,3864206⟩,
  ⟨3581137,3864170⟩,
  ⟨3581097,3864134⟩,
  ⟨3581057,3864097⟩,
  ⟨3581017,3864061⟩,
  ⟨3580977,3864025⟩,
  ⟨3580937,3863989⟩,
  ⟨3580897,3863953⟩,
  ⟨3580856,3863917⟩,
  ⟨3580816,3863881⟩,
  ⟨3580776,3863845⟩,
  ⟨3580736,3863809⟩
]

theorem screenB541500Block13504_13536 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13504 screenB541500Boundary13536 screenB541500Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13504 screenB541500Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13536_13568 : List CellEndpoint := [
  ⟨3580696,3863773⟩,
  ⟨3580656,3863737⟩,
  ⟨3580616,3863701⟩,
  ⟨3580576,3863664⟩,
  ⟨3580535,3863628⟩,
  ⟨3580495,3863592⟩,
  ⟨3580455,3863556⟩,
  ⟨3580415,3863520⟩,
  ⟨3580375,3863484⟩,
  ⟨3580335,3863448⟩,
  ⟨3580295,3863412⟩,
  ⟨3580255,3863376⟩,
  ⟨3580215,3863340⟩,
  ⟨3580174,3863304⟩,
  ⟨3580134,3863268⟩,
  ⟨3580094,3863232⟩,
  ⟨3580054,3863196⟩,
  ⟨3580014,3863160⟩,
  ⟨3579974,3863124⟩,
  ⟨3579934,3863088⟩,
  ⟨3579894,3863052⟩,
  ⟨3579854,3863016⟩,
  ⟨3579814,3862980⟩,
  ⟨3579774,3862944⟩,
  ⟨3579734,3862908⟩,
  ⟨3579694,3862872⟩,
  ⟨3579653,3862836⟩,
  ⟨3579613,3862800⟩,
  ⟨3579573,3862764⟩,
  ⟨3579533,3862728⟩,
  ⟨3579493,3862692⟩,
  ⟨3579453,3862656⟩
]

theorem screenB541500Block13536_13568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13536 screenB541500Boundary13568 screenB541500Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13536 screenB541500Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13568_13600 : List CellEndpoint := [
  ⟨3579413,3862620⟩,
  ⟨3579373,3862584⟩,
  ⟨3579333,3862548⟩,
  ⟨3579293,3862512⟩,
  ⟨3579253,3862476⟩,
  ⟨3579213,3862440⟩,
  ⟨3579173,3862404⟩,
  ⟨3579133,3862368⟩,
  ⟨3579093,3862332⟩,
  ⟨3579053,3862296⟩,
  ⟨3579013,3862260⟩,
  ⟨3578973,3862224⟩,
  ⟨3578933,3862188⟩,
  ⟨3578893,3862152⟩,
  ⟨3578853,3862116⟩,
  ⟨3578813,3862080⟩,
  ⟨3578773,3862044⟩,
  ⟨3578733,3862008⟩,
  ⟨3578693,3861972⟩,
  ⟨3578653,3861936⟩,
  ⟨3578613,3861900⟩,
  ⟨3578573,3861864⟩,
  ⟨3578533,3861828⟩,
  ⟨3578493,3861792⟩,
  ⟨3578453,3861756⟩,
  ⟨3578413,3861720⟩,
  ⟨3578373,3861684⟩,
  ⟨3578333,3861648⟩,
  ⟨3578293,3861613⟩,
  ⟨3578253,3861577⟩,
  ⟨3578213,3861541⟩,
  ⟨3578173,3861505⟩
]

theorem screenB541500Block13568_13600 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13568 screenB541500Boundary13600 screenB541500Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13568 screenB541500Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13600_13632 : List CellEndpoint := [
  ⟨3578133,3861469⟩,
  ⟨3578093,3861433⟩,
  ⟨3578053,3861397⟩,
  ⟨3578013,3861361⟩,
  ⟨3577973,3861325⟩,
  ⟨3577933,3861289⟩,
  ⟨3577893,3861253⟩,
  ⟨3577853,3861217⟩,
  ⟨3577813,3861181⟩,
  ⟨3577773,3861146⟩,
  ⟨3577733,3861110⟩,
  ⟨3577693,3861074⟩,
  ⟨3577653,3861038⟩,
  ⟨3577613,3861002⟩,
  ⟨3577573,3860966⟩,
  ⟨3577533,3860930⟩,
  ⟨3577493,3860894⟩,
  ⟨3577454,3860858⟩,
  ⟨3577414,3860823⟩,
  ⟨3577374,3860787⟩,
  ⟨3577334,3860751⟩,
  ⟨3577294,3860715⟩,
  ⟨3577254,3860679⟩,
  ⟨3577214,3860643⟩,
  ⟨3577174,3860607⟩,
  ⟨3577134,3860571⟩,
  ⟨3577094,3860536⟩,
  ⟨3577054,3860500⟩,
  ⟨3577014,3860464⟩,
  ⟨3576974,3860428⟩,
  ⟨3576934,3860392⟩,
  ⟨3576895,3860356⟩
]

theorem screenB541500Block13600_13632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13600 screenB541500Boundary13632 screenB541500Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13600 screenB541500Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13632_13664 : List CellEndpoint := [
  ⟨3576855,3860320⟩,
  ⟨3576815,3860285⟩,
  ⟨3576775,3860249⟩,
  ⟨3576735,3860213⟩,
  ⟨3576695,3860177⟩,
  ⟨3576655,3860141⟩,
  ⟨3576615,3860105⟩,
  ⟨3576575,3860070⟩,
  ⟨3576536,3860034⟩,
  ⟨3576496,3859998⟩,
  ⟨3576456,3859962⟩,
  ⟨3576416,3859926⟩,
  ⟨3576376,3859890⟩,
  ⟨3576336,3859855⟩,
  ⟨3576296,3859819⟩,
  ⟨3576256,3859783⟩,
  ⟨3576217,3859747⟩,
  ⟨3576177,3859711⟩,
  ⟨3576137,3859676⟩,
  ⟨3576097,3859640⟩,
  ⟨3576057,3859604⟩,
  ⟨3576017,3859568⟩,
  ⟨3575977,3859532⟩,
  ⟨3575937,3859497⟩,
  ⟨3575898,3859461⟩,
  ⟨3575858,3859425⟩,
  ⟨3575818,3859389⟩,
  ⟨3575778,3859353⟩,
  ⟨3575738,3859318⟩,
  ⟨3575698,3859282⟩,
  ⟨3575659,3859246⟩,
  ⟨3575619,3859210⟩
]

theorem screenB541500Block13632_13664 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13632 screenB541500Boundary13664 screenB541500Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13632 screenB541500Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13664_13696 : List CellEndpoint := [
  ⟨3575579,3859175⟩,
  ⟨3575539,3859139⟩,
  ⟨3575499,3859103⟩,
  ⟨3575459,3859067⟩,
  ⟨3575420,3859031⟩,
  ⟨3575380,3858996⟩,
  ⟨3575340,3858960⟩,
  ⟨3575300,3858924⟩,
  ⟨3575260,3858888⟩,
  ⟨3575221,3858853⟩,
  ⟨3575181,3858817⟩,
  ⟨3575141,3858781⟩,
  ⟨3575101,3858745⟩,
  ⟨3575061,3858710⟩,
  ⟨3575022,3858674⟩,
  ⟨3574982,3858638⟩,
  ⟨3574942,3858602⟩,
  ⟨3574902,3858567⟩,
  ⟨3574862,3858531⟩,
  ⟨3574823,3858495⟩,
  ⟨3574783,3858459⟩,
  ⟨3574743,3858424⟩,
  ⟨3574703,3858388⟩,
  ⟨3574663,3858352⟩,
  ⟨3574624,3858317⟩,
  ⟨3574584,3858281⟩,
  ⟨3574544,3858245⟩,
  ⟨3574504,3858209⟩,
  ⟨3574465,3858174⟩,
  ⟨3574425,3858138⟩,
  ⟨3574385,3858102⟩,
  ⟨3574345,3858067⟩
]

theorem screenB541500Block13664_13696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13664 screenB541500Boundary13696 screenB541500Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13664 screenB541500Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13696_13728 : List CellEndpoint := [
  ⟨3574306,3858031⟩,
  ⟨3574266,3857995⟩,
  ⟨3574226,3857960⟩,
  ⟨3574186,3857924⟩,
  ⟨3574147,3857888⟩,
  ⟨3574107,3857852⟩,
  ⟨3574067,3857817⟩,
  ⟨3574027,3857781⟩,
  ⟨3573988,3857745⟩,
  ⟨3573948,3857710⟩,
  ⟨3573908,3857674⟩,
  ⟨3573868,3857638⟩,
  ⟨3573829,3857603⟩,
  ⟨3573789,3857567⟩,
  ⟨3573749,3857531⟩,
  ⟨3573709,3857496⟩,
  ⟨3573670,3857460⟩,
  ⟨3573630,3857424⟩,
  ⟨3573590,3857389⟩,
  ⟨3573551,3857353⟩,
  ⟨3573511,3857317⟩,
  ⟨3573471,3857282⟩,
  ⟨3573431,3857246⟩,
  ⟨3573392,3857210⟩,
  ⟨3573352,3857175⟩,
  ⟨3573312,3857139⟩,
  ⟨3573273,3857104⟩,
  ⟨3573233,3857068⟩,
  ⟨3573193,3857032⟩,
  ⟨3573154,3856997⟩,
  ⟨3573114,3856961⟩,
  ⟨3573074,3856925⟩
]

theorem screenB541500Block13696_13728 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13696 screenB541500Boundary13728 screenB541500Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13696 screenB541500Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13728_13760 : List CellEndpoint := [
  ⟨3573035,3856890⟩,
  ⟨3572995,3856854⟩,
  ⟨3572955,3856818⟩,
  ⟨3572916,3856783⟩,
  ⟨3572876,3856747⟩,
  ⟨3572836,3856712⟩,
  ⟨3572797,3856676⟩,
  ⟨3572757,3856640⟩,
  ⟨3572717,3856605⟩,
  ⟨3572678,3856569⟩,
  ⟨3572638,3856534⟩,
  ⟨3572598,3856498⟩,
  ⟨3572559,3856462⟩,
  ⟨3572519,3856427⟩,
  ⟨3572479,3856391⟩,
  ⟨3572440,3856356⟩,
  ⟨3572400,3856320⟩,
  ⟨3572360,3856284⟩,
  ⟨3572321,3856249⟩,
  ⟨3572281,3856213⟩,
  ⟨3572241,3856178⟩,
  ⟨3572202,3856142⟩,
  ⟨3572162,3856106⟩,
  ⟨3572122,3856071⟩,
  ⟨3572083,3856035⟩,
  ⟨3572043,3856000⟩,
  ⟨3572004,3855964⟩,
  ⟨3571964,3855929⟩,
  ⟨3571924,3855893⟩,
  ⟨3571885,3855858⟩,
  ⟨3571845,3855822⟩,
  ⟨3571805,3855786⟩
]

theorem screenB541500Block13728_13760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13728 screenB541500Boundary13760 screenB541500Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13728 screenB541500Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13760_13792 : List CellEndpoint := [
  ⟨3571766,3855751⟩,
  ⟨3571726,3855715⟩,
  ⟨3571687,3855680⟩,
  ⟨3571647,3855644⟩,
  ⟨3571607,3855609⟩,
  ⟨3571568,3855573⟩,
  ⟨3571528,3855538⟩,
  ⟨3571489,3855502⟩,
  ⟨3571449,3855467⟩,
  ⟨3571409,3855431⟩,
  ⟨3571370,3855395⟩,
  ⟨3571330,3855360⟩,
  ⟨3571291,3855324⟩,
  ⟨3571251,3855289⟩,
  ⟨3571211,3855253⟩,
  ⟨3571172,3855218⟩,
  ⟨3571132,3855182⟩,
  ⟨3571093,3855147⟩,
  ⟨3571053,3855111⟩,
  ⟨3571014,3855076⟩,
  ⟨3570974,3855040⟩,
  ⟨3570934,3855005⟩,
  ⟨3570895,3854969⟩,
  ⟨3570855,3854934⟩,
  ⟨3570816,3854898⟩,
  ⟨3570776,3854863⟩,
  ⟨3570737,3854827⟩,
  ⟨3570697,3854792⟩,
  ⟨3570657,3854756⟩,
  ⟨3570618,3854721⟩,
  ⟨3570578,3854685⟩,
  ⟨3570539,3854650⟩
]

theorem screenB541500Block13760_13792 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13760 screenB541500Boundary13792 screenB541500Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13760 screenB541500Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13792_13824 : List CellEndpoint := [
  ⟨3570499,3854614⟩,
  ⟨3570460,3854579⟩,
  ⟨3570420,3854543⟩,
  ⟨3570381,3854508⟩,
  ⟨3570341,3854472⟩,
  ⟨3570302,3854437⟩,
  ⟨3570262,3854402⟩,
  ⟨3570223,3854366⟩,
  ⟨3570183,3854331⟩,
  ⟨3570144,3854295⟩,
  ⟨3570104,3854260⟩,
  ⟨3570064,3854224⟩,
  ⟨3570025,3854189⟩,
  ⟨3569985,3854153⟩,
  ⟨3569946,3854118⟩,
  ⟨3569906,3854082⟩,
  ⟨3569867,3854047⟩,
  ⟨3569827,3854012⟩,
  ⟨3569788,3853976⟩,
  ⟨3569748,3853941⟩,
  ⟨3569709,3853905⟩,
  ⟨3569669,3853870⟩,
  ⟨3569630,3853834⟩,
  ⟨3569590,3853799⟩,
  ⟨3569551,3853763⟩,
  ⟨3569511,3853728⟩,
  ⟨3569472,3853693⟩,
  ⟨3569432,3853657⟩,
  ⟨3569393,3853622⟩,
  ⟨3569354,3853586⟩,
  ⟨3569314,3853551⟩,
  ⟨3569275,3853516⟩
]

theorem screenB541500Block13792_13824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13792 screenB541500Boundary13824 screenB541500Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13792 screenB541500Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13824_13856 : List CellEndpoint := [
  ⟨3569235,3853480⟩,
  ⟨3569196,3853445⟩,
  ⟨3569156,3853409⟩,
  ⟨3569117,3853374⟩,
  ⟨3569077,3853339⟩,
  ⟨3569038,3853303⟩,
  ⟨3568998,3853268⟩,
  ⟨3568959,3853232⟩,
  ⟨3568919,3853197⟩,
  ⟨3568880,3853162⟩,
  ⟨3568841,3853126⟩,
  ⟨3568801,3853091⟩,
  ⟨3568762,3853055⟩,
  ⟨3568722,3853020⟩,
  ⟨3568683,3852985⟩,
  ⟨3568643,3852949⟩,
  ⟨3568604,3852914⟩,
  ⟨3568564,3852879⟩,
  ⟨3568525,3852843⟩,
  ⟨3568486,3852808⟩,
  ⟨3568446,3852772⟩,
  ⟨3568407,3852737⟩,
  ⟨3568367,3852702⟩,
  ⟨3568328,3852666⟩,
  ⟨3568289,3852631⟩,
  ⟨3568249,3852596⟩,
  ⟨3568210,3852560⟩,
  ⟨3568170,3852525⟩,
  ⟨3568131,3852490⟩,
  ⟨3568092,3852454⟩,
  ⟨3568052,3852419⟩,
  ⟨3568013,3852384⟩
]

theorem screenB541500Block13824_13856 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13824 screenB541500Boundary13856 screenB541500Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13824 screenB541500Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13856_13888 : List CellEndpoint := [
  ⟨3567973,3852348⟩,
  ⟨3567934,3852313⟩,
  ⟨3567895,3852278⟩,
  ⟨3567855,3852242⟩,
  ⟨3567816,3852207⟩,
  ⟨3567776,3852172⟩,
  ⟨3567737,3852136⟩,
  ⟨3567698,3852101⟩,
  ⟨3567658,3852066⟩,
  ⟨3567619,3852030⟩,
  ⟨3567580,3851995⟩,
  ⟨3567540,3851960⟩,
  ⟨3567501,3851924⟩,
  ⟨3567461,3851889⟩,
  ⟨3567422,3851854⟩,
  ⟨3567383,3851819⟩,
  ⟨3567343,3851783⟩,
  ⟨3567304,3851748⟩,
  ⟨3567265,3851713⟩,
  ⟨3567225,3851677⟩,
  ⟨3567186,3851642⟩,
  ⟨3567147,3851607⟩,
  ⟨3567107,3851572⟩,
  ⟨3567068,3851536⟩,
  ⟨3567028,3851501⟩,
  ⟨3566989,3851466⟩,
  ⟨3566950,3851430⟩,
  ⟨3566910,3851395⟩,
  ⟨3566871,3851360⟩,
  ⟨3566832,3851325⟩,
  ⟨3566792,3851289⟩,
  ⟨3566753,3851254⟩
]

theorem screenB541500Block13856_13888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13856 screenB541500Boundary13888 screenB541500Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13856 screenB541500Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13888_13920 : List CellEndpoint := [
  ⟨3566714,3851219⟩,
  ⟨3566674,3851184⟩,
  ⟨3566635,3851148⟩,
  ⟨3566596,3851113⟩,
  ⟨3566557,3851078⟩,
  ⟨3566517,3851042⟩,
  ⟨3566478,3851007⟩,
  ⟨3566439,3850972⟩,
  ⟨3566399,3850937⟩,
  ⟨3566360,3850902⟩,
  ⟨3566321,3850866⟩,
  ⟨3566281,3850831⟩,
  ⟨3566242,3850796⟩,
  ⟨3566203,3850761⟩,
  ⟨3566163,3850725⟩,
  ⟨3566124,3850690⟩,
  ⟨3566085,3850655⟩,
  ⟨3566046,3850620⟩,
  ⟨3566006,3850584⟩,
  ⟨3565967,3850549⟩,
  ⟨3565928,3850514⟩,
  ⟨3565888,3850479⟩,
  ⟨3565849,3850444⟩,
  ⟨3565810,3850408⟩,
  ⟨3565771,3850373⟩,
  ⟨3565731,3850338⟩,
  ⟨3565692,3850303⟩,
  ⟨3565653,3850268⟩,
  ⟨3565614,3850232⟩,
  ⟨3565574,3850197⟩,
  ⟨3565535,3850162⟩,
  ⟨3565496,3850127⟩
]

theorem screenB541500Block13888_13920 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13888 screenB541500Boundary13920 screenB541500Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13888 screenB541500Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13920_13952 : List CellEndpoint := [
  ⟨3565456,3850092⟩,
  ⟨3565417,3850056⟩,
  ⟨3565378,3850021⟩,
  ⟨3565339,3849986⟩,
  ⟨3565299,3849951⟩,
  ⟨3565260,3849916⟩,
  ⟨3565221,3849880⟩,
  ⟨3565182,3849845⟩,
  ⟨3565142,3849810⟩,
  ⟨3565103,3849775⟩,
  ⟨3565064,3849740⟩,
  ⟨3565025,3849705⟩,
  ⟨3564985,3849669⟩,
  ⟨3564946,3849634⟩,
  ⟨3564907,3849599⟩,
  ⟨3564868,3849564⟩,
  ⟨3564829,3849529⟩,
  ⟨3564789,3849494⟩,
  ⟨3564750,3849458⟩,
  ⟨3564711,3849423⟩,
  ⟨3564672,3849388⟩,
  ⟨3564632,3849353⟩,
  ⟨3564593,3849318⟩,
  ⟨3564554,3849283⟩,
  ⟨3564515,3849248⟩,
  ⟨3564476,3849212⟩,
  ⟨3564436,3849177⟩,
  ⟨3564397,3849142⟩,
  ⟨3564358,3849107⟩,
  ⟨3564319,3849072⟩,
  ⟨3564280,3849037⟩,
  ⟨3564240,3849002⟩
]

theorem screenB541500Block13920_13952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13920 screenB541500Boundary13952 screenB541500Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13920 screenB541500Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13952_13984 : List CellEndpoint := [
  ⟨3564201,3848967⟩,
  ⟨3564162,3848931⟩,
  ⟨3564123,3848896⟩,
  ⟨3564084,3848861⟩,
  ⟨3564045,3848826⟩,
  ⟨3564005,3848791⟩,
  ⟨3563966,3848756⟩,
  ⟨3563927,3848721⟩,
  ⟨3563888,3848686⟩,
  ⟨3563849,3848651⟩,
  ⟨3563810,3848616⟩,
  ⟨3563770,3848580⟩,
  ⟨3563731,3848545⟩,
  ⟨3563692,3848510⟩,
  ⟨3563653,3848475⟩,
  ⟨3563614,3848440⟩,
  ⟨3563575,3848405⟩,
  ⟨3563535,3848370⟩,
  ⟨3563496,3848335⟩,
  ⟨3563457,3848300⟩,
  ⟨3563418,3848265⟩,
  ⟨3563379,3848230⟩,
  ⟨3563340,3848195⟩,
  ⟨3563301,3848159⟩,
  ⟨3563261,3848124⟩,
  ⟨3563222,3848089⟩,
  ⟨3563183,3848054⟩,
  ⟨3563144,3848019⟩,
  ⟨3563105,3847984⟩,
  ⟨3563066,3847949⟩,
  ⟨3563027,3847914⟩,
  ⟨3562988,3847879⟩
]

theorem screenB541500Block13952_13984 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13952 screenB541500Boundary13984 screenB541500Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13952 screenB541500Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13984_14016 : List CellEndpoint := [
  ⟨3562948,3847844⟩,
  ⟨3562909,3847809⟩,
  ⟨3562870,3847774⟩,
  ⟨3562831,3847739⟩,
  ⟨3562792,3847704⟩,
  ⟨3562753,3847669⟩,
  ⟨3562714,3847634⟩,
  ⟨3562675,3847599⟩,
  ⟨3562636,3847564⟩,
  ⟨3562597,3847529⟩,
  ⟨3562557,3847494⟩,
  ⟨3562518,3847459⟩,
  ⟨3562479,3847424⟩,
  ⟨3562440,3847389⟩,
  ⟨3562401,3847353⟩,
  ⟨3562362,3847318⟩,
  ⟨3562323,3847283⟩,
  ⟨3562284,3847248⟩,
  ⟨3562245,3847213⟩,
  ⟨3562206,3847178⟩,
  ⟨3562167,3847143⟩,
  ⟨3562128,3847108⟩,
  ⟨3562088,3847073⟩,
  ⟨3562049,3847038⟩,
  ⟨3562010,3847003⟩,
  ⟨3561971,3846968⟩,
  ⟨3561932,3846933⟩,
  ⟨3561893,3846898⟩,
  ⟨3561854,3846863⟩,
  ⟨3561815,3846828⟩,
  ⟨3561776,3846794⟩,
  ⟨3561737,3846759⟩
]

theorem screenB541500Block13984_14016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13984 screenB541500Boundary14016 screenB541500Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 13984 screenB541500Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14016_14048 : List CellEndpoint := [
  ⟨3561698,3846724⟩,
  ⟨3561659,3846689⟩,
  ⟨3561620,3846654⟩,
  ⟨3561581,3846619⟩,
  ⟨3561542,3846584⟩,
  ⟨3561503,3846549⟩,
  ⟨3561464,3846514⟩,
  ⟨3561425,3846479⟩,
  ⟨3561386,3846444⟩,
  ⟨3561347,3846409⟩,
  ⟨3561308,3846374⟩,
  ⟨3561269,3846339⟩,
  ⟨3561230,3846304⟩,
  ⟨3561191,3846269⟩,
  ⟨3561151,3846234⟩,
  ⟨3561112,3846199⟩,
  ⟨3561073,3846164⟩,
  ⟨3561034,3846129⟩,
  ⟨3560995,3846094⟩,
  ⟨3560956,3846059⟩,
  ⟨3560917,3846024⟩,
  ⟨3560878,3845990⟩,
  ⟨3560839,3845955⟩,
  ⟨3560800,3845920⟩,
  ⟨3560761,3845885⟩,
  ⟨3560722,3845850⟩,
  ⟨3560683,3845815⟩,
  ⟨3560644,3845780⟩,
  ⟨3560605,3845745⟩,
  ⟨3560567,3845710⟩,
  ⟨3560528,3845675⟩,
  ⟨3560489,3845640⟩
]

theorem screenB541500Block14016_14048 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14016 screenB541500Boundary14048 screenB541500Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14016 screenB541500Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14048_14080 : List CellEndpoint := [
  ⟨3560450,3845605⟩,
  ⟨3560411,3845571⟩,
  ⟨3560372,3845536⟩,
  ⟨3560333,3845501⟩,
  ⟨3560294,3845466⟩,
  ⟨3560255,3845431⟩,
  ⟨3560216,3845396⟩,
  ⟨3560177,3845361⟩,
  ⟨3560138,3845326⟩,
  ⟨3560099,3845291⟩,
  ⟨3560060,3845256⟩,
  ⟨3560021,3845222⟩,
  ⟨3559982,3845187⟩,
  ⟨3559943,3845152⟩,
  ⟨3559904,3845117⟩,
  ⟨3559865,3845082⟩,
  ⟨3559826,3845047⟩,
  ⟨3559787,3845012⟩,
  ⟨3559748,3844977⟩,
  ⟨3559709,3844943⟩,
  ⟨3559671,3844908⟩,
  ⟨3559632,3844873⟩,
  ⟨3559593,3844838⟩,
  ⟨3559554,3844803⟩,
  ⟨3559515,3844768⟩,
  ⟨3559476,3844733⟩,
  ⟨3559437,3844699⟩,
  ⟨3559398,3844664⟩,
  ⟨3559359,3844629⟩,
  ⟨3559320,3844594⟩,
  ⟨3559281,3844559⟩,
  ⟨3559242,3844524⟩
]

theorem screenB541500Block14048_14080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14048 screenB541500Boundary14080 screenB541500Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14048 screenB541500Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14080_14112 : List CellEndpoint := [
  ⟨3559203,3844490⟩,
  ⟨3559165,3844455⟩,
  ⟨3559126,3844420⟩,
  ⟨3559087,3844385⟩,
  ⟨3559048,3844350⟩,
  ⟨3559009,3844315⟩,
  ⟨3558970,3844281⟩,
  ⟨3558931,3844246⟩,
  ⟨3558892,3844211⟩,
  ⟨3558853,3844176⟩,
  ⟨3558814,3844141⟩,
  ⟨3558776,3844107⟩,
  ⟨3558737,3844072⟩,
  ⟨3558698,3844037⟩,
  ⟨3558659,3844002⟩,
  ⟨3558620,3843967⟩,
  ⟨3558581,3843932⟩,
  ⟨3558542,3843898⟩,
  ⟨3558503,3843863⟩,
  ⟨3558465,3843828⟩,
  ⟨3558426,3843793⟩,
  ⟨3558387,3843758⟩,
  ⟨3558348,3843724⟩,
  ⟨3558309,3843689⟩,
  ⟨3558270,3843654⟩,
  ⟨3558231,3843619⟩,
  ⟨3558193,3843585⟩,
  ⟨3558154,3843550⟩,
  ⟨3558115,3843515⟩,
  ⟨3558076,3843480⟩,
  ⟨3558037,3843445⟩,
  ⟨3557998,3843411⟩
]

theorem screenB541500Block14080_14112 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14080 screenB541500Boundary14112 screenB541500Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14080 screenB541500Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14112_14144 : List CellEndpoint := [
  ⟨3557959,3843376⟩,
  ⟨3557921,3843341⟩,
  ⟨3557882,3843306⟩,
  ⟨3557843,3843272⟩,
  ⟨3557804,3843237⟩,
  ⟨3557765,3843202⟩,
  ⟨3557726,3843167⟩,
  ⟨3557688,3843133⟩,
  ⟨3557649,3843098⟩,
  ⟨3557610,3843063⟩,
  ⟨3557571,3843028⟩,
  ⟨3557532,3842994⟩,
  ⟨3557494,3842959⟩,
  ⟨3557455,3842924⟩,
  ⟨3557416,3842889⟩,
  ⟨3557377,3842855⟩,
  ⟨3557338,3842820⟩,
  ⟨3557299,3842785⟩,
  ⟨3557261,3842751⟩,
  ⟨3557222,3842716⟩,
  ⟨3557183,3842681⟩,
  ⟨3557144,3842646⟩,
  ⟨3557106,3842612⟩,
  ⟨3557067,3842577⟩,
  ⟨3557028,3842542⟩,
  ⟨3556989,3842507⟩,
  ⟨3556950,3842473⟩,
  ⟨3556912,3842438⟩,
  ⟨3556873,3842403⟩,
  ⟨3556834,3842369⟩,
  ⟨3556795,3842334⟩,
  ⟨3556757,3842299⟩
]

theorem screenB541500Block14112_14144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14112 screenB541500Boundary14144 screenB541500Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14112 screenB541500Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14144_14176 : List CellEndpoint := [
  ⟨3556718,3842265⟩,
  ⟨3556679,3842230⟩,
  ⟨3556640,3842195⟩,
  ⟨3556601,3842160⟩,
  ⟨3556563,3842126⟩,
  ⟨3556524,3842091⟩,
  ⟨3556485,3842056⟩,
  ⟨3556446,3842022⟩,
  ⟨3556408,3841987⟩,
  ⟨3556369,3841952⟩,
  ⟨3556330,3841918⟩,
  ⟨3556291,3841883⟩,
  ⟨3556253,3841848⟩,
  ⟨3556214,3841814⟩,
  ⟨3556175,3841779⟩,
  ⟨3556136,3841744⟩,
  ⟨3556098,3841710⟩,
  ⟨3556059,3841675⟩,
  ⟨3556020,3841640⟩,
  ⟨3555981,3841606⟩,
  ⟨3555943,3841571⟩,
  ⟨3555904,3841536⟩,
  ⟨3555865,3841502⟩,
  ⟨3555827,3841467⟩,
  ⟨3555788,3841432⟩,
  ⟨3555749,3841398⟩,
  ⟨3555710,3841363⟩,
  ⟨3555672,3841329⟩,
  ⟨3555633,3841294⟩,
  ⟨3555594,3841259⟩,
  ⟨3555556,3841225⟩,
  ⟨3555517,3841190⟩
]

theorem screenB541500Block14144_14176 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14144 screenB541500Boundary14176 screenB541500Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14144 screenB541500Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14176_14208 : List CellEndpoint := [
  ⟨3555478,3841155⟩,
  ⟨3555439,3841121⟩,
  ⟨3555401,3841086⟩,
  ⟨3555362,3841052⟩,
  ⟨3555323,3841017⟩,
  ⟨3555285,3840982⟩,
  ⟨3555246,3840948⟩,
  ⟨3555207,3840913⟩,
  ⟨3555169,3840878⟩,
  ⟨3555130,3840844⟩,
  ⟨3555091,3840809⟩,
  ⟨3555052,3840775⟩,
  ⟨3555014,3840740⟩,
  ⟨3554975,3840705⟩,
  ⟨3554936,3840671⟩,
  ⟨3554898,3840636⟩,
  ⟨3554859,3840602⟩,
  ⟨3554820,3840567⟩,
  ⟨3554782,3840532⟩,
  ⟨3554743,3840498⟩,
  ⟨3554704,3840463⟩,
  ⟨3554666,3840429⟩,
  ⟨3554627,3840394⟩,
  ⟨3554589,3840360⟩,
  ⟨3554550,3840325⟩,
  ⟨3554511,3840290⟩,
  ⟨3554473,3840256⟩,
  ⟨3554434,3840221⟩,
  ⟨3554395,3840187⟩,
  ⟨3554357,3840152⟩,
  ⟨3554318,3840118⟩,
  ⟨3554279,3840083⟩
]

theorem screenB541500Block14176_14208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14176 screenB541500Boundary14208 screenB541500Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14176 screenB541500Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14208_14240 : List CellEndpoint := [
  ⟨3554241,3840048⟩,
  ⟨3554202,3840014⟩,
  ⟨3554163,3839979⟩,
  ⟨3554125,3839945⟩,
  ⟨3554086,3839910⟩,
  ⟨3554048,3839876⟩,
  ⟨3554009,3839841⟩,
  ⟨3553970,3839807⟩,
  ⟨3553932,3839772⟩,
  ⟨3553893,3839738⟩,
  ⟨3553855,3839703⟩,
  ⟨3553816,3839668⟩,
  ⟨3553777,3839634⟩,
  ⟨3553739,3839599⟩,
  ⟨3553700,3839565⟩,
  ⟨3553662,3839530⟩,
  ⟨3553623,3839496⟩,
  ⟨3553584,3839461⟩,
  ⟨3553546,3839427⟩,
  ⟨3553507,3839392⟩,
  ⟨3553469,3839358⟩,
  ⟨3553430,3839323⟩,
  ⟨3553391,3839289⟩,
  ⟨3553353,3839254⟩,
  ⟨3553314,3839220⟩,
  ⟨3553276,3839185⟩,
  ⟨3553237,3839151⟩,
  ⟨3553198,3839116⟩,
  ⟨3553160,3839082⟩,
  ⟨3553121,3839047⟩,
  ⟨3553083,3839013⟩,
  ⟨3553044,3838978⟩
]

theorem screenB541500Block14208_14240 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14208 screenB541500Boundary14240 screenB541500Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14208 screenB541500Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14240_14272 : List CellEndpoint := [
  ⟨3553006,3838944⟩,
  ⟨3552967,3838909⟩,
  ⟨3552928,3838875⟩,
  ⟨3552890,3838840⟩,
  ⟨3552851,3838806⟩,
  ⟨3552813,3838771⟩,
  ⟨3552774,3838737⟩,
  ⟨3552736,3838702⟩,
  ⟨3552697,3838668⟩,
  ⟨3552659,3838633⟩,
  ⟨3552620,3838599⟩,
  ⟨3552582,3838564⟩,
  ⟨3552543,3838530⟩,
  ⟨3552504,3838496⟩,
  ⟨3552466,3838461⟩,
  ⟨3552427,3838427⟩,
  ⟨3552389,3838392⟩,
  ⟨3552350,3838358⟩,
  ⟨3552312,3838323⟩,
  ⟨3552273,3838289⟩,
  ⟨3552235,3838254⟩,
  ⟨3552196,3838220⟩,
  ⟨3552158,3838185⟩,
  ⟨3552119,3838151⟩,
  ⟨3552081,3838117⟩,
  ⟨3552042,3838082⟩,
  ⟨3552004,3838048⟩,
  ⟨3551965,3838013⟩,
  ⟨3551927,3837979⟩,
  ⟨3551888,3837944⟩,
  ⟨3551850,3837910⟩,
  ⟨3551811,3837876⟩
]

theorem screenB541500Block14240_14272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14240 screenB541500Boundary14272 screenB541500Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14240 screenB541500Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14272_14304 : List CellEndpoint := [
  ⟨3551773,3837841⟩,
  ⟨3551734,3837807⟩,
  ⟨3551696,3837772⟩,
  ⟨3551657,3837738⟩,
  ⟨3551619,3837703⟩,
  ⟨3551580,3837669⟩,
  ⟨3551542,3837635⟩,
  ⟨3551503,3837600⟩,
  ⟨3551465,3837566⟩,
  ⟨3551426,3837531⟩,
  ⟨3551388,3837497⟩,
  ⟨3551349,3837463⟩,
  ⟨3551311,3837428⟩,
  ⟨3551272,3837394⟩,
  ⟨3551234,3837359⟩,
  ⟨3551195,3837325⟩,
  ⟨3551157,3837291⟩,
  ⟨3551118,3837256⟩,
  ⟨3551080,3837222⟩,
  ⟨3551041,3837188⟩,
  ⟨3551003,3837153⟩,
  ⟨3550965,3837119⟩,
  ⟨3550926,3837084⟩,
  ⟨3550888,3837050⟩,
  ⟨3550849,3837016⟩,
  ⟨3550811,3836981⟩,
  ⟨3550772,3836947⟩,
  ⟨3550734,3836913⟩,
  ⟨3550695,3836878⟩,
  ⟨3550657,3836844⟩,
  ⟨3550618,3836809⟩,
  ⟨3550580,3836775⟩
]

theorem screenB541500Block14272_14304 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14272 screenB541500Boundary14304 screenB541500Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14272 screenB541500Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows14304_14336 : List CellEndpoint := [
  ⟨3550542,3836741⟩,
  ⟨3550503,3836706⟩,
  ⟨3550465,3836672⟩,
  ⟨3550426,3836638⟩,
  ⟨3550388,3836603⟩,
  ⟨3550349,3836569⟩,
  ⟨3550311,3836535⟩,
  ⟨3550273,3836500⟩,
  ⟨3550234,3836466⟩,
  ⟨3550196,3836432⟩,
  ⟨3550157,3836397⟩,
  ⟨3550119,3836363⟩,
  ⟨3550081,3836329⟩,
  ⟨3550042,3836294⟩,
  ⟨3550004,3836260⟩,
  ⟨3549965,3836226⟩,
  ⟨3549927,3836191⟩,
  ⟨3549889,3836157⟩,
  ⟨3549850,3836123⟩,
  ⟨3549812,3836088⟩,
  ⟨3549773,3836054⟩,
  ⟨3549735,3836020⟩,
  ⟨3549697,3835986⟩,
  ⟨3549658,3835951⟩,
  ⟨3549620,3835917⟩,
  ⟨3549581,3835883⟩,
  ⟨3549543,3835848⟩,
  ⟨3549505,3835814⟩,
  ⟨3549466,3835780⟩,
  ⟨3549428,3835745⟩,
  ⟨3549390,3835711⟩,
  ⟨3549351,3835677⟩
]

theorem screenB541500Block14304_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14304 screenB541500Boundary14336 screenB541500Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 443000 200 184 2200000 14304 screenB541500Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB541500Rows13312_13376 : List CellEndpoint := screenB541500Rows13312_13344++screenB541500Rows13344_13376
theorem screenB541500Block13312_13376 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary13376 screenB541500Rows13312_13376 :=
  screenB541500Block13312_13344.append screenB541500Block13344_13376

def screenB541500Rows13376_13440 : List CellEndpoint := screenB541500Rows13376_13408++screenB541500Rows13408_13440
theorem screenB541500Block13376_13440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13376 screenB541500Boundary13440 screenB541500Rows13376_13440 :=
  screenB541500Block13376_13408.append screenB541500Block13408_13440

def screenB541500Rows13312_13440 : List CellEndpoint := screenB541500Rows13312_13376++screenB541500Rows13376_13440
theorem screenB541500Block13312_13440 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary13440 screenB541500Rows13312_13440 :=
  screenB541500Block13312_13376.append screenB541500Block13376_13440

def screenB541500Rows13440_13504 : List CellEndpoint := screenB541500Rows13440_13472++screenB541500Rows13472_13504
theorem screenB541500Block13440_13504 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13440 screenB541500Boundary13504 screenB541500Rows13440_13504 :=
  screenB541500Block13440_13472.append screenB541500Block13472_13504

def screenB541500Rows13504_13568 : List CellEndpoint := screenB541500Rows13504_13536++screenB541500Rows13536_13568
theorem screenB541500Block13504_13568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13504 screenB541500Boundary13568 screenB541500Rows13504_13568 :=
  screenB541500Block13504_13536.append screenB541500Block13536_13568

def screenB541500Rows13440_13568 : List CellEndpoint := screenB541500Rows13440_13504++screenB541500Rows13504_13568
theorem screenB541500Block13440_13568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13440 screenB541500Boundary13568 screenB541500Rows13440_13568 :=
  screenB541500Block13440_13504.append screenB541500Block13504_13568

def screenB541500Rows13312_13568 : List CellEndpoint := screenB541500Rows13312_13440++screenB541500Rows13440_13568
theorem screenB541500Block13312_13568 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary13568 screenB541500Rows13312_13568 :=
  screenB541500Block13312_13440.append screenB541500Block13440_13568

def screenB541500Rows13568_13632 : List CellEndpoint := screenB541500Rows13568_13600++screenB541500Rows13600_13632
theorem screenB541500Block13568_13632 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13568 screenB541500Boundary13632 screenB541500Rows13568_13632 :=
  screenB541500Block13568_13600.append screenB541500Block13600_13632

def screenB541500Rows13632_13696 : List CellEndpoint := screenB541500Rows13632_13664++screenB541500Rows13664_13696
theorem screenB541500Block13632_13696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13632 screenB541500Boundary13696 screenB541500Rows13632_13696 :=
  screenB541500Block13632_13664.append screenB541500Block13664_13696

def screenB541500Rows13568_13696 : List CellEndpoint := screenB541500Rows13568_13632++screenB541500Rows13632_13696
theorem screenB541500Block13568_13696 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13568 screenB541500Boundary13696 screenB541500Rows13568_13696 :=
  screenB541500Block13568_13632.append screenB541500Block13632_13696

def screenB541500Rows13696_13760 : List CellEndpoint := screenB541500Rows13696_13728++screenB541500Rows13728_13760
theorem screenB541500Block13696_13760 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13696 screenB541500Boundary13760 screenB541500Rows13696_13760 :=
  screenB541500Block13696_13728.append screenB541500Block13728_13760

def screenB541500Rows13760_13824 : List CellEndpoint := screenB541500Rows13760_13792++screenB541500Rows13792_13824
theorem screenB541500Block13760_13824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13760 screenB541500Boundary13824 screenB541500Rows13760_13824 :=
  screenB541500Block13760_13792.append screenB541500Block13792_13824

def screenB541500Rows13696_13824 : List CellEndpoint := screenB541500Rows13696_13760++screenB541500Rows13760_13824
theorem screenB541500Block13696_13824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13696 screenB541500Boundary13824 screenB541500Rows13696_13824 :=
  screenB541500Block13696_13760.append screenB541500Block13760_13824

def screenB541500Rows13568_13824 : List CellEndpoint := screenB541500Rows13568_13696++screenB541500Rows13696_13824
theorem screenB541500Block13568_13824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13568 screenB541500Boundary13824 screenB541500Rows13568_13824 :=
  screenB541500Block13568_13696.append screenB541500Block13696_13824

def screenB541500Rows13312_13824 : List CellEndpoint := screenB541500Rows13312_13568++screenB541500Rows13568_13824
theorem screenB541500Block13312_13824 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary13824 screenB541500Rows13312_13824 :=
  screenB541500Block13312_13568.append screenB541500Block13568_13824

def screenB541500Rows13824_13888 : List CellEndpoint := screenB541500Rows13824_13856++screenB541500Rows13856_13888
theorem screenB541500Block13824_13888 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13824 screenB541500Boundary13888 screenB541500Rows13824_13888 :=
  screenB541500Block13824_13856.append screenB541500Block13856_13888

def screenB541500Rows13888_13952 : List CellEndpoint := screenB541500Rows13888_13920++screenB541500Rows13920_13952
theorem screenB541500Block13888_13952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13888 screenB541500Boundary13952 screenB541500Rows13888_13952 :=
  screenB541500Block13888_13920.append screenB541500Block13920_13952

def screenB541500Rows13824_13952 : List CellEndpoint := screenB541500Rows13824_13888++screenB541500Rows13888_13952
theorem screenB541500Block13824_13952 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13824 screenB541500Boundary13952 screenB541500Rows13824_13952 :=
  screenB541500Block13824_13888.append screenB541500Block13888_13952

def screenB541500Rows13952_14016 : List CellEndpoint := screenB541500Rows13952_13984++screenB541500Rows13984_14016
theorem screenB541500Block13952_14016 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13952 screenB541500Boundary14016 screenB541500Rows13952_14016 :=
  screenB541500Block13952_13984.append screenB541500Block13984_14016

def screenB541500Rows14016_14080 : List CellEndpoint := screenB541500Rows14016_14048++screenB541500Rows14048_14080
theorem screenB541500Block14016_14080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14016 screenB541500Boundary14080 screenB541500Rows14016_14080 :=
  screenB541500Block14016_14048.append screenB541500Block14048_14080

def screenB541500Rows13952_14080 : List CellEndpoint := screenB541500Rows13952_14016++screenB541500Rows14016_14080
theorem screenB541500Block13952_14080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13952 screenB541500Boundary14080 screenB541500Rows13952_14080 :=
  screenB541500Block13952_14016.append screenB541500Block14016_14080

def screenB541500Rows13824_14080 : List CellEndpoint := screenB541500Rows13824_13952++screenB541500Rows13952_14080
theorem screenB541500Block13824_14080 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13824 screenB541500Boundary14080 screenB541500Rows13824_14080 :=
  screenB541500Block13824_13952.append screenB541500Block13952_14080

def screenB541500Rows14080_14144 : List CellEndpoint := screenB541500Rows14080_14112++screenB541500Rows14112_14144
theorem screenB541500Block14080_14144 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14080 screenB541500Boundary14144 screenB541500Rows14080_14144 :=
  screenB541500Block14080_14112.append screenB541500Block14112_14144

def screenB541500Rows14144_14208 : List CellEndpoint := screenB541500Rows14144_14176++screenB541500Rows14176_14208
theorem screenB541500Block14144_14208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14144 screenB541500Boundary14208 screenB541500Rows14144_14208 :=
  screenB541500Block14144_14176.append screenB541500Block14176_14208

def screenB541500Rows14080_14208 : List CellEndpoint := screenB541500Rows14080_14144++screenB541500Rows14144_14208
theorem screenB541500Block14080_14208 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14080 screenB541500Boundary14208 screenB541500Rows14080_14208 :=
  screenB541500Block14080_14144.append screenB541500Block14144_14208

def screenB541500Rows14208_14272 : List CellEndpoint := screenB541500Rows14208_14240++screenB541500Rows14240_14272
theorem screenB541500Block14208_14272 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14208 screenB541500Boundary14272 screenB541500Rows14208_14272 :=
  screenB541500Block14208_14240.append screenB541500Block14240_14272

def screenB541500Rows14272_14336 : List CellEndpoint := screenB541500Rows14272_14304++screenB541500Rows14304_14336
theorem screenB541500Block14272_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14272 screenB541500Boundary14336 screenB541500Rows14272_14336 :=
  screenB541500Block14272_14304.append screenB541500Block14304_14336

def screenB541500Rows14208_14336 : List CellEndpoint := screenB541500Rows14208_14272++screenB541500Rows14272_14336
theorem screenB541500Block14208_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14208 screenB541500Boundary14336 screenB541500Rows14208_14336 :=
  screenB541500Block14208_14272.append screenB541500Block14272_14336

def screenB541500Rows14080_14336 : List CellEndpoint := screenB541500Rows14080_14208++screenB541500Rows14208_14336
theorem screenB541500Block14080_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary14080 screenB541500Boundary14336 screenB541500Rows14080_14336 :=
  screenB541500Block14080_14208.append screenB541500Block14208_14336

def screenB541500Rows13824_14336 : List CellEndpoint := screenB541500Rows13824_14080++screenB541500Rows14080_14336
theorem screenB541500Block13824_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13824 screenB541500Boundary14336 screenB541500Rows13824_14336 :=
  screenB541500Block13824_14080.append screenB541500Block14080_14336

def screenB541500Rows13312_14336 : List CellEndpoint := screenB541500Rows13312_13824++screenB541500Rows13824_14336
theorem screenB541500Block13312_14336 : GridCertificateBlock screenB541500Parameters screenB541500Boundary13312 screenB541500Boundary14336 screenB541500Rows13312_14336 :=
  screenB541500Block13312_13824.append screenB541500Block13824_14336

end V8.RealModel.ScreenGrid
