import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows11264_11296 : List CellEndpoint := [
  ⟨3698909,3971226⟩,
  ⟨3698863,3971184⟩,
  ⟨3698817,3971142⟩,
  ⟨3698771,3971099⟩,
  ⟨3698725,3971057⟩,
  ⟨3698679,3971015⟩,
  ⟨3698633,3970973⟩,
  ⟨3698587,3970930⟩,
  ⟨3698541,3970888⟩,
  ⟨3698495,3970846⟩,
  ⟨3698449,3970803⟩,
  ⟨3698403,3970761⟩,
  ⟨3698357,3970719⟩,
  ⟨3698311,3970677⟩,
  ⟨3698265,3970634⟩,
  ⟨3698219,3970592⟩,
  ⟨3698173,3970550⟩,
  ⟨3698127,3970508⟩,
  ⟨3698081,3970466⟩,
  ⟨3698035,3970423⟩,
  ⟨3697989,3970381⟩,
  ⟨3697943,3970339⟩,
  ⟨3697897,3970297⟩,
  ⟨3697851,3970254⟩,
  ⟨3697805,3970212⟩,
  ⟨3697759,3970170⟩,
  ⟨3697713,3970128⟩,
  ⟨3697667,3970086⟩,
  ⟨3697621,3970043⟩,
  ⟨3697575,3970001⟩,
  ⟨3697529,3969959⟩,
  ⟨3697483,3969917⟩
]

theorem screenB585100Block11264_11296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary11296 screenB585100Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11264 screenB585100Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11296_11328 : List CellEndpoint := [
  ⟨3697437,3969875⟩,
  ⟨3697391,3969832⟩,
  ⟨3697345,3969790⟩,
  ⟨3697299,3969748⟩,
  ⟨3697253,3969706⟩,
  ⟨3697207,3969664⟩,
  ⟨3697162,3969622⟩,
  ⟨3697116,3969579⟩,
  ⟨3697070,3969537⟩,
  ⟨3697024,3969495⟩,
  ⟨3696978,3969453⟩,
  ⟨3696932,3969411⟩,
  ⟨3696886,3969369⟩,
  ⟨3696840,3969326⟩,
  ⟨3696794,3969284⟩,
  ⟨3696748,3969242⟩,
  ⟨3696703,3969200⟩,
  ⟨3696657,3969158⟩,
  ⟨3696611,3969116⟩,
  ⟨3696565,3969074⟩,
  ⟨3696519,3969032⟩,
  ⟨3696473,3968989⟩,
  ⟨3696427,3968947⟩,
  ⟨3696381,3968905⟩,
  ⟨3696336,3968863⟩,
  ⟨3696290,3968821⟩,
  ⟨3696244,3968779⟩,
  ⟨3696198,3968737⟩,
  ⟨3696152,3968695⟩,
  ⟨3696106,3968653⟩,
  ⟨3696060,3968610⟩,
  ⟨3696015,3968568⟩
]

theorem screenB585100Block11296_11328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11296 screenB585100Boundary11328 screenB585100Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11296 screenB585100Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11328_11360 : List CellEndpoint := [
  ⟨3695969,3968526⟩,
  ⟨3695923,3968484⟩,
  ⟨3695877,3968442⟩,
  ⟨3695831,3968400⟩,
  ⟨3695785,3968358⟩,
  ⟨3695740,3968316⟩,
  ⟨3695694,3968274⟩,
  ⟨3695648,3968232⟩,
  ⟨3695602,3968190⟩,
  ⟨3695556,3968148⟩,
  ⟨3695511,3968106⟩,
  ⟨3695465,3968064⟩,
  ⟨3695419,3968022⟩,
  ⟨3695373,3967980⟩,
  ⟨3695327,3967937⟩,
  ⟨3695282,3967895⟩,
  ⟨3695236,3967853⟩,
  ⟨3695190,3967811⟩,
  ⟨3695144,3967769⟩,
  ⟨3695099,3967727⟩,
  ⟨3695053,3967685⟩,
  ⟨3695007,3967643⟩,
  ⟨3694961,3967601⟩,
  ⟨3694915,3967559⟩,
  ⟨3694870,3967517⟩,
  ⟨3694824,3967475⟩,
  ⟨3694778,3967433⟩,
  ⟨3694732,3967391⟩,
  ⟨3694687,3967349⟩,
  ⟨3694641,3967307⟩,
  ⟨3694595,3967265⟩,
  ⟨3694550,3967223⟩
]

theorem screenB585100Block11328_11360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11328 screenB585100Boundary11360 screenB585100Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11328 screenB585100Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11360_11392 : List CellEndpoint := [
  ⟨3694504,3967181⟩,
  ⟨3694458,3967139⟩,
  ⟨3694412,3967097⟩,
  ⟨3694367,3967056⟩,
  ⟨3694321,3967014⟩,
  ⟨3694275,3966972⟩,
  ⟨3694230,3966930⟩,
  ⟨3694184,3966888⟩,
  ⟨3694138,3966846⟩,
  ⟨3694092,3966804⟩,
  ⟨3694047,3966762⟩,
  ⟨3694001,3966720⟩,
  ⟨3693955,3966678⟩,
  ⟨3693910,3966636⟩,
  ⟨3693864,3966594⟩,
  ⟨3693818,3966552⟩,
  ⟨3693773,3966510⟩,
  ⟨3693727,3966468⟩,
  ⟨3693681,3966426⟩,
  ⟨3693636,3966384⟩,
  ⟨3693590,3966343⟩,
  ⟨3693544,3966301⟩,
  ⟨3693499,3966259⟩,
  ⟨3693453,3966217⟩,
  ⟨3693407,3966175⟩,
  ⟨3693362,3966133⟩,
  ⟨3693316,3966091⟩,
  ⟨3693270,3966049⟩,
  ⟨3693225,3966007⟩,
  ⟨3693179,3965966⟩,
  ⟨3693134,3965924⟩,
  ⟨3693088,3965882⟩
]

theorem screenB585100Block11360_11392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11360 screenB585100Boundary11392 screenB585100Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11360 screenB585100Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11392_11424 : List CellEndpoint := [
  ⟨3693042,3965840⟩,
  ⟨3692997,3965798⟩,
  ⟨3692951,3965756⟩,
  ⟨3692905,3965714⟩,
  ⟨3692860,3965672⟩,
  ⟨3692814,3965631⟩,
  ⟨3692769,3965589⟩,
  ⟨3692723,3965547⟩,
  ⟨3692677,3965505⟩,
  ⟨3692632,3965463⟩,
  ⟨3692586,3965421⟩,
  ⟨3692541,3965380⟩,
  ⟨3692495,3965338⟩,
  ⟨3692450,3965296⟩,
  ⟨3692404,3965254⟩,
  ⟨3692358,3965212⟩,
  ⟨3692313,3965170⟩,
  ⟨3692267,3965129⟩,
  ⟨3692222,3965087⟩,
  ⟨3692176,3965045⟩,
  ⟨3692131,3965003⟩,
  ⟨3692085,3964961⟩,
  ⟨3692039,3964920⟩,
  ⟨3691994,3964878⟩,
  ⟨3691948,3964836⟩,
  ⟨3691903,3964794⟩,
  ⟨3691857,3964752⟩,
  ⟨3691812,3964711⟩,
  ⟨3691766,3964669⟩,
  ⟨3691721,3964627⟩,
  ⟨3691675,3964585⟩,
  ⟨3691630,3964544⟩
]

theorem screenB585100Block11392_11424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11392 screenB585100Boundary11424 screenB585100Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11392 screenB585100Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11424_11456 : List CellEndpoint := [
  ⟨3691584,3964502⟩,
  ⟨3691539,3964460⟩,
  ⟨3691493,3964418⟩,
  ⟨3691448,3964376⟩,
  ⟨3691402,3964335⟩,
  ⟨3691356,3964293⟩,
  ⟨3691311,3964251⟩,
  ⟨3691265,3964209⟩,
  ⟨3691220,3964168⟩,
  ⟨3691174,3964126⟩,
  ⟨3691129,3964084⟩,
  ⟨3691084,3964043⟩,
  ⟨3691038,3964001⟩,
  ⟨3690993,3963959⟩,
  ⟨3690947,3963917⟩,
  ⟨3690902,3963876⟩,
  ⟨3690856,3963834⟩,
  ⟨3690811,3963792⟩,
  ⟨3690765,3963751⟩,
  ⟨3690720,3963709⟩,
  ⟨3690674,3963667⟩,
  ⟨3690629,3963625⟩,
  ⟨3690583,3963584⟩,
  ⟨3690538,3963542⟩,
  ⟨3690492,3963500⟩,
  ⟨3690447,3963459⟩,
  ⟨3690402,3963417⟩,
  ⟨3690356,3963375⟩,
  ⟨3690311,3963334⟩,
  ⟨3690265,3963292⟩,
  ⟨3690220,3963250⟩,
  ⟨3690174,3963209⟩
]

theorem screenB585100Block11424_11456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11424 screenB585100Boundary11456 screenB585100Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11424 screenB585100Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11456_11488 : List CellEndpoint := [
  ⟨3690129,3963167⟩,
  ⟨3690083,3963125⟩,
  ⟨3690038,3963084⟩,
  ⟨3689993,3963042⟩,
  ⟨3689947,3963000⟩,
  ⟨3689902,3962959⟩,
  ⟨3689856,3962917⟩,
  ⟨3689811,3962875⟩,
  ⟨3689766,3962834⟩,
  ⟨3689720,3962792⟩,
  ⟨3689675,3962750⟩,
  ⟨3689629,3962709⟩,
  ⟨3689584,3962667⟩,
  ⟨3689539,3962626⟩,
  ⟨3689493,3962584⟩,
  ⟨3689448,3962542⟩,
  ⟨3689403,3962501⟩,
  ⟨3689357,3962459⟩,
  ⟨3689312,3962418⟩,
  ⟨3689266,3962376⟩,
  ⟨3689221,3962334⟩,
  ⟨3689176,3962293⟩,
  ⟨3689130,3962251⟩,
  ⟨3689085,3962210⟩,
  ⟨3689040,3962168⟩,
  ⟨3688994,3962126⟩,
  ⟨3688949,3962085⟩,
  ⟨3688904,3962043⟩,
  ⟨3688858,3962002⟩,
  ⟨3688813,3961960⟩,
  ⟨3688768,3961919⟩,
  ⟨3688722,3961877⟩
]

theorem screenB585100Block11456_11488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11456 screenB585100Boundary11488 screenB585100Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11456 screenB585100Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11488_11520 : List CellEndpoint := [
  ⟨3688677,3961835⟩,
  ⟨3688632,3961794⟩,
  ⟨3688586,3961752⟩,
  ⟨3688541,3961711⟩,
  ⟨3688496,3961669⟩,
  ⟨3688450,3961628⟩,
  ⟨3688405,3961586⟩,
  ⟨3688360,3961545⟩,
  ⟨3688315,3961503⟩,
  ⟨3688269,3961462⟩,
  ⟨3688224,3961420⟩,
  ⟨3688179,3961378⟩,
  ⟨3688133,3961337⟩,
  ⟨3688088,3961295⟩,
  ⟨3688043,3961254⟩,
  ⟨3687998,3961212⟩,
  ⟨3687952,3961171⟩,
  ⟨3687907,3961129⟩,
  ⟨3687862,3961088⟩,
  ⟨3687817,3961046⟩,
  ⟨3687771,3961005⟩,
  ⟨3687726,3960963⟩,
  ⟨3687681,3960922⟩,
  ⟨3687636,3960880⟩,
  ⟨3687590,3960839⟩,
  ⟨3687545,3960797⟩,
  ⟨3687500,3960756⟩,
  ⟨3687455,3960715⟩,
  ⟨3687409,3960673⟩,
  ⟨3687364,3960632⟩,
  ⟨3687319,3960590⟩,
  ⟨3687274,3960549⟩
]

theorem screenB585100Block11488_11520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11488 screenB585100Boundary11520 screenB585100Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11488 screenB585100Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11520_11552 : List CellEndpoint := [
  ⟨3687229,3960507⟩,
  ⟨3687183,3960466⟩,
  ⟨3687138,3960424⟩,
  ⟨3687093,3960383⟩,
  ⟨3687048,3960341⟩,
  ⟨3687002,3960300⟩,
  ⟨3686957,3960259⟩,
  ⟨3686912,3960217⟩,
  ⟨3686867,3960176⟩,
  ⟨3686822,3960134⟩,
  ⟨3686777,3960093⟩,
  ⟨3686731,3960051⟩,
  ⟨3686686,3960010⟩,
  ⟨3686641,3959969⟩,
  ⟨3686596,3959927⟩,
  ⟨3686551,3959886⟩,
  ⟨3686505,3959844⟩,
  ⟨3686460,3959803⟩,
  ⟨3686415,3959762⟩,
  ⟨3686370,3959720⟩,
  ⟨3686325,3959679⟩,
  ⟨3686280,3959637⟩,
  ⟨3686235,3959596⟩,
  ⟨3686189,3959555⟩,
  ⟨3686144,3959513⟩,
  ⟨3686099,3959472⟩,
  ⟨3686054,3959430⟩,
  ⟨3686009,3959389⟩,
  ⟨3685964,3959348⟩,
  ⟨3685919,3959306⟩,
  ⟨3685873,3959265⟩,
  ⟨3685828,3959224⟩
]

theorem screenB585100Block11520_11552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11520 screenB585100Boundary11552 screenB585100Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11520 screenB585100Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11552_11584 : List CellEndpoint := [
  ⟨3685783,3959182⟩,
  ⟨3685738,3959141⟩,
  ⟨3685693,3959100⟩,
  ⟨3685648,3959058⟩,
  ⟨3685603,3959017⟩,
  ⟨3685558,3958976⟩,
  ⟨3685513,3958934⟩,
  ⟨3685467,3958893⟩,
  ⟨3685422,3958852⟩,
  ⟨3685377,3958810⟩,
  ⟨3685332,3958769⟩,
  ⟨3685287,3958728⟩,
  ⟨3685242,3958686⟩,
  ⟨3685197,3958645⟩,
  ⟨3685152,3958604⟩,
  ⟨3685107,3958562⟩,
  ⟨3685062,3958521⟩,
  ⟨3685017,3958480⟩,
  ⟨3684972,3958438⟩,
  ⟨3684927,3958397⟩,
  ⟨3684882,3958356⟩,
  ⟨3684836,3958315⟩,
  ⟨3684791,3958273⟩,
  ⟨3684746,3958232⟩,
  ⟨3684701,3958191⟩,
  ⟨3684656,3958150⟩,
  ⟨3684611,3958108⟩,
  ⟨3684566,3958067⟩,
  ⟨3684521,3958026⟩,
  ⟨3684476,3957984⟩,
  ⟨3684431,3957943⟩,
  ⟨3684386,3957902⟩
]

theorem screenB585100Block11552_11584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11552 screenB585100Boundary11584 screenB585100Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11552 screenB585100Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11584_11616 : List CellEndpoint := [
  ⟨3684341,3957861⟩,
  ⟨3684296,3957819⟩,
  ⟨3684251,3957778⟩,
  ⟨3684206,3957737⟩,
  ⟨3684161,3957696⟩,
  ⟨3684116,3957654⟩,
  ⟨3684071,3957613⟩,
  ⟨3684026,3957572⟩,
  ⟨3683981,3957531⟩,
  ⟨3683936,3957490⟩,
  ⟨3683891,3957448⟩,
  ⟨3683846,3957407⟩,
  ⟨3683801,3957366⟩,
  ⟨3683756,3957325⟩,
  ⟨3683711,3957283⟩,
  ⟨3683666,3957242⟩,
  ⟨3683621,3957201⟩,
  ⟨3683576,3957160⟩,
  ⟨3683531,3957119⟩,
  ⟨3683486,3957077⟩,
  ⟨3683441,3957036⟩,
  ⟨3683396,3956995⟩,
  ⟨3683351,3956954⟩,
  ⟨3683307,3956913⟩,
  ⟨3683262,3956872⟩,
  ⟨3683217,3956830⟩,
  ⟨3683172,3956789⟩,
  ⟨3683127,3956748⟩,
  ⟨3683082,3956707⟩,
  ⟨3683037,3956666⟩,
  ⟨3682992,3956625⟩,
  ⟨3682947,3956583⟩
]

theorem screenB585100Block11584_11616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11584 screenB585100Boundary11616 screenB585100Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11584 screenB585100Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11616_11648 : List CellEndpoint := [
  ⟨3682902,3956542⟩,
  ⟨3682857,3956501⟩,
  ⟨3682812,3956460⟩,
  ⟨3682767,3956419⟩,
  ⟨3682723,3956378⟩,
  ⟨3682678,3956337⟩,
  ⟨3682633,3956295⟩,
  ⟨3682588,3956254⟩,
  ⟨3682543,3956213⟩,
  ⟨3682498,3956172⟩,
  ⟨3682453,3956131⟩,
  ⟨3682408,3956090⟩,
  ⟨3682363,3956049⟩,
  ⟨3682319,3956008⟩,
  ⟨3682274,3955967⟩,
  ⟨3682229,3955925⟩,
  ⟨3682184,3955884⟩,
  ⟨3682139,3955843⟩,
  ⟨3682094,3955802⟩,
  ⟨3682049,3955761⟩,
  ⟨3682004,3955720⟩,
  ⟨3681960,3955679⟩,
  ⟨3681915,3955638⟩,
  ⟨3681870,3955597⟩,
  ⟨3681825,3955556⟩,
  ⟨3681780,3955515⟩,
  ⟨3681735,3955473⟩,
  ⟨3681691,3955432⟩,
  ⟨3681646,3955391⟩,
  ⟨3681601,3955350⟩,
  ⟨3681556,3955309⟩,
  ⟨3681511,3955268⟩
]

theorem screenB585100Block11616_11648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11616 screenB585100Boundary11648 screenB585100Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11616 screenB585100Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11648_11680 : List CellEndpoint := [
  ⟨3681466,3955227⟩,
  ⟨3681422,3955186⟩,
  ⟨3681377,3955145⟩,
  ⟨3681332,3955104⟩,
  ⟨3681287,3955063⟩,
  ⟨3681242,3955022⟩,
  ⟨3681198,3954981⟩,
  ⟨3681153,3954940⟩,
  ⟨3681108,3954899⟩,
  ⟨3681063,3954858⟩,
  ⟨3681018,3954817⟩,
  ⟨3680974,3954776⟩,
  ⟨3680929,3954735⟩,
  ⟨3680884,3954694⟩,
  ⟨3680839,3954653⟩,
  ⟨3680794,3954612⟩,
  ⟨3680750,3954571⟩,
  ⟨3680705,3954530⟩,
  ⟨3680660,3954489⟩,
  ⟨3680615,3954448⟩,
  ⟨3680571,3954407⟩,
  ⟨3680526,3954366⟩,
  ⟨3680481,3954325⟩,
  ⟨3680436,3954284⟩,
  ⟨3680392,3954243⟩,
  ⟨3680347,3954202⟩,
  ⟨3680302,3954161⟩,
  ⟨3680257,3954120⟩,
  ⟨3680213,3954079⟩,
  ⟨3680168,3954038⟩,
  ⟨3680123,3953997⟩,
  ⟨3680078,3953956⟩
]

theorem screenB585100Block11648_11680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11648 screenB585100Boundary11680 screenB585100Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11648 screenB585100Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11680_11712 : List CellEndpoint := [
  ⟨3680034,3953915⟩,
  ⟨3679989,3953874⟩,
  ⟨3679944,3953833⟩,
  ⟨3679900,3953792⟩,
  ⟨3679855,3953751⟩,
  ⟨3679810,3953710⟩,
  ⟨3679765,3953670⟩,
  ⟨3679721,3953629⟩,
  ⟨3679676,3953588⟩,
  ⟨3679631,3953547⟩,
  ⟨3679587,3953506⟩,
  ⟨3679542,3953465⟩,
  ⟨3679497,3953424⟩,
  ⟨3679453,3953383⟩,
  ⟨3679408,3953342⟩,
  ⟨3679363,3953301⟩,
  ⟨3679319,3953260⟩,
  ⟨3679274,3953220⟩,
  ⟨3679229,3953179⟩,
  ⟨3679185,3953138⟩,
  ⟨3679140,3953097⟩,
  ⟨3679095,3953056⟩,
  ⟨3679051,3953015⟩,
  ⟨3679006,3952974⟩,
  ⟨3678961,3952933⟩,
  ⟨3678917,3952892⟩,
  ⟨3678872,3952852⟩,
  ⟨3678827,3952811⟩,
  ⟨3678783,3952770⟩,
  ⟨3678738,3952729⟩,
  ⟨3678693,3952688⟩,
  ⟨3678649,3952647⟩
]

theorem screenB585100Block11680_11712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11680 screenB585100Boundary11712 screenB585100Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11680 screenB585100Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11712_11744 : List CellEndpoint := [
  ⟨3678604,3952606⟩,
  ⟨3678560,3952566⟩,
  ⟨3678515,3952525⟩,
  ⟨3678470,3952484⟩,
  ⟨3678426,3952443⟩,
  ⟨3678381,3952402⟩,
  ⟨3678337,3952361⟩,
  ⟨3678292,3952321⟩,
  ⟨3678247,3952280⟩,
  ⟨3678203,3952239⟩,
  ⟨3678158,3952198⟩,
  ⟨3678114,3952157⟩,
  ⟨3678069,3952116⟩,
  ⟨3678024,3952076⟩,
  ⟨3677980,3952035⟩,
  ⟨3677935,3951994⟩,
  ⟨3677891,3951953⟩,
  ⟨3677846,3951912⟩,
  ⟨3677802,3951872⟩,
  ⟨3677757,3951831⟩,
  ⟨3677712,3951790⟩,
  ⟨3677668,3951749⟩,
  ⟨3677623,3951709⟩,
  ⟨3677579,3951668⟩,
  ⟨3677534,3951627⟩,
  ⟨3677490,3951586⟩,
  ⟨3677445,3951545⟩,
  ⟨3677401,3951505⟩,
  ⟨3677356,3951464⟩,
  ⟨3677311,3951423⟩,
  ⟨3677267,3951382⟩,
  ⟨3677222,3951342⟩
]

theorem screenB585100Block11712_11744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11712 screenB585100Boundary11744 screenB585100Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11712 screenB585100Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11744_11776 : List CellEndpoint := [
  ⟨3677178,3951301⟩,
  ⟨3677133,3951260⟩,
  ⟨3677089,3951219⟩,
  ⟨3677044,3951179⟩,
  ⟨3677000,3951138⟩,
  ⟨3676955,3951097⟩,
  ⟨3676911,3951056⟩,
  ⟨3676866,3951016⟩,
  ⟨3676822,3950975⟩,
  ⟨3676777,3950934⟩,
  ⟨3676733,3950894⟩,
  ⟨3676688,3950853⟩,
  ⟨3676644,3950812⟩,
  ⟨3676599,3950771⟩,
  ⟨3676555,3950731⟩,
  ⟨3676510,3950690⟩,
  ⟨3676466,3950649⟩,
  ⟨3676421,3950609⟩,
  ⟨3676377,3950568⟩,
  ⟨3676333,3950527⟩,
  ⟨3676288,3950486⟩,
  ⟨3676244,3950446⟩,
  ⟨3676199,3950405⟩,
  ⟨3676155,3950364⟩,
  ⟨3676110,3950324⟩,
  ⟨3676066,3950283⟩,
  ⟨3676021,3950242⟩,
  ⟨3675977,3950202⟩,
  ⟨3675932,3950161⟩,
  ⟨3675888,3950120⟩,
  ⟨3675844,3950080⟩,
  ⟨3675799,3950039⟩
]

theorem screenB585100Block11744_11776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11744 screenB585100Boundary11776 screenB585100Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11744 screenB585100Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11776_11808 : List CellEndpoint := [
  ⟨3675755,3949998⟩,
  ⟨3675710,3949958⟩,
  ⟨3675666,3949917⟩,
  ⟨3675621,3949877⟩,
  ⟨3675577,3949836⟩,
  ⟨3675533,3949795⟩,
  ⟨3675488,3949755⟩,
  ⟨3675444,3949714⟩,
  ⟨3675399,3949673⟩,
  ⟨3675355,3949633⟩,
  ⟨3675311,3949592⟩,
  ⟨3675266,3949551⟩,
  ⟨3675222,3949511⟩,
  ⟨3675177,3949470⟩,
  ⟨3675133,3949430⟩,
  ⟨3675089,3949389⟩,
  ⟨3675044,3949348⟩,
  ⟨3675000,3949308⟩,
  ⟨3674955,3949267⟩,
  ⟨3674911,3949227⟩,
  ⟨3674867,3949186⟩,
  ⟨3674822,3949145⟩,
  ⟨3674778,3949105⟩,
  ⟨3674734,3949064⟩,
  ⟨3674689,3949024⟩,
  ⟨3674645,3948983⟩,
  ⟨3674600,3948943⟩,
  ⟨3674556,3948902⟩,
  ⟨3674512,3948861⟩,
  ⟨3674467,3948821⟩,
  ⟨3674423,3948780⟩,
  ⟨3674379,3948740⟩
]

theorem screenB585100Block11776_11808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11776 screenB585100Boundary11808 screenB585100Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11776 screenB585100Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11808_11840 : List CellEndpoint := [
  ⟨3674334,3948699⟩,
  ⟨3674290,3948659⟩,
  ⟨3674246,3948618⟩,
  ⟨3674201,3948578⟩,
  ⟨3674157,3948537⟩,
  ⟨3674113,3948496⟩,
  ⟨3674068,3948456⟩,
  ⟨3674024,3948415⟩,
  ⟨3673980,3948375⟩,
  ⟨3673935,3948334⟩,
  ⟨3673891,3948294⟩,
  ⟨3673847,3948253⟩,
  ⟨3673803,3948213⟩,
  ⟨3673758,3948172⟩,
  ⟨3673714,3948132⟩,
  ⟨3673670,3948091⟩,
  ⟨3673625,3948051⟩,
  ⟨3673581,3948010⟩,
  ⟨3673537,3947970⟩,
  ⟨3673493,3947929⟩,
  ⟨3673448,3947889⟩,
  ⟨3673404,3947848⟩,
  ⟨3673360,3947808⟩,
  ⟨3673316,3947767⟩,
  ⟨3673271,3947727⟩,
  ⟨3673227,3947686⟩,
  ⟨3673183,3947646⟩,
  ⟨3673138,3947605⟩,
  ⟨3673094,3947565⟩,
  ⟨3673050,3947524⟩,
  ⟨3673006,3947484⟩,
  ⟨3672962,3947444⟩
]

theorem screenB585100Block11808_11840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11808 screenB585100Boundary11840 screenB585100Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11808 screenB585100Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11840_11872 : List CellEndpoint := [
  ⟨3672917,3947403⟩,
  ⟨3672873,3947363⟩,
  ⟨3672829,3947322⟩,
  ⟨3672785,3947282⟩,
  ⟨3672740,3947241⟩,
  ⟨3672696,3947201⟩,
  ⟨3672652,3947160⟩,
  ⟨3672608,3947120⟩,
  ⟨3672564,3947080⟩,
  ⟨3672519,3947039⟩,
  ⟨3672475,3946999⟩,
  ⟨3672431,3946958⟩,
  ⟨3672387,3946918⟩,
  ⟨3672343,3946877⟩,
  ⟨3672298,3946837⟩,
  ⟨3672254,3946797⟩,
  ⟨3672210,3946756⟩,
  ⟨3672166,3946716⟩,
  ⟨3672122,3946675⟩,
  ⟨3672077,3946635⟩,
  ⟨3672033,3946595⟩,
  ⟨3671989,3946554⟩,
  ⟨3671945,3946514⟩,
  ⟨3671901,3946473⟩,
  ⟨3671857,3946433⟩,
  ⟨3671812,3946393⟩,
  ⟨3671768,3946352⟩,
  ⟨3671724,3946312⟩,
  ⟨3671680,3946272⟩,
  ⟨3671636,3946231⟩,
  ⟨3671592,3946191⟩,
  ⟨3671548,3946150⟩
]

theorem screenB585100Block11840_11872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11840 screenB585100Boundary11872 screenB585100Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11840 screenB585100Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11872_11904 : List CellEndpoint := [
  ⟨3671503,3946110⟩,
  ⟨3671459,3946070⟩,
  ⟨3671415,3946029⟩,
  ⟨3671371,3945989⟩,
  ⟨3671327,3945949⟩,
  ⟨3671283,3945908⟩,
  ⟨3671239,3945868⟩,
  ⟨3671194,3945828⟩,
  ⟨3671150,3945787⟩,
  ⟨3671106,3945747⟩,
  ⟨3671062,3945707⟩,
  ⟨3671018,3945666⟩,
  ⟨3670974,3945626⟩,
  ⟨3670930,3945586⟩,
  ⟨3670886,3945545⟩,
  ⟨3670842,3945505⟩,
  ⟨3670797,3945465⟩,
  ⟨3670753,3945424⟩,
  ⟨3670709,3945384⟩,
  ⟨3670665,3945344⟩,
  ⟨3670621,3945304⟩,
  ⟨3670577,3945263⟩,
  ⟨3670533,3945223⟩,
  ⟨3670489,3945183⟩,
  ⟨3670445,3945142⟩,
  ⟨3670401,3945102⟩,
  ⟨3670357,3945062⟩,
  ⟨3670313,3945022⟩,
  ⟨3670269,3944981⟩,
  ⟨3670224,3944941⟩,
  ⟨3670180,3944901⟩,
  ⟨3670136,3944860⟩
]

theorem screenB585100Block11872_11904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11872 screenB585100Boundary11904 screenB585100Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11872 screenB585100Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11904_11936 : List CellEndpoint := [
  ⟨3670092,3944820⟩,
  ⟨3670048,3944780⟩,
  ⟨3670004,3944740⟩,
  ⟨3669960,3944699⟩,
  ⟨3669916,3944659⟩,
  ⟨3669872,3944619⟩,
  ⟨3669828,3944579⟩,
  ⟨3669784,3944538⟩,
  ⟨3669740,3944498⟩,
  ⟨3669696,3944458⟩,
  ⟨3669652,3944418⟩,
  ⟨3669608,3944378⟩,
  ⟨3669564,3944337⟩,
  ⟨3669520,3944297⟩,
  ⟨3669476,3944257⟩,
  ⟨3669432,3944217⟩,
  ⟨3669388,3944176⟩,
  ⟨3669344,3944136⟩,
  ⟨3669300,3944096⟩,
  ⟨3669256,3944056⟩,
  ⟨3669212,3944016⟩,
  ⟨3669168,3943975⟩,
  ⟨3669124,3943935⟩,
  ⟨3669080,3943895⟩,
  ⟨3669036,3943855⟩,
  ⟨3668992,3943815⟩,
  ⟨3668948,3943774⟩,
  ⟨3668904,3943734⟩,
  ⟨3668860,3943694⟩,
  ⟨3668816,3943654⟩,
  ⟨3668772,3943614⟩,
  ⟨3668728,3943574⟩
]

theorem screenB585100Block11904_11936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11904 screenB585100Boundary11936 screenB585100Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11904 screenB585100Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11936_11968 : List CellEndpoint := [
  ⟨3668684,3943533⟩,
  ⟨3668640,3943493⟩,
  ⟨3668596,3943453⟩,
  ⟨3668552,3943413⟩,
  ⟨3668508,3943373⟩,
  ⟨3668465,3943333⟩,
  ⟨3668421,3943292⟩,
  ⟨3668377,3943252⟩,
  ⟨3668333,3943212⟩,
  ⟨3668289,3943172⟩,
  ⟨3668245,3943132⟩,
  ⟨3668201,3943092⟩,
  ⟨3668157,3943052⟩,
  ⟨3668113,3943011⟩,
  ⟨3668069,3942971⟩,
  ⟨3668025,3942931⟩,
  ⟨3667981,3942891⟩,
  ⟨3667938,3942851⟩,
  ⟨3667894,3942811⟩,
  ⟨3667850,3942771⟩,
  ⟨3667806,3942731⟩,
  ⟨3667762,3942691⟩,
  ⟨3667718,3942650⟩,
  ⟨3667674,3942610⟩,
  ⟨3667630,3942570⟩,
  ⟨3667586,3942530⟩,
  ⟨3667543,3942490⟩,
  ⟨3667499,3942450⟩,
  ⟨3667455,3942410⟩,
  ⟨3667411,3942370⟩,
  ⟨3667367,3942330⟩,
  ⟨3667323,3942290⟩
]

theorem screenB585100Block11936_11968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11936 screenB585100Boundary11968 screenB585100Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11936 screenB585100Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11968_12000 : List CellEndpoint := [
  ⟨3667279,3942250⟩,
  ⟨3667235,3942210⟩,
  ⟨3667192,3942170⟩,
  ⟨3667148,3942129⟩,
  ⟨3667104,3942089⟩,
  ⟨3667060,3942049⟩,
  ⟨3667016,3942009⟩,
  ⟨3666972,3941969⟩,
  ⟨3666929,3941929⟩,
  ⟨3666885,3941889⟩,
  ⟨3666841,3941849⟩,
  ⟨3666797,3941809⟩,
  ⟨3666753,3941769⟩,
  ⟨3666709,3941729⟩,
  ⟨3666666,3941689⟩,
  ⟨3666622,3941649⟩,
  ⟨3666578,3941609⟩,
  ⟨3666534,3941569⟩,
  ⟨3666490,3941529⟩,
  ⟨3666447,3941489⟩,
  ⟨3666403,3941449⟩,
  ⟨3666359,3941409⟩,
  ⟨3666315,3941369⟩,
  ⟨3666271,3941329⟩,
  ⟨3666228,3941289⟩,
  ⟨3666184,3941249⟩,
  ⟨3666140,3941209⟩,
  ⟨3666096,3941169⟩,
  ⟨3666053,3941129⟩,
  ⟨3666009,3941089⟩,
  ⟨3665965,3941049⟩,
  ⟨3665921,3941009⟩
]

theorem screenB585100Block11968_12000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11968 screenB585100Boundary12000 screenB585100Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 11968 screenB585100Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12000_12032 : List CellEndpoint := [
  ⟨3665877,3940969⟩,
  ⟨3665834,3940929⟩,
  ⟨3665790,3940889⟩,
  ⟨3665746,3940849⟩,
  ⟨3665702,3940809⟩,
  ⟨3665659,3940769⟩,
  ⟨3665615,3940729⟩,
  ⟨3665571,3940689⟩,
  ⟨3665527,3940649⟩,
  ⟨3665484,3940609⟩,
  ⟨3665440,3940569⟩,
  ⟨3665396,3940529⟩,
  ⟨3665352,3940489⟩,
  ⟨3665309,3940450⟩,
  ⟨3665265,3940410⟩,
  ⟨3665221,3940370⟩,
  ⟨3665178,3940330⟩,
  ⟨3665134,3940290⟩,
  ⟨3665090,3940250⟩,
  ⟨3665046,3940210⟩,
  ⟨3665003,3940170⟩,
  ⟨3664959,3940130⟩,
  ⟨3664915,3940090⟩,
  ⟨3664872,3940050⟩,
  ⟨3664828,3940010⟩,
  ⟨3664784,3939971⟩,
  ⟨3664740,3939931⟩,
  ⟨3664697,3939891⟩,
  ⟨3664653,3939851⟩,
  ⟨3664609,3939811⟩,
  ⟨3664566,3939771⟩,
  ⟨3664522,3939731⟩
]

theorem screenB585100Block12000_12032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12000 screenB585100Boundary12032 screenB585100Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12000 screenB585100Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12032_12064 : List CellEndpoint := [
  ⟨3664478,3939691⟩,
  ⟨3664435,3939651⟩,
  ⟨3664391,3939612⟩,
  ⟨3664347,3939572⟩,
  ⟨3664304,3939532⟩,
  ⟨3664260,3939492⟩,
  ⟨3664216,3939452⟩,
  ⟨3664173,3939412⟩,
  ⟨3664129,3939372⟩,
  ⟨3664085,3939332⟩,
  ⟨3664042,3939293⟩,
  ⟨3663998,3939253⟩,
  ⟨3663954,3939213⟩,
  ⟨3663911,3939173⟩,
  ⟨3663867,3939133⟩,
  ⟨3663823,3939093⟩,
  ⟨3663780,3939054⟩,
  ⟨3663736,3939014⟩,
  ⟨3663693,3938974⟩,
  ⟨3663649,3938934⟩,
  ⟨3663605,3938894⟩,
  ⟨3663562,3938854⟩,
  ⟨3663518,3938815⟩,
  ⟨3663475,3938775⟩,
  ⟨3663431,3938735⟩,
  ⟨3663387,3938695⟩,
  ⟨3663344,3938655⟩,
  ⟨3663300,3938616⟩,
  ⟨3663257,3938576⟩,
  ⟨3663213,3938536⟩,
  ⟨3663169,3938496⟩,
  ⟨3663126,3938456⟩
]

theorem screenB585100Block12032_12064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12032 screenB585100Boundary12064 screenB585100Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12032 screenB585100Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12064_12096 : List CellEndpoint := [
  ⟨3663082,3938417⟩,
  ⟨3663039,3938377⟩,
  ⟨3662995,3938337⟩,
  ⟨3662951,3938297⟩,
  ⟨3662908,3938258⟩,
  ⟨3662864,3938218⟩,
  ⟨3662821,3938178⟩,
  ⟨3662777,3938138⟩,
  ⟨3662734,3938098⟩,
  ⟨3662690,3938059⟩,
  ⟨3662647,3938019⟩,
  ⟨3662603,3937979⟩,
  ⟨3662559,3937939⟩,
  ⟨3662516,3937900⟩,
  ⟨3662472,3937860⟩,
  ⟨3662429,3937820⟩,
  ⟨3662385,3937780⟩,
  ⟨3662342,3937741⟩,
  ⟨3662298,3937701⟩,
  ⟨3662255,3937661⟩,
  ⟨3662211,3937622⟩,
  ⟨3662168,3937582⟩,
  ⟨3662124,3937542⟩,
  ⟨3662081,3937502⟩,
  ⟨3662037,3937463⟩,
  ⟨3661994,3937423⟩,
  ⟨3661950,3937383⟩,
  ⟨3661907,3937344⟩,
  ⟨3661863,3937304⟩,
  ⟨3661820,3937264⟩,
  ⟨3661776,3937224⟩,
  ⟨3661733,3937185⟩
]

theorem screenB585100Block12064_12096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12064 screenB585100Boundary12096 screenB585100Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12064 screenB585100Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12096_12128 : List CellEndpoint := [
  ⟨3661689,3937145⟩,
  ⟨3661646,3937105⟩,
  ⟨3661602,3937066⟩,
  ⟨3661559,3937026⟩,
  ⟨3661515,3936986⟩,
  ⟨3661472,3936947⟩,
  ⟨3661428,3936907⟩,
  ⟨3661385,3936867⟩,
  ⟨3661341,3936828⟩,
  ⟨3661298,3936788⟩,
  ⟨3661254,3936748⟩,
  ⟨3661211,3936709⟩,
  ⟨3661168,3936669⟩,
  ⟨3661124,3936629⟩,
  ⟨3661081,3936590⟩,
  ⟨3661037,3936550⟩,
  ⟨3660994,3936510⟩,
  ⟨3660950,3936471⟩,
  ⟨3660907,3936431⟩,
  ⟨3660863,3936391⟩,
  ⟨3660820,3936352⟩,
  ⟨3660777,3936312⟩,
  ⟨3660733,3936273⟩,
  ⟨3660690,3936233⟩,
  ⟨3660646,3936193⟩,
  ⟨3660603,3936154⟩,
  ⟨3660560,3936114⟩,
  ⟨3660516,3936074⟩,
  ⟨3660473,3936035⟩,
  ⟨3660429,3935995⟩,
  ⟨3660386,3935956⟩,
  ⟨3660343,3935916⟩
]

theorem screenB585100Block12096_12128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12096 screenB585100Boundary12128 screenB585100Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12096 screenB585100Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12128_12160 : List CellEndpoint := [
  ⟨3660299,3935876⟩,
  ⟨3660256,3935837⟩,
  ⟨3660212,3935797⟩,
  ⟨3660169,3935758⟩,
  ⟨3660126,3935718⟩,
  ⟨3660082,3935678⟩,
  ⟨3660039,3935639⟩,
  ⟨3659995,3935599⟩,
  ⟨3659952,3935560⟩,
  ⟨3659909,3935520⟩,
  ⟨3659865,3935481⟩,
  ⟨3659822,3935441⟩,
  ⟨3659779,3935401⟩,
  ⟨3659735,3935362⟩,
  ⟨3659692,3935322⟩,
  ⟨3659648,3935283⟩,
  ⟨3659605,3935243⟩,
  ⟨3659562,3935204⟩,
  ⟨3659518,3935164⟩,
  ⟨3659475,3935125⟩,
  ⟨3659432,3935085⟩,
  ⟨3659388,3935045⟩,
  ⟨3659345,3935006⟩,
  ⟨3659302,3934966⟩,
  ⟨3659258,3934927⟩,
  ⟨3659215,3934887⟩,
  ⟨3659172,3934848⟩,
  ⟨3659128,3934808⟩,
  ⟨3659085,3934769⟩,
  ⟨3659042,3934729⟩,
  ⟨3658998,3934690⟩,
  ⟨3658955,3934650⟩
]

theorem screenB585100Block12128_12160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12128 screenB585100Boundary12160 screenB585100Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12128 screenB585100Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12160_12192 : List CellEndpoint := [
  ⟨3658912,3934611⟩,
  ⟨3658868,3934571⟩,
  ⟨3658825,3934532⟩,
  ⟨3658782,3934492⟩,
  ⟨3658739,3934453⟩,
  ⟨3658695,3934413⟩,
  ⟨3658652,3934374⟩,
  ⟨3658609,3934334⟩,
  ⟨3658565,3934295⟩,
  ⟨3658522,3934255⟩,
  ⟨3658479,3934216⟩,
  ⟨3658436,3934176⟩,
  ⟨3658392,3934137⟩,
  ⟨3658349,3934097⟩,
  ⟨3658306,3934058⟩,
  ⟨3658262,3934018⟩,
  ⟨3658219,3933979⟩,
  ⟨3658176,3933940⟩,
  ⟨3658133,3933900⟩,
  ⟨3658089,3933861⟩,
  ⟨3658046,3933821⟩,
  ⟨3658003,3933782⟩,
  ⟨3657960,3933742⟩,
  ⟨3657916,3933703⟩,
  ⟨3657873,3933663⟩,
  ⟨3657830,3933624⟩,
  ⟨3657787,3933585⟩,
  ⟨3657743,3933545⟩,
  ⟨3657700,3933506⟩,
  ⟨3657657,3933466⟩,
  ⟨3657614,3933427⟩,
  ⟨3657570,3933387⟩
]

theorem screenB585100Block12160_12192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12160 screenB585100Boundary12192 screenB585100Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12160 screenB585100Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12192_12224 : List CellEndpoint := [
  ⟨3657527,3933348⟩,
  ⟨3657484,3933309⟩,
  ⟨3657441,3933269⟩,
  ⟨3657398,3933230⟩,
  ⟨3657354,3933190⟩,
  ⟨3657311,3933151⟩,
  ⟨3657268,3933112⟩,
  ⟨3657225,3933072⟩,
  ⟨3657182,3933033⟩,
  ⟨3657138,3932993⟩,
  ⟨3657095,3932954⟩,
  ⟨3657052,3932915⟩,
  ⟨3657009,3932875⟩,
  ⟨3656966,3932836⟩,
  ⟨3656923,3932797⟩,
  ⟨3656879,3932757⟩,
  ⟨3656836,3932718⟩,
  ⟨3656793,3932678⟩,
  ⟨3656750,3932639⟩,
  ⟨3656707,3932600⟩,
  ⟨3656664,3932560⟩,
  ⟨3656620,3932521⟩,
  ⟨3656577,3932482⟩,
  ⟨3656534,3932442⟩,
  ⟨3656491,3932403⟩,
  ⟨3656448,3932364⟩,
  ⟨3656405,3932324⟩,
  ⟨3656361,3932285⟩,
  ⟨3656318,3932246⟩,
  ⟨3656275,3932206⟩,
  ⟨3656232,3932167⟩,
  ⟨3656189,3932128⟩
]

theorem screenB585100Block12192_12224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12192 screenB585100Boundary12224 screenB585100Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12192 screenB585100Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12224_12256 : List CellEndpoint := [
  ⟨3656146,3932088⟩,
  ⟨3656103,3932049⟩,
  ⟨3656060,3932010⟩,
  ⟨3656016,3931970⟩,
  ⟨3655973,3931931⟩,
  ⟨3655930,3931892⟩,
  ⟨3655887,3931852⟩,
  ⟨3655844,3931813⟩,
  ⟨3655801,3931774⟩,
  ⟨3655758,3931734⟩,
  ⟨3655715,3931695⟩,
  ⟨3655672,3931656⟩,
  ⟨3655629,3931617⟩,
  ⟨3655585,3931577⟩,
  ⟨3655542,3931538⟩,
  ⟨3655499,3931499⟩,
  ⟨3655456,3931459⟩,
  ⟨3655413,3931420⟩,
  ⟨3655370,3931381⟩,
  ⟨3655327,3931342⟩,
  ⟨3655284,3931302⟩,
  ⟨3655241,3931263⟩,
  ⟨3655198,3931224⟩,
  ⟨3655155,3931185⟩,
  ⟨3655112,3931145⟩,
  ⟨3655069,3931106⟩,
  ⟨3655026,3931067⟩,
  ⟨3654982,3931028⟩,
  ⟨3654939,3930988⟩,
  ⟨3654896,3930949⟩,
  ⟨3654853,3930910⟩,
  ⟨3654810,3930871⟩
]

theorem screenB585100Block12224_12256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12224 screenB585100Boundary12256 screenB585100Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12224 screenB585100Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows12256_12288 : List CellEndpoint := [
  ⟨3654767,3930831⟩,
  ⟨3654724,3930792⟩,
  ⟨3654681,3930753⟩,
  ⟨3654638,3930714⟩,
  ⟨3654595,3930675⟩,
  ⟨3654552,3930635⟩,
  ⟨3654509,3930596⟩,
  ⟨3654466,3930557⟩,
  ⟨3654423,3930518⟩,
  ⟨3654380,3930478⟩,
  ⟨3654337,3930439⟩,
  ⟨3654294,3930400⟩,
  ⟨3654251,3930361⟩,
  ⟨3654208,3930322⟩,
  ⟨3654165,3930283⟩,
  ⟨3654122,3930243⟩,
  ⟨3654079,3930204⟩,
  ⟨3654036,3930165⟩,
  ⟨3653993,3930126⟩,
  ⟨3653950,3930087⟩,
  ⟨3653907,3930047⟩,
  ⟨3653864,3930008⟩,
  ⟨3653821,3929969⟩,
  ⟨3653778,3929930⟩,
  ⟨3653735,3929891⟩,
  ⟨3653692,3929852⟩,
  ⟨3653649,3929812⟩,
  ⟨3653606,3929773⟩,
  ⟨3653564,3929734⟩,
  ⟨3653521,3929695⟩,
  ⟨3653478,3929656⟩,
  ⟨3653435,3929617⟩
]

theorem screenB585100Block12256_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12256 screenB585100Boundary12288 screenB585100Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 12256 screenB585100Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows11264_11328 : List CellEndpoint := screenB585100Rows11264_11296++screenB585100Rows11296_11328
theorem screenB585100Block11264_11328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary11328 screenB585100Rows11264_11328 :=
  screenB585100Block11264_11296.append screenB585100Block11296_11328

def screenB585100Rows11328_11392 : List CellEndpoint := screenB585100Rows11328_11360++screenB585100Rows11360_11392
theorem screenB585100Block11328_11392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11328 screenB585100Boundary11392 screenB585100Rows11328_11392 :=
  screenB585100Block11328_11360.append screenB585100Block11360_11392

def screenB585100Rows11264_11392 : List CellEndpoint := screenB585100Rows11264_11328++screenB585100Rows11328_11392
theorem screenB585100Block11264_11392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary11392 screenB585100Rows11264_11392 :=
  screenB585100Block11264_11328.append screenB585100Block11328_11392

def screenB585100Rows11392_11456 : List CellEndpoint := screenB585100Rows11392_11424++screenB585100Rows11424_11456
theorem screenB585100Block11392_11456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11392 screenB585100Boundary11456 screenB585100Rows11392_11456 :=
  screenB585100Block11392_11424.append screenB585100Block11424_11456

def screenB585100Rows11456_11520 : List CellEndpoint := screenB585100Rows11456_11488++screenB585100Rows11488_11520
theorem screenB585100Block11456_11520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11456 screenB585100Boundary11520 screenB585100Rows11456_11520 :=
  screenB585100Block11456_11488.append screenB585100Block11488_11520

def screenB585100Rows11392_11520 : List CellEndpoint := screenB585100Rows11392_11456++screenB585100Rows11456_11520
theorem screenB585100Block11392_11520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11392 screenB585100Boundary11520 screenB585100Rows11392_11520 :=
  screenB585100Block11392_11456.append screenB585100Block11456_11520

def screenB585100Rows11264_11520 : List CellEndpoint := screenB585100Rows11264_11392++screenB585100Rows11392_11520
theorem screenB585100Block11264_11520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary11520 screenB585100Rows11264_11520 :=
  screenB585100Block11264_11392.append screenB585100Block11392_11520

def screenB585100Rows11520_11584 : List CellEndpoint := screenB585100Rows11520_11552++screenB585100Rows11552_11584
theorem screenB585100Block11520_11584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11520 screenB585100Boundary11584 screenB585100Rows11520_11584 :=
  screenB585100Block11520_11552.append screenB585100Block11552_11584

def screenB585100Rows11584_11648 : List CellEndpoint := screenB585100Rows11584_11616++screenB585100Rows11616_11648
theorem screenB585100Block11584_11648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11584 screenB585100Boundary11648 screenB585100Rows11584_11648 :=
  screenB585100Block11584_11616.append screenB585100Block11616_11648

def screenB585100Rows11520_11648 : List CellEndpoint := screenB585100Rows11520_11584++screenB585100Rows11584_11648
theorem screenB585100Block11520_11648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11520 screenB585100Boundary11648 screenB585100Rows11520_11648 :=
  screenB585100Block11520_11584.append screenB585100Block11584_11648

def screenB585100Rows11648_11712 : List CellEndpoint := screenB585100Rows11648_11680++screenB585100Rows11680_11712
theorem screenB585100Block11648_11712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11648 screenB585100Boundary11712 screenB585100Rows11648_11712 :=
  screenB585100Block11648_11680.append screenB585100Block11680_11712

def screenB585100Rows11712_11776 : List CellEndpoint := screenB585100Rows11712_11744++screenB585100Rows11744_11776
theorem screenB585100Block11712_11776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11712 screenB585100Boundary11776 screenB585100Rows11712_11776 :=
  screenB585100Block11712_11744.append screenB585100Block11744_11776

def screenB585100Rows11648_11776 : List CellEndpoint := screenB585100Rows11648_11712++screenB585100Rows11712_11776
theorem screenB585100Block11648_11776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11648 screenB585100Boundary11776 screenB585100Rows11648_11776 :=
  screenB585100Block11648_11712.append screenB585100Block11712_11776

def screenB585100Rows11520_11776 : List CellEndpoint := screenB585100Rows11520_11648++screenB585100Rows11648_11776
theorem screenB585100Block11520_11776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11520 screenB585100Boundary11776 screenB585100Rows11520_11776 :=
  screenB585100Block11520_11648.append screenB585100Block11648_11776

def screenB585100Rows11264_11776 : List CellEndpoint := screenB585100Rows11264_11520++screenB585100Rows11520_11776
theorem screenB585100Block11264_11776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary11776 screenB585100Rows11264_11776 :=
  screenB585100Block11264_11520.append screenB585100Block11520_11776

def screenB585100Rows11776_11840 : List CellEndpoint := screenB585100Rows11776_11808++screenB585100Rows11808_11840
theorem screenB585100Block11776_11840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11776 screenB585100Boundary11840 screenB585100Rows11776_11840 :=
  screenB585100Block11776_11808.append screenB585100Block11808_11840

def screenB585100Rows11840_11904 : List CellEndpoint := screenB585100Rows11840_11872++screenB585100Rows11872_11904
theorem screenB585100Block11840_11904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11840 screenB585100Boundary11904 screenB585100Rows11840_11904 :=
  screenB585100Block11840_11872.append screenB585100Block11872_11904

def screenB585100Rows11776_11904 : List CellEndpoint := screenB585100Rows11776_11840++screenB585100Rows11840_11904
theorem screenB585100Block11776_11904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11776 screenB585100Boundary11904 screenB585100Rows11776_11904 :=
  screenB585100Block11776_11840.append screenB585100Block11840_11904

def screenB585100Rows11904_11968 : List CellEndpoint := screenB585100Rows11904_11936++screenB585100Rows11936_11968
theorem screenB585100Block11904_11968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11904 screenB585100Boundary11968 screenB585100Rows11904_11968 :=
  screenB585100Block11904_11936.append screenB585100Block11936_11968

def screenB585100Rows11968_12032 : List CellEndpoint := screenB585100Rows11968_12000++screenB585100Rows12000_12032
theorem screenB585100Block11968_12032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11968 screenB585100Boundary12032 screenB585100Rows11968_12032 :=
  screenB585100Block11968_12000.append screenB585100Block12000_12032

def screenB585100Rows11904_12032 : List CellEndpoint := screenB585100Rows11904_11968++screenB585100Rows11968_12032
theorem screenB585100Block11904_12032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11904 screenB585100Boundary12032 screenB585100Rows11904_12032 :=
  screenB585100Block11904_11968.append screenB585100Block11968_12032

def screenB585100Rows11776_12032 : List CellEndpoint := screenB585100Rows11776_11904++screenB585100Rows11904_12032
theorem screenB585100Block11776_12032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11776 screenB585100Boundary12032 screenB585100Rows11776_12032 :=
  screenB585100Block11776_11904.append screenB585100Block11904_12032

def screenB585100Rows12032_12096 : List CellEndpoint := screenB585100Rows12032_12064++screenB585100Rows12064_12096
theorem screenB585100Block12032_12096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12032 screenB585100Boundary12096 screenB585100Rows12032_12096 :=
  screenB585100Block12032_12064.append screenB585100Block12064_12096

def screenB585100Rows12096_12160 : List CellEndpoint := screenB585100Rows12096_12128++screenB585100Rows12128_12160
theorem screenB585100Block12096_12160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12096 screenB585100Boundary12160 screenB585100Rows12096_12160 :=
  screenB585100Block12096_12128.append screenB585100Block12128_12160

def screenB585100Rows12032_12160 : List CellEndpoint := screenB585100Rows12032_12096++screenB585100Rows12096_12160
theorem screenB585100Block12032_12160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12032 screenB585100Boundary12160 screenB585100Rows12032_12160 :=
  screenB585100Block12032_12096.append screenB585100Block12096_12160

def screenB585100Rows12160_12224 : List CellEndpoint := screenB585100Rows12160_12192++screenB585100Rows12192_12224
theorem screenB585100Block12160_12224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12160 screenB585100Boundary12224 screenB585100Rows12160_12224 :=
  screenB585100Block12160_12192.append screenB585100Block12192_12224

def screenB585100Rows12224_12288 : List CellEndpoint := screenB585100Rows12224_12256++screenB585100Rows12256_12288
theorem screenB585100Block12224_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12224 screenB585100Boundary12288 screenB585100Rows12224_12288 :=
  screenB585100Block12224_12256.append screenB585100Block12256_12288

def screenB585100Rows12160_12288 : List CellEndpoint := screenB585100Rows12160_12224++screenB585100Rows12224_12288
theorem screenB585100Block12160_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12160 screenB585100Boundary12288 screenB585100Rows12160_12288 :=
  screenB585100Block12160_12224.append screenB585100Block12224_12288

def screenB585100Rows12032_12288 : List CellEndpoint := screenB585100Rows12032_12160++screenB585100Rows12160_12288
theorem screenB585100Block12032_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary12032 screenB585100Boundary12288 screenB585100Rows12032_12288 :=
  screenB585100Block12032_12160.append screenB585100Block12160_12288

def screenB585100Rows11776_12288 : List CellEndpoint := screenB585100Rows11776_12032++screenB585100Rows12032_12288
theorem screenB585100Block11776_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11776 screenB585100Boundary12288 screenB585100Rows11776_12288 :=
  screenB585100Block11776_12032.append screenB585100Block12032_12288

def screenB585100Rows11264_12288 : List CellEndpoint := screenB585100Rows11264_11776++screenB585100Rows11776_12288
theorem screenB585100Block11264_12288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary11264 screenB585100Boundary12288 screenB585100Rows11264_12288 :=
  screenB585100Block11264_11776.append screenB585100Block11776_12288

end V8.RealModel.ScreenGrid
