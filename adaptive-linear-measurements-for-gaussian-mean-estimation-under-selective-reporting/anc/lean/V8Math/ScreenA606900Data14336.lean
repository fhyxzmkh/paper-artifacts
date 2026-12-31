import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows14336_14368 : List CellEndpoint := [
  ⟨3580746,3863816⟩,
  ⟨3580709,3863782⟩,
  ⟨3580671,3863748⟩,
  ⟨3580633,3863714⟩,
  ⟨3580595,3863680⟩,
  ⟨3580557,3863646⟩,
  ⟨3580519,3863612⟩,
  ⟨3580481,3863578⟩,
  ⟨3580443,3863544⟩,
  ⟨3580406,3863510⟩,
  ⟨3580368,3863476⟩,
  ⟨3580330,3863442⟩,
  ⟨3580292,3863408⟩,
  ⟨3580254,3863374⟩,
  ⟨3580216,3863340⟩,
  ⟨3580178,3863306⟩,
  ⟨3580141,3863271⟩,
  ⟨3580103,3863237⟩,
  ⟨3580065,3863203⟩,
  ⟨3580027,3863169⟩,
  ⟨3579989,3863135⟩,
  ⟨3579951,3863101⟩,
  ⟨3579914,3863067⟩,
  ⟨3579876,3863033⟩,
  ⟨3579838,3862999⟩,
  ⟨3579800,3862965⟩,
  ⟨3579762,3862931⟩,
  ⟨3579724,3862897⟩,
  ⟨3579687,3862863⟩,
  ⟨3579649,3862829⟩,
  ⟨3579611,3862795⟩,
  ⟨3579573,3862761⟩
]

theorem screenA606900Block14336_14368 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary14368 screenA606900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14336 screenA606900Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14368_14400 : List CellEndpoint := [
  ⟨3579535,3862727⟩,
  ⟨3579497,3862693⟩,
  ⟨3579460,3862659⟩,
  ⟨3579422,3862625⟩,
  ⟨3579384,3862591⟩,
  ⟨3579346,3862557⟩,
  ⟨3579308,3862523⟩,
  ⟨3579271,3862489⟩,
  ⟨3579233,3862455⟩,
  ⟨3579195,3862421⟩,
  ⟨3579157,3862388⟩,
  ⟨3579119,3862354⟩,
  ⟨3579082,3862320⟩,
  ⟨3579044,3862286⟩,
  ⟨3579006,3862252⟩,
  ⟨3578968,3862218⟩,
  ⟨3578931,3862184⟩,
  ⟨3578893,3862150⟩,
  ⟨3578855,3862116⟩,
  ⟨3578817,3862082⟩,
  ⟨3578779,3862048⟩,
  ⟨3578742,3862014⟩,
  ⟨3578704,3861980⟩,
  ⟨3578666,3861946⟩,
  ⟨3578628,3861912⟩,
  ⟨3578591,3861878⟩,
  ⟨3578553,3861844⟩,
  ⟨3578515,3861810⟩,
  ⟨3578477,3861776⟩,
  ⟨3578440,3861742⟩,
  ⟨3578402,3861708⟩,
  ⟨3578364,3861675⟩
]

theorem screenA606900Block14368_14400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14368 screenA606900Boundary14400 screenA606900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14368 screenA606900Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14400_14432 : List CellEndpoint := [
  ⟨3578326,3861641⟩,
  ⟨3578289,3861607⟩,
  ⟨3578251,3861573⟩,
  ⟨3578213,3861539⟩,
  ⟨3578175,3861505⟩,
  ⟨3578138,3861471⟩,
  ⟨3578100,3861437⟩,
  ⟨3578062,3861403⟩,
  ⟨3578024,3861369⟩,
  ⟨3577987,3861335⟩,
  ⟨3577949,3861301⟩,
  ⟨3577911,3861268⟩,
  ⟨3577873,3861234⟩,
  ⟨3577836,3861200⟩,
  ⟨3577798,3861166⟩,
  ⟨3577760,3861132⟩,
  ⟨3577722,3861098⟩,
  ⟨3577685,3861064⟩,
  ⟨3577647,3861030⟩,
  ⟨3577609,3860996⟩,
  ⟨3577572,3860963⟩,
  ⟨3577534,3860929⟩,
  ⟨3577496,3860895⟩,
  ⟨3577458,3860861⟩,
  ⟨3577421,3860827⟩,
  ⟨3577383,3860793⟩,
  ⟨3577345,3860759⟩,
  ⟨3577308,3860725⟩,
  ⟨3577270,3860692⟩,
  ⟨3577232,3860658⟩,
  ⟨3577195,3860624⟩,
  ⟨3577157,3860590⟩
]

theorem screenA606900Block14400_14432 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14400 screenA606900Boundary14432 screenA606900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14400 screenA606900Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14432_14464 : List CellEndpoint := [
  ⟨3577119,3860556⟩,
  ⟨3577081,3860522⟩,
  ⟨3577044,3860488⟩,
  ⟨3577006,3860454⟩,
  ⟨3576968,3860421⟩,
  ⟨3576931,3860387⟩,
  ⟨3576893,3860353⟩,
  ⟨3576855,3860319⟩,
  ⟨3576818,3860285⟩,
  ⟨3576780,3860251⟩,
  ⟨3576742,3860218⟩,
  ⟨3576705,3860184⟩,
  ⟨3576667,3860150⟩,
  ⟨3576629,3860116⟩,
  ⟨3576592,3860082⟩,
  ⟨3576554,3860048⟩,
  ⟨3576516,3860015⟩,
  ⟨3576479,3859981⟩,
  ⟨3576441,3859947⟩,
  ⟨3576403,3859913⟩,
  ⟨3576366,3859879⟩,
  ⟨3576328,3859845⟩,
  ⟨3576291,3859812⟩,
  ⟨3576253,3859778⟩,
  ⟨3576215,3859744⟩,
  ⟨3576178,3859710⟩,
  ⟨3576140,3859676⟩,
  ⟨3576102,3859643⟩,
  ⟨3576065,3859609⟩,
  ⟨3576027,3859575⟩,
  ⟨3575989,3859541⟩,
  ⟨3575952,3859507⟩
]

theorem screenA606900Block14432_14464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14432 screenA606900Boundary14464 screenA606900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14432 screenA606900Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14464_14496 : List CellEndpoint := [
  ⟨3575914,3859474⟩,
  ⟨3575877,3859440⟩,
  ⟨3575839,3859406⟩,
  ⟨3575801,3859372⟩,
  ⟨3575764,3859338⟩,
  ⟨3575726,3859305⟩,
  ⟨3575688,3859271⟩,
  ⟨3575651,3859237⟩,
  ⟨3575613,3859203⟩,
  ⟨3575576,3859170⟩,
  ⟨3575538,3859136⟩,
  ⟨3575500,3859102⟩,
  ⟨3575463,3859068⟩,
  ⟨3575425,3859034⟩,
  ⟨3575388,3859001⟩,
  ⟨3575350,3858967⟩,
  ⟨3575312,3858933⟩,
  ⟨3575275,3858899⟩,
  ⟨3575237,3858866⟩,
  ⟨3575200,3858832⟩,
  ⟨3575162,3858798⟩,
  ⟨3575125,3858764⟩,
  ⟨3575087,3858731⟩,
  ⟨3575049,3858697⟩,
  ⟨3575012,3858663⟩,
  ⟨3574974,3858629⟩,
  ⟨3574937,3858596⟩,
  ⟨3574899,3858562⟩,
  ⟨3574862,3858528⟩,
  ⟨3574824,3858495⟩,
  ⟨3574786,3858461⟩,
  ⟨3574749,3858427⟩
]

theorem screenA606900Block14464_14496 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14464 screenA606900Boundary14496 screenA606900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14464 screenA606900Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14496_14528 : List CellEndpoint := [
  ⟨3574711,3858393⟩,
  ⟨3574674,3858360⟩,
  ⟨3574636,3858326⟩,
  ⟨3574599,3858292⟩,
  ⟨3574561,3858258⟩,
  ⟨3574524,3858225⟩,
  ⟨3574486,3858191⟩,
  ⟨3574448,3858157⟩,
  ⟨3574411,3858124⟩,
  ⟨3574373,3858090⟩,
  ⟨3574336,3858056⟩,
  ⟨3574298,3858022⟩,
  ⟨3574261,3857989⟩,
  ⟨3574223,3857955⟩,
  ⟨3574186,3857921⟩,
  ⟨3574148,3857888⟩,
  ⟨3574111,3857854⟩,
  ⟨3574073,3857820⟩,
  ⟨3574036,3857787⟩,
  ⟨3573998,3857753⟩,
  ⟨3573961,3857719⟩,
  ⟨3573923,3857686⟩,
  ⟨3573886,3857652⟩,
  ⟨3573848,3857618⟩,
  ⟨3573811,3857584⟩,
  ⟨3573773,3857551⟩,
  ⟨3573736,3857517⟩,
  ⟨3573698,3857483⟩,
  ⟨3573661,3857450⟩,
  ⟨3573623,3857416⟩,
  ⟨3573586,3857382⟩,
  ⟨3573548,3857349⟩
]

theorem screenA606900Block14496_14528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14496 screenA606900Boundary14528 screenA606900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14496 screenA606900Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14528_14560 : List CellEndpoint := [
  ⟨3573511,3857315⟩,
  ⟨3573473,3857281⟩,
  ⟨3573436,3857248⟩,
  ⟨3573398,3857214⟩,
  ⟨3573361,3857180⟩,
  ⟨3573323,3857147⟩,
  ⟨3573286,3857113⟩,
  ⟨3573248,3857080⟩,
  ⟨3573211,3857046⟩,
  ⟨3573173,3857012⟩,
  ⟨3573136,3856979⟩,
  ⟨3573098,3856945⟩,
  ⟨3573061,3856911⟩,
  ⟨3573023,3856878⟩,
  ⟨3572986,3856844⟩,
  ⟨3572948,3856810⟩,
  ⟨3572911,3856777⟩,
  ⟨3572874,3856743⟩,
  ⟨3572836,3856710⟩,
  ⟨3572799,3856676⟩,
  ⟨3572761,3856642⟩,
  ⟨3572724,3856609⟩,
  ⟨3572686,3856575⟩,
  ⟨3572649,3856541⟩,
  ⟨3572611,3856508⟩,
  ⟨3572574,3856474⟩,
  ⟨3572537,3856441⟩,
  ⟨3572499,3856407⟩,
  ⟨3572462,3856373⟩,
  ⟨3572424,3856340⟩,
  ⟨3572387,3856306⟩,
  ⟨3572349,3856273⟩
]

theorem screenA606900Block14528_14560 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14528 screenA606900Boundary14560 screenA606900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14528 screenA606900Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14560_14592 : List CellEndpoint := [
  ⟨3572312,3856239⟩,
  ⟨3572275,3856205⟩,
  ⟨3572237,3856172⟩,
  ⟨3572200,3856138⟩,
  ⟨3572162,3856105⟩,
  ⟨3572125,3856071⟩,
  ⟨3572087,3856037⟩,
  ⟨3572050,3856004⟩,
  ⟨3572013,3855970⟩,
  ⟨3571975,3855937⟩,
  ⟨3571938,3855903⟩,
  ⟨3571900,3855870⟩,
  ⟨3571863,3855836⟩,
  ⟨3571826,3855802⟩,
  ⟨3571788,3855769⟩,
  ⟨3571751,3855735⟩,
  ⟨3571713,3855702⟩,
  ⟨3571676,3855668⟩,
  ⟨3571639,3855635⟩,
  ⟨3571601,3855601⟩,
  ⟨3571564,3855568⟩,
  ⟨3571526,3855534⟩,
  ⟨3571489,3855500⟩,
  ⟨3571452,3855467⟩,
  ⟨3571414,3855433⟩,
  ⟨3571377,3855400⟩,
  ⟨3571339,3855366⟩,
  ⟨3571302,3855333⟩,
  ⟨3571265,3855299⟩,
  ⟨3571227,3855266⟩,
  ⟨3571190,3855232⟩,
  ⟨3571153,3855199⟩
]

theorem screenA606900Block14560_14592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14560 screenA606900Boundary14592 screenA606900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14560 screenA606900Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14592_14624 : List CellEndpoint := [
  ⟨3571115,3855165⟩,
  ⟨3571078,3855131⟩,
  ⟨3571040,3855098⟩,
  ⟨3571003,3855064⟩,
  ⟨3570966,3855031⟩,
  ⟨3570928,3854997⟩,
  ⟨3570891,3854964⟩,
  ⟨3570854,3854930⟩,
  ⟨3570816,3854897⟩,
  ⟨3570779,3854863⟩,
  ⟨3570742,3854830⟩,
  ⟨3570704,3854796⟩,
  ⟨3570667,3854763⟩,
  ⟨3570630,3854729⟩,
  ⟨3570592,3854696⟩,
  ⟨3570555,3854662⟩,
  ⟨3570518,3854629⟩,
  ⟨3570480,3854595⟩,
  ⟨3570443,3854562⟩,
  ⟨3570406,3854528⟩,
  ⟨3570368,3854495⟩,
  ⟨3570331,3854461⟩,
  ⟨3570294,3854428⟩,
  ⟨3570256,3854394⟩,
  ⟨3570219,3854361⟩,
  ⟨3570182,3854327⟩,
  ⟨3570144,3854294⟩,
  ⟨3570107,3854260⟩,
  ⟨3570070,3854227⟩,
  ⟨3570032,3854193⟩,
  ⟨3569995,3854160⟩,
  ⟨3569958,3854127⟩
]

theorem screenA606900Block14592_14624 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14592 screenA606900Boundary14624 screenA606900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14592 screenA606900Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14624_14656 : List CellEndpoint := [
  ⟨3569921,3854093⟩,
  ⟨3569883,3854060⟩,
  ⟨3569846,3854026⟩,
  ⟨3569809,3853993⟩,
  ⟨3569771,3853959⟩,
  ⟨3569734,3853926⟩,
  ⟨3569697,3853892⟩,
  ⟨3569659,3853859⟩,
  ⟨3569622,3853825⟩,
  ⟨3569585,3853792⟩,
  ⟨3569548,3853759⟩,
  ⟨3569510,3853725⟩,
  ⟨3569473,3853692⟩,
  ⟨3569436,3853658⟩,
  ⟨3569399,3853625⟩,
  ⟨3569361,3853591⟩,
  ⟨3569324,3853558⟩,
  ⟨3569287,3853524⟩,
  ⟨3569249,3853491⟩,
  ⟨3569212,3853458⟩,
  ⟨3569175,3853424⟩,
  ⟨3569138,3853391⟩,
  ⟨3569100,3853357⟩,
  ⟨3569063,3853324⟩,
  ⟨3569026,3853291⟩,
  ⟨3568989,3853257⟩,
  ⟨3568951,3853224⟩,
  ⟨3568914,3853190⟩,
  ⟨3568877,3853157⟩,
  ⟨3568840,3853123⟩,
  ⟨3568802,3853090⟩,
  ⟨3568765,3853057⟩
]

theorem screenA606900Block14624_14656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14624 screenA606900Boundary14656 screenA606900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14624 screenA606900Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14656_14688 : List CellEndpoint := [
  ⟨3568728,3853023⟩,
  ⟨3568691,3852990⟩,
  ⟨3568653,3852956⟩,
  ⟨3568616,3852923⟩,
  ⟨3568579,3852890⟩,
  ⟨3568542,3852856⟩,
  ⟨3568505,3852823⟩,
  ⟨3568467,3852789⟩,
  ⟨3568430,3852756⟩,
  ⟨3568393,3852723⟩,
  ⟨3568356,3852689⟩,
  ⟨3568319,3852656⟩,
  ⟨3568281,3852623⟩,
  ⟨3568244,3852589⟩,
  ⟨3568207,3852556⟩,
  ⟨3568170,3852522⟩,
  ⟨3568132,3852489⟩,
  ⟨3568095,3852456⟩,
  ⟨3568058,3852422⟩,
  ⟨3568021,3852389⟩,
  ⟨3567984,3852356⟩,
  ⟨3567947,3852322⟩,
  ⟨3567909,3852289⟩,
  ⟨3567872,3852256⟩,
  ⟨3567835,3852222⟩,
  ⟨3567798,3852189⟩,
  ⟨3567761,3852156⟩,
  ⟨3567723,3852122⟩,
  ⟨3567686,3852089⟩,
  ⟨3567649,3852055⟩,
  ⟨3567612,3852022⟩,
  ⟨3567575,3851989⟩
]

theorem screenA606900Block14656_14688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14656 screenA606900Boundary14688 screenA606900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14656 screenA606900Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14688_14720 : List CellEndpoint := [
  ⟨3567538,3851955⟩,
  ⟨3567500,3851922⟩,
  ⟨3567463,3851889⟩,
  ⟨3567426,3851855⟩,
  ⟨3567389,3851822⟩,
  ⟨3567352,3851789⟩,
  ⟨3567315,3851755⟩,
  ⟨3567277,3851722⟩,
  ⟨3567240,3851689⟩,
  ⟨3567203,3851656⟩,
  ⟨3567166,3851622⟩,
  ⟨3567129,3851589⟩,
  ⟨3567092,3851556⟩,
  ⟨3567054,3851522⟩,
  ⟨3567017,3851489⟩,
  ⟨3566980,3851456⟩,
  ⟨3566943,3851422⟩,
  ⟨3566906,3851389⟩,
  ⟨3566869,3851356⟩,
  ⟨3566832,3851322⟩,
  ⟨3566794,3851289⟩,
  ⟨3566757,3851256⟩,
  ⟨3566720,3851223⟩,
  ⟨3566683,3851189⟩,
  ⟨3566646,3851156⟩,
  ⟨3566609,3851123⟩,
  ⟨3566572,3851089⟩,
  ⟨3566535,3851056⟩,
  ⟨3566497,3851023⟩,
  ⟨3566460,3850990⟩,
  ⟨3566423,3850956⟩,
  ⟨3566386,3850923⟩
]

theorem screenA606900Block14688_14720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14688 screenA606900Boundary14720 screenA606900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14688 screenA606900Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14720_14752 : List CellEndpoint := [
  ⟨3566349,3850890⟩,
  ⟨3566312,3850856⟩,
  ⟨3566275,3850823⟩,
  ⟨3566238,3850790⟩,
  ⟨3566201,3850757⟩,
  ⟨3566164,3850723⟩,
  ⟨3566126,3850690⟩,
  ⟨3566089,3850657⟩,
  ⟨3566052,3850624⟩,
  ⟨3566015,3850590⟩,
  ⟨3565978,3850557⟩,
  ⟨3565941,3850524⟩,
  ⟨3565904,3850491⟩,
  ⟨3565867,3850457⟩,
  ⟨3565830,3850424⟩,
  ⟨3565793,3850391⟩,
  ⟨3565756,3850358⟩,
  ⟨3565718,3850324⟩,
  ⟨3565681,3850291⟩,
  ⟨3565644,3850258⟩,
  ⟨3565607,3850225⟩,
  ⟨3565570,3850191⟩,
  ⟨3565533,3850158⟩,
  ⟨3565496,3850125⟩,
  ⟨3565459,3850092⟩,
  ⟨3565422,3850059⟩,
  ⟨3565385,3850025⟩,
  ⟨3565348,3849992⟩,
  ⟨3565311,3849959⟩,
  ⟨3565274,3849926⟩,
  ⟨3565237,3849893⟩,
  ⟨3565200,3849859⟩
]

theorem screenA606900Block14720_14752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14720 screenA606900Boundary14752 screenA606900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14720 screenA606900Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14752_14784 : List CellEndpoint := [
  ⟨3565162,3849826⟩,
  ⟨3565125,3849793⟩,
  ⟨3565088,3849760⟩,
  ⟨3565051,3849726⟩,
  ⟨3565014,3849693⟩,
  ⟨3564977,3849660⟩,
  ⟨3564940,3849627⟩,
  ⟨3564903,3849594⟩,
  ⟨3564866,3849560⟩,
  ⟨3564829,3849527⟩,
  ⟨3564792,3849494⟩,
  ⟨3564755,3849461⟩,
  ⟨3564718,3849428⟩,
  ⟨3564681,3849395⟩,
  ⟨3564644,3849361⟩,
  ⟨3564607,3849328⟩,
  ⟨3564570,3849295⟩,
  ⟨3564533,3849262⟩,
  ⟨3564496,3849229⟩,
  ⟨3564459,3849196⟩,
  ⟨3564422,3849162⟩,
  ⟨3564385,3849129⟩,
  ⟨3564348,3849096⟩,
  ⟨3564311,3849063⟩,
  ⟨3564274,3849030⟩,
  ⟨3564237,3848997⟩,
  ⟨3564200,3848963⟩,
  ⟨3564163,3848930⟩,
  ⟨3564126,3848897⟩,
  ⟨3564089,3848864⟩,
  ⟨3564052,3848831⟩,
  ⟨3564015,3848798⟩
]

theorem screenA606900Block14752_14784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14752 screenA606900Boundary14784 screenA606900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14752 screenA606900Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14784_14816 : List CellEndpoint := [
  ⟨3563978,3848764⟩,
  ⟨3563941,3848731⟩,
  ⟨3563904,3848698⟩,
  ⟨3563867,3848665⟩,
  ⟨3563830,3848632⟩,
  ⟨3563793,3848599⟩,
  ⟨3563756,3848566⟩,
  ⟨3563719,3848533⟩,
  ⟨3563682,3848499⟩,
  ⟨3563645,3848466⟩,
  ⟨3563608,3848433⟩,
  ⟨3563571,3848400⟩,
  ⟨3563534,3848367⟩,
  ⟨3563497,3848334⟩,
  ⟨3563460,3848301⟩,
  ⟨3563423,3848268⟩,
  ⟨3563386,3848234⟩,
  ⟨3563349,3848201⟩,
  ⟨3563312,3848168⟩,
  ⟨3563276,3848135⟩,
  ⟨3563239,3848102⟩,
  ⟨3563202,3848069⟩,
  ⟨3563165,3848036⟩,
  ⟨3563128,3848003⟩,
  ⟨3563091,3847970⟩,
  ⟨3563054,3847936⟩,
  ⟨3563017,3847903⟩,
  ⟨3562980,3847870⟩,
  ⟨3562943,3847837⟩,
  ⟨3562906,3847804⟩,
  ⟨3562869,3847771⟩,
  ⟨3562832,3847738⟩
]

theorem screenA606900Block14784_14816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14784 screenA606900Boundary14816 screenA606900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14784 screenA606900Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14816_14848 : List CellEndpoint := [
  ⟨3562795,3847705⟩,
  ⟨3562759,3847672⟩,
  ⟨3562722,3847639⟩,
  ⟨3562685,3847606⟩,
  ⟨3562648,3847573⟩,
  ⟨3562611,3847540⟩,
  ⟨3562574,3847506⟩,
  ⟨3562537,3847473⟩,
  ⟨3562500,3847440⟩,
  ⟨3562463,3847407⟩,
  ⟨3562426,3847374⟩,
  ⟨3562389,3847341⟩,
  ⟨3562353,3847308⟩,
  ⟨3562316,3847275⟩,
  ⟨3562279,3847242⟩,
  ⟨3562242,3847209⟩,
  ⟨3562205,3847176⟩,
  ⟨3562168,3847143⟩,
  ⟨3562131,3847110⟩,
  ⟨3562094,3847077⟩,
  ⟨3562057,3847044⟩,
  ⟨3562021,3847011⟩,
  ⟨3561984,3846978⟩,
  ⟨3561947,3846945⟩,
  ⟨3561910,3846912⟩,
  ⟨3561873,3846878⟩,
  ⟨3561836,3846845⟩,
  ⟨3561799,3846812⟩,
  ⟨3561762,3846779⟩,
  ⟨3561726,3846746⟩,
  ⟨3561689,3846713⟩,
  ⟨3561652,3846680⟩
]

theorem screenA606900Block14816_14848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14816 screenA606900Boundary14848 screenA606900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 14816 screenA606900Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows14336_14400 : List CellEndpoint := screenA606900Rows14336_14368++screenA606900Rows14368_14400
theorem screenA606900Block14336_14400 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary14400 screenA606900Rows14336_14400 :=
  screenA606900Block14336_14368.append screenA606900Block14368_14400

def screenA606900Rows14400_14464 : List CellEndpoint := screenA606900Rows14400_14432++screenA606900Rows14432_14464
theorem screenA606900Block14400_14464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14400 screenA606900Boundary14464 screenA606900Rows14400_14464 :=
  screenA606900Block14400_14432.append screenA606900Block14432_14464

def screenA606900Rows14336_14464 : List CellEndpoint := screenA606900Rows14336_14400++screenA606900Rows14400_14464
theorem screenA606900Block14336_14464 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary14464 screenA606900Rows14336_14464 :=
  screenA606900Block14336_14400.append screenA606900Block14400_14464

def screenA606900Rows14464_14528 : List CellEndpoint := screenA606900Rows14464_14496++screenA606900Rows14496_14528
theorem screenA606900Block14464_14528 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14464 screenA606900Boundary14528 screenA606900Rows14464_14528 :=
  screenA606900Block14464_14496.append screenA606900Block14496_14528

def screenA606900Rows14528_14592 : List CellEndpoint := screenA606900Rows14528_14560++screenA606900Rows14560_14592
theorem screenA606900Block14528_14592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14528 screenA606900Boundary14592 screenA606900Rows14528_14592 :=
  screenA606900Block14528_14560.append screenA606900Block14560_14592

def screenA606900Rows14464_14592 : List CellEndpoint := screenA606900Rows14464_14528++screenA606900Rows14528_14592
theorem screenA606900Block14464_14592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14464 screenA606900Boundary14592 screenA606900Rows14464_14592 :=
  screenA606900Block14464_14528.append screenA606900Block14528_14592

def screenA606900Rows14336_14592 : List CellEndpoint := screenA606900Rows14336_14464++screenA606900Rows14464_14592
theorem screenA606900Block14336_14592 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary14592 screenA606900Rows14336_14592 :=
  screenA606900Block14336_14464.append screenA606900Block14464_14592

def screenA606900Rows14592_14656 : List CellEndpoint := screenA606900Rows14592_14624++screenA606900Rows14624_14656
theorem screenA606900Block14592_14656 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14592 screenA606900Boundary14656 screenA606900Rows14592_14656 :=
  screenA606900Block14592_14624.append screenA606900Block14624_14656

def screenA606900Rows14656_14720 : List CellEndpoint := screenA606900Rows14656_14688++screenA606900Rows14688_14720
theorem screenA606900Block14656_14720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14656 screenA606900Boundary14720 screenA606900Rows14656_14720 :=
  screenA606900Block14656_14688.append screenA606900Block14688_14720

def screenA606900Rows14592_14720 : List CellEndpoint := screenA606900Rows14592_14656++screenA606900Rows14656_14720
theorem screenA606900Block14592_14720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14592 screenA606900Boundary14720 screenA606900Rows14592_14720 :=
  screenA606900Block14592_14656.append screenA606900Block14656_14720

def screenA606900Rows14720_14784 : List CellEndpoint := screenA606900Rows14720_14752++screenA606900Rows14752_14784
theorem screenA606900Block14720_14784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14720 screenA606900Boundary14784 screenA606900Rows14720_14784 :=
  screenA606900Block14720_14752.append screenA606900Block14752_14784

def screenA606900Rows14784_14848 : List CellEndpoint := screenA606900Rows14784_14816++screenA606900Rows14816_14848
theorem screenA606900Block14784_14848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14784 screenA606900Boundary14848 screenA606900Rows14784_14848 :=
  screenA606900Block14784_14816.append screenA606900Block14816_14848

def screenA606900Rows14720_14848 : List CellEndpoint := screenA606900Rows14720_14784++screenA606900Rows14784_14848
theorem screenA606900Block14720_14848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14720 screenA606900Boundary14848 screenA606900Rows14720_14848 :=
  screenA606900Block14720_14784.append screenA606900Block14784_14848

def screenA606900Rows14592_14848 : List CellEndpoint := screenA606900Rows14592_14720++screenA606900Rows14720_14848
theorem screenA606900Block14592_14848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14592 screenA606900Boundary14848 screenA606900Rows14592_14848 :=
  screenA606900Block14592_14720.append screenA606900Block14720_14848

def screenA606900Rows14336_14848 : List CellEndpoint := screenA606900Rows14336_14592++screenA606900Rows14592_14848
theorem screenA606900Block14336_14848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary14336 screenA606900Boundary14848 screenA606900Rows14336_14848 :=
  screenA606900Block14336_14592.append screenA606900Block14592_14848

end V8.RealModel.ScreenGrid
