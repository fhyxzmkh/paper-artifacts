import V8Math.ScreenA148300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA148300Rows14336_14368 : List CellEndpoint := [
  ⟨3167676,3485634⟩,
  ⟨3167633,3485597⟩,
  ⟨3167590,3485560⟩,
  ⟨3167547,3485523⟩,
  ⟨3167504,3485485⟩,
  ⟨3167461,3485448⟩,
  ⟨3167418,3485411⟩,
  ⟨3167375,3485373⟩,
  ⟨3167332,3485336⟩,
  ⟨3167289,3485299⟩,
  ⟨3167246,3485261⟩,
  ⟨3167203,3485224⟩,
  ⟨3167160,3485187⟩,
  ⟨3167117,3485149⟩,
  ⟨3167074,3485112⟩,
  ⟨3167032,3485075⟩,
  ⟨3166989,3485038⟩,
  ⟨3166946,3485000⟩,
  ⟨3166903,3484963⟩,
  ⟨3166860,3484926⟩,
  ⟨3166817,3484888⟩,
  ⟨3166774,3484851⟩,
  ⟨3166731,3484814⟩,
  ⟨3166688,3484777⟩,
  ⟨3166645,3484739⟩,
  ⟨3166602,3484702⟩,
  ⟨3166559,3484665⟩,
  ⟨3166516,3484628⟩,
  ⟨3166474,3484590⟩,
  ⟨3166431,3484553⟩,
  ⟨3166388,3484516⟩,
  ⟨3166345,3484479⟩
]

theorem screenA148300Block14336_14368 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary14368 screenA148300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14336 screenA148300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14368_14400 : List CellEndpoint := [
  ⟨3166302,3484441⟩,
  ⟨3166259,3484404⟩,
  ⟨3166216,3484367⟩,
  ⟨3166173,3484330⟩,
  ⟨3166130,3484292⟩,
  ⟨3166088,3484255⟩,
  ⟨3166045,3484218⟩,
  ⟨3166002,3484181⟩,
  ⟨3165959,3484143⟩,
  ⟨3165916,3484106⟩,
  ⟨3165873,3484069⟩,
  ⟨3165830,3484032⟩,
  ⟨3165787,3483994⟩,
  ⟨3165744,3483957⟩,
  ⟨3165702,3483920⟩,
  ⟨3165659,3483883⟩,
  ⟨3165616,3483846⟩,
  ⟨3165573,3483808⟩,
  ⟨3165530,3483771⟩,
  ⟨3165487,3483734⟩,
  ⟨3165444,3483697⟩,
  ⟨3165402,3483660⟩,
  ⟨3165359,3483622⟩,
  ⟨3165316,3483585⟩,
  ⟨3165273,3483548⟩,
  ⟨3165230,3483511⟩,
  ⟨3165187,3483474⟩,
  ⟨3165144,3483436⟩,
  ⟨3165102,3483399⟩,
  ⟨3165059,3483362⟩,
  ⟨3165016,3483325⟩,
  ⟨3164973,3483288⟩
]

theorem screenA148300Block14368_14400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14368 screenA148300Boundary14400 screenA148300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14368 screenA148300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14400_14432 : List CellEndpoint := [
  ⟨3164930,3483250⟩,
  ⟨3164887,3483213⟩,
  ⟨3164845,3483176⟩,
  ⟨3164802,3483139⟩,
  ⟨3164759,3483102⟩,
  ⟨3164716,3483065⟩,
  ⟨3164673,3483027⟩,
  ⟨3164631,3482990⟩,
  ⟨3164588,3482953⟩,
  ⟨3164545,3482916⟩,
  ⟨3164502,3482879⟩,
  ⟨3164459,3482842⟩,
  ⟨3164416,3482804⟩,
  ⟨3164374,3482767⟩,
  ⟨3164331,3482730⟩,
  ⟨3164288,3482693⟩,
  ⟨3164245,3482656⟩,
  ⟨3164203,3482619⟩,
  ⟨3164160,3482582⟩,
  ⟨3164117,3482544⟩,
  ⟨3164074,3482507⟩,
  ⟨3164031,3482470⟩,
  ⟨3163989,3482433⟩,
  ⟨3163946,3482396⟩,
  ⟨3163903,3482359⟩,
  ⟨3163860,3482322⟩,
  ⟨3163817,3482284⟩,
  ⟨3163775,3482247⟩,
  ⟨3163732,3482210⟩,
  ⟨3163689,3482173⟩,
  ⟨3163646,3482136⟩,
  ⟨3163604,3482099⟩
]

theorem screenA148300Block14400_14432 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14400 screenA148300Boundary14432 screenA148300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14400 screenA148300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14432_14464 : List CellEndpoint := [
  ⟨3163561,3482062⟩,
  ⟨3163518,3482025⟩,
  ⟨3163475,3481988⟩,
  ⟨3163433,3481950⟩,
  ⟨3163390,3481913⟩,
  ⟨3163347,3481876⟩,
  ⟨3163304,3481839⟩,
  ⟨3163262,3481802⟩,
  ⟨3163219,3481765⟩,
  ⟨3163176,3481728⟩,
  ⟨3163133,3481691⟩,
  ⟨3163091,3481654⟩,
  ⟨3163048,3481617⟩,
  ⟨3163005,3481580⟩,
  ⟨3162963,3481542⟩,
  ⟨3162920,3481505⟩,
  ⟨3162877,3481468⟩,
  ⟨3162834,3481431⟩,
  ⟨3162792,3481394⟩,
  ⟨3162749,3481357⟩,
  ⟨3162706,3481320⟩,
  ⟨3162663,3481283⟩,
  ⟨3162621,3481246⟩,
  ⟨3162578,3481209⟩,
  ⟨3162535,3481172⟩,
  ⟨3162493,3481135⟩,
  ⟨3162450,3481098⟩,
  ⟨3162407,3481061⟩,
  ⟨3162365,3481024⟩,
  ⟨3162322,3480987⟩,
  ⟨3162279,3480950⟩,
  ⟨3162236,3480912⟩
]

theorem screenA148300Block14432_14464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14432 screenA148300Boundary14464 screenA148300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14432 screenA148300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14464_14496 : List CellEndpoint := [
  ⟨3162194,3480875⟩,
  ⟨3162151,3480838⟩,
  ⟨3162108,3480801⟩,
  ⟨3162066,3480764⟩,
  ⟨3162023,3480727⟩,
  ⟨3161980,3480690⟩,
  ⟨3161938,3480653⟩,
  ⟨3161895,3480616⟩,
  ⟨3161852,3480579⟩,
  ⟨3161810,3480542⟩,
  ⟨3161767,3480505⟩,
  ⟨3161724,3480468⟩,
  ⟨3161682,3480431⟩,
  ⟨3161639,3480394⟩,
  ⟨3161596,3480357⟩,
  ⟨3161554,3480320⟩,
  ⟨3161511,3480283⟩,
  ⟨3161468,3480246⟩,
  ⟨3161426,3480209⟩,
  ⟨3161383,3480172⟩,
  ⟨3161340,3480135⟩,
  ⟨3161298,3480098⟩,
  ⟨3161255,3480061⟩,
  ⟨3161212,3480024⟩,
  ⟨3161170,3479987⟩,
  ⟨3161127,3479950⟩,
  ⟨3161084,3479913⟩,
  ⟨3161042,3479876⟩,
  ⟨3160999,3479839⟩,
  ⟨3160957,3479802⟩,
  ⟨3160914,3479765⟩,
  ⟨3160871,3479728⟩
]

theorem screenA148300Block14464_14496 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14464 screenA148300Boundary14496 screenA148300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14464 screenA148300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14496_14528 : List CellEndpoint := [
  ⟨3160829,3479691⟩,
  ⟨3160786,3479654⟩,
  ⟨3160743,3479617⟩,
  ⟨3160701,3479580⟩,
  ⟨3160658,3479544⟩,
  ⟨3160616,3479507⟩,
  ⟨3160573,3479470⟩,
  ⟨3160530,3479433⟩,
  ⟨3160488,3479396⟩,
  ⟨3160445,3479359⟩,
  ⟨3160403,3479322⟩,
  ⟨3160360,3479285⟩,
  ⟨3160317,3479248⟩,
  ⟨3160275,3479211⟩,
  ⟨3160232,3479174⟩,
  ⟨3160190,3479137⟩,
  ⟨3160147,3479100⟩,
  ⟨3160104,3479063⟩,
  ⟨3160062,3479026⟩,
  ⟨3160019,3478989⟩,
  ⟨3159977,3478952⟩,
  ⟨3159934,3478916⟩,
  ⟨3159892,3478879⟩,
  ⟨3159849,3478842⟩,
  ⟨3159806,3478805⟩,
  ⟨3159764,3478768⟩,
  ⟨3159721,3478731⟩,
  ⟨3159679,3478694⟩,
  ⟨3159636,3478657⟩,
  ⟨3159594,3478620⟩,
  ⟨3159551,3478583⟩,
  ⟨3159509,3478546⟩
]

theorem screenA148300Block14496_14528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14496 screenA148300Boundary14528 screenA148300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14496 screenA148300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14528_14560 : List CellEndpoint := [
  ⟨3159466,3478510⟩,
  ⟨3159423,3478473⟩,
  ⟨3159381,3478436⟩,
  ⟨3159338,3478399⟩,
  ⟨3159296,3478362⟩,
  ⟨3159253,3478325⟩,
  ⟨3159211,3478288⟩,
  ⟨3159168,3478251⟩,
  ⟨3159126,3478214⟩,
  ⟨3159083,3478178⟩,
  ⟨3159041,3478141⟩,
  ⟨3158998,3478104⟩,
  ⟨3158956,3478067⟩,
  ⟨3158913,3478030⟩,
  ⟨3158870,3477993⟩,
  ⟨3158828,3477956⟩,
  ⟨3158785,3477920⟩,
  ⟨3158743,3477883⟩,
  ⟨3158700,3477846⟩,
  ⟨3158658,3477809⟩,
  ⟨3158615,3477772⟩,
  ⟨3158573,3477735⟩,
  ⟨3158530,3477698⟩,
  ⟨3158488,3477662⟩,
  ⟨3158445,3477625⟩,
  ⟨3158403,3477588⟩,
  ⟨3158360,3477551⟩,
  ⟨3158318,3477514⟩,
  ⟨3158275,3477477⟩,
  ⟨3158233,3477440⟩,
  ⟨3158190,3477404⟩,
  ⟨3158148,3477367⟩
]

theorem screenA148300Block14528_14560 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14528 screenA148300Boundary14560 screenA148300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14528 screenA148300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14560_14592 : List CellEndpoint := [
  ⟨3158105,3477330⟩,
  ⟨3158063,3477293⟩,
  ⟨3158020,3477256⟩,
  ⟨3157978,3477220⟩,
  ⟨3157935,3477183⟩,
  ⟨3157893,3477146⟩,
  ⟨3157850,3477109⟩,
  ⟨3157808,3477072⟩,
  ⟨3157765,3477035⟩,
  ⟨3157723,3476999⟩,
  ⟨3157681,3476962⟩,
  ⟨3157638,3476925⟩,
  ⟨3157596,3476888⟩,
  ⟨3157553,3476851⟩,
  ⟨3157511,3476815⟩,
  ⟨3157468,3476778⟩,
  ⟨3157426,3476741⟩,
  ⟨3157383,3476704⟩,
  ⟨3157341,3476667⟩,
  ⟨3157298,3476631⟩,
  ⟨3157256,3476594⟩,
  ⟨3157214,3476557⟩,
  ⟨3157171,3476520⟩,
  ⟨3157129,3476484⟩,
  ⟨3157086,3476447⟩,
  ⟨3157044,3476410⟩,
  ⟨3157001,3476373⟩,
  ⟨3156959,3476336⟩,
  ⟨3156916,3476300⟩,
  ⟨3156874,3476263⟩,
  ⟨3156832,3476226⟩,
  ⟨3156789,3476189⟩
]

theorem screenA148300Block14560_14592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14560 screenA148300Boundary14592 screenA148300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14560 screenA148300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14592_14624 : List CellEndpoint := [
  ⟨3156747,3476153⟩,
  ⟨3156704,3476116⟩,
  ⟨3156662,3476079⟩,
  ⟨3156620,3476042⟩,
  ⟨3156577,3476006⟩,
  ⟨3156535,3475969⟩,
  ⟨3156492,3475932⟩,
  ⟨3156450,3475895⟩,
  ⟨3156407,3475859⟩,
  ⟨3156365,3475822⟩,
  ⟨3156323,3475785⟩,
  ⟨3156280,3475748⟩,
  ⟨3156238,3475712⟩,
  ⟨3156195,3475675⟩,
  ⟨3156153,3475638⟩,
  ⟨3156111,3475602⟩,
  ⟨3156068,3475565⟩,
  ⟨3156026,3475528⟩,
  ⟨3155984,3475491⟩,
  ⟨3155941,3475455⟩,
  ⟨3155899,3475418⟩,
  ⟨3155856,3475381⟩,
  ⟨3155814,3475345⟩,
  ⟨3155772,3475308⟩,
  ⟨3155729,3475271⟩,
  ⟨3155687,3475234⟩,
  ⟨3155645,3475198⟩,
  ⟨3155602,3475161⟩,
  ⟨3155560,3475124⟩,
  ⟨3155517,3475088⟩,
  ⟨3155475,3475051⟩,
  ⟨3155433,3475014⟩
]

theorem screenA148300Block14592_14624 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14592 screenA148300Boundary14624 screenA148300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14592 screenA148300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14624_14656 : List CellEndpoint := [
  ⟨3155390,3474978⟩,
  ⟨3155348,3474941⟩,
  ⟨3155306,3474904⟩,
  ⟨3155263,3474868⟩,
  ⟨3155221,3474831⟩,
  ⟨3155179,3474794⟩,
  ⟨3155136,3474758⟩,
  ⟨3155094,3474721⟩,
  ⟨3155052,3474684⟩,
  ⟨3155009,3474648⟩,
  ⟨3154967,3474611⟩,
  ⟨3154925,3474574⟩,
  ⟨3154882,3474538⟩,
  ⟨3154840,3474501⟩,
  ⟨3154798,3474464⟩,
  ⟨3154755,3474428⟩,
  ⟨3154713,3474391⟩,
  ⟨3154671,3474354⟩,
  ⟨3154628,3474318⟩,
  ⟨3154586,3474281⟩,
  ⟨3154544,3474244⟩,
  ⟨3154501,3474208⟩,
  ⟨3154459,3474171⟩,
  ⟨3154417,3474134⟩,
  ⟨3154375,3474098⟩,
  ⟨3154332,3474061⟩,
  ⟨3154290,3474024⟩,
  ⟨3154248,3473988⟩,
  ⟨3154205,3473951⟩,
  ⟨3154163,3473915⟩,
  ⟨3154121,3473878⟩,
  ⟨3154078,3473841⟩
]

theorem screenA148300Block14624_14656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14624 screenA148300Boundary14656 screenA148300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14624 screenA148300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14656_14688 : List CellEndpoint := [
  ⟨3154036,3473805⟩,
  ⟨3153994,3473768⟩,
  ⟨3153952,3473731⟩,
  ⟨3153909,3473695⟩,
  ⟨3153867,3473658⟩,
  ⟨3153825,3473622⟩,
  ⟨3153782,3473585⟩,
  ⟨3153740,3473548⟩,
  ⟨3153698,3473512⟩,
  ⟨3153656,3473475⟩,
  ⟨3153613,3473439⟩,
  ⟨3153571,3473402⟩,
  ⟨3153529,3473365⟩,
  ⟨3153487,3473329⟩,
  ⟨3153444,3473292⟩,
  ⟨3153402,3473256⟩,
  ⟨3153360,3473219⟩,
  ⟨3153318,3473183⟩,
  ⟨3153275,3473146⟩,
  ⟨3153233,3473109⟩,
  ⟨3153191,3473073⟩,
  ⟨3153149,3473036⟩,
  ⟨3153106,3473000⟩,
  ⟨3153064,3472963⟩,
  ⟨3153022,3472927⟩,
  ⟨3152980,3472890⟩,
  ⟨3152937,3472853⟩,
  ⟨3152895,3472817⟩,
  ⟨3152853,3472780⟩,
  ⟨3152811,3472744⟩,
  ⟨3152769,3472707⟩,
  ⟨3152726,3472671⟩
]

theorem screenA148300Block14656_14688 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14656 screenA148300Boundary14688 screenA148300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14656 screenA148300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14688_14720 : List CellEndpoint := [
  ⟨3152684,3472634⟩,
  ⟨3152642,3472598⟩,
  ⟨3152600,3472561⟩,
  ⟨3152557,3472524⟩,
  ⟨3152515,3472488⟩,
  ⟨3152473,3472451⟩,
  ⟨3152431,3472415⟩,
  ⟨3152389,3472378⟩,
  ⟨3152346,3472342⟩,
  ⟨3152304,3472305⟩,
  ⟨3152262,3472269⟩,
  ⟨3152220,3472232⟩,
  ⟨3152178,3472196⟩,
  ⟨3152136,3472159⟩,
  ⟨3152093,3472123⟩,
  ⟨3152051,3472086⟩,
  ⟨3152009,3472050⟩,
  ⟨3151967,3472013⟩,
  ⟨3151925,3471977⟩,
  ⟨3151882,3471940⟩,
  ⟨3151840,3471904⟩,
  ⟨3151798,3471867⟩,
  ⟨3151756,3471831⟩,
  ⟨3151714,3471794⟩,
  ⟨3151672,3471758⟩,
  ⟨3151629,3471721⟩,
  ⟨3151587,3471685⟩,
  ⟨3151545,3471648⟩,
  ⟨3151503,3471612⟩,
  ⟨3151461,3471575⟩,
  ⟨3151419,3471539⟩,
  ⟨3151376,3471502⟩
]

theorem screenA148300Block14688_14720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14688 screenA148300Boundary14720 screenA148300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14688 screenA148300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14720_14752 : List CellEndpoint := [
  ⟨3151334,3471466⟩,
  ⟨3151292,3471429⟩,
  ⟨3151250,3471393⟩,
  ⟨3151208,3471356⟩,
  ⟨3151166,3471320⟩,
  ⟨3151123,3471283⟩,
  ⟨3151081,3471247⟩,
  ⟨3151039,3471210⟩,
  ⟨3150997,3471174⟩,
  ⟨3150955,3471137⟩,
  ⟨3150913,3471101⟩,
  ⟨3150871,3471064⟩,
  ⟨3150829,3471028⟩,
  ⟨3150786,3470992⟩,
  ⟨3150744,3470955⟩,
  ⟨3150702,3470919⟩,
  ⟨3150660,3470882⟩,
  ⟨3150618,3470846⟩,
  ⟨3150576,3470809⟩,
  ⟨3150534,3470773⟩,
  ⟨3150492,3470736⟩,
  ⟨3150449,3470700⟩,
  ⟨3150407,3470664⟩,
  ⟨3150365,3470627⟩,
  ⟨3150323,3470591⟩,
  ⟨3150281,3470554⟩,
  ⟨3150239,3470518⟩,
  ⟨3150197,3470481⟩,
  ⟨3150155,3470445⟩,
  ⟨3150113,3470409⟩,
  ⟨3150070,3470372⟩,
  ⟨3150028,3470336⟩
]

theorem screenA148300Block14720_14752 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14720 screenA148300Boundary14752 screenA148300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14720 screenA148300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14752_14784 : List CellEndpoint := [
  ⟨3149986,3470299⟩,
  ⟨3149944,3470263⟩,
  ⟨3149902,3470227⟩,
  ⟨3149860,3470190⟩,
  ⟨3149818,3470154⟩,
  ⟨3149776,3470117⟩,
  ⟨3149734,3470081⟩,
  ⟨3149692,3470045⟩,
  ⟨3149650,3470008⟩,
  ⟨3149608,3469972⟩,
  ⟨3149565,3469935⟩,
  ⟨3149523,3469899⟩,
  ⟨3149481,3469863⟩,
  ⟨3149439,3469826⟩,
  ⟨3149397,3469790⟩,
  ⟨3149355,3469753⟩,
  ⟨3149313,3469717⟩,
  ⟨3149271,3469681⟩,
  ⟨3149229,3469644⟩,
  ⟨3149187,3469608⟩,
  ⟨3149145,3469572⟩,
  ⟨3149103,3469535⟩,
  ⟨3149061,3469499⟩,
  ⟨3149019,3469462⟩,
  ⟨3148977,3469426⟩,
  ⟨3148935,3469390⟩,
  ⟨3148893,3469353⟩,
  ⟨3148851,3469317⟩,
  ⟨3148809,3469281⟩,
  ⟨3148767,3469244⟩,
  ⟨3148725,3469208⟩,
  ⟨3148682,3469172⟩
]

theorem screenA148300Block14752_14784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14752 screenA148300Boundary14784 screenA148300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14752 screenA148300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14784_14816 : List CellEndpoint := [
  ⟨3148640,3469135⟩,
  ⟨3148598,3469099⟩,
  ⟨3148556,3469063⟩,
  ⟨3148514,3469026⟩,
  ⟨3148472,3468990⟩,
  ⟨3148430,3468954⟩,
  ⟨3148388,3468917⟩,
  ⟨3148346,3468881⟩,
  ⟨3148304,3468845⟩,
  ⟨3148262,3468808⟩,
  ⟨3148220,3468772⟩,
  ⟨3148178,3468736⟩,
  ⟨3148136,3468699⟩,
  ⟨3148094,3468663⟩,
  ⟨3148052,3468627⟩,
  ⟨3148010,3468590⟩,
  ⟨3147968,3468554⟩,
  ⟨3147926,3468518⟩,
  ⟨3147884,3468481⟩,
  ⟨3147842,3468445⟩,
  ⟨3147800,3468409⟩,
  ⟨3147758,3468373⟩,
  ⟨3147716,3468336⟩,
  ⟨3147675,3468300⟩,
  ⟨3147633,3468264⟩,
  ⟨3147591,3468227⟩,
  ⟨3147549,3468191⟩,
  ⟨3147507,3468155⟩,
  ⟨3147465,3468118⟩,
  ⟨3147423,3468082⟩,
  ⟨3147381,3468046⟩,
  ⟨3147339,3468010⟩
]

theorem screenA148300Block14784_14816 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14784 screenA148300Boundary14816 screenA148300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14784 screenA148300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14816_14848 : List CellEndpoint := [
  ⟨3147297,3467973⟩,
  ⟨3147255,3467937⟩,
  ⟨3147213,3467901⟩,
  ⟨3147171,3467865⟩,
  ⟨3147129,3467828⟩,
  ⟨3147087,3467792⟩,
  ⟨3147045,3467756⟩,
  ⟨3147003,3467719⟩,
  ⟨3146961,3467683⟩,
  ⟨3146919,3467647⟩,
  ⟨3146877,3467611⟩,
  ⟨3146835,3467574⟩,
  ⟨3146794,3467538⟩,
  ⟨3146752,3467502⟩,
  ⟨3146710,3467466⟩,
  ⟨3146668,3467429⟩,
  ⟨3146626,3467393⟩,
  ⟨3146584,3467357⟩,
  ⟨3146542,3467321⟩,
  ⟨3146500,3467284⟩,
  ⟨3146458,3467248⟩,
  ⟨3146416,3467212⟩,
  ⟨3146374,3467176⟩,
  ⟨3146332,3467140⟩,
  ⟨3146291,3467103⟩,
  ⟨3146249,3467067⟩,
  ⟨3146207,3467031⟩,
  ⟨3146165,3466995⟩,
  ⟨3146123,3466958⟩,
  ⟨3146081,3466922⟩,
  ⟨3146039,3466886⟩,
  ⟨3145997,3466850⟩
]

theorem screenA148300Block14816_14848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14816 screenA148300Boundary14848 screenA148300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 113000 100 92 1900000 14816 screenA148300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA148300Rows14336_14400 : List CellEndpoint := screenA148300Rows14336_14368++screenA148300Rows14368_14400
theorem screenA148300Block14336_14400 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary14400 screenA148300Rows14336_14400 :=
  screenA148300Block14336_14368.append screenA148300Block14368_14400

def screenA148300Rows14400_14464 : List CellEndpoint := screenA148300Rows14400_14432++screenA148300Rows14432_14464
theorem screenA148300Block14400_14464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14400 screenA148300Boundary14464 screenA148300Rows14400_14464 :=
  screenA148300Block14400_14432.append screenA148300Block14432_14464

def screenA148300Rows14336_14464 : List CellEndpoint := screenA148300Rows14336_14400++screenA148300Rows14400_14464
theorem screenA148300Block14336_14464 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary14464 screenA148300Rows14336_14464 :=
  screenA148300Block14336_14400.append screenA148300Block14400_14464

def screenA148300Rows14464_14528 : List CellEndpoint := screenA148300Rows14464_14496++screenA148300Rows14496_14528
theorem screenA148300Block14464_14528 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14464 screenA148300Boundary14528 screenA148300Rows14464_14528 :=
  screenA148300Block14464_14496.append screenA148300Block14496_14528

def screenA148300Rows14528_14592 : List CellEndpoint := screenA148300Rows14528_14560++screenA148300Rows14560_14592
theorem screenA148300Block14528_14592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14528 screenA148300Boundary14592 screenA148300Rows14528_14592 :=
  screenA148300Block14528_14560.append screenA148300Block14560_14592

def screenA148300Rows14464_14592 : List CellEndpoint := screenA148300Rows14464_14528++screenA148300Rows14528_14592
theorem screenA148300Block14464_14592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14464 screenA148300Boundary14592 screenA148300Rows14464_14592 :=
  screenA148300Block14464_14528.append screenA148300Block14528_14592

def screenA148300Rows14336_14592 : List CellEndpoint := screenA148300Rows14336_14464++screenA148300Rows14464_14592
theorem screenA148300Block14336_14592 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary14592 screenA148300Rows14336_14592 :=
  screenA148300Block14336_14464.append screenA148300Block14464_14592

def screenA148300Rows14592_14656 : List CellEndpoint := screenA148300Rows14592_14624++screenA148300Rows14624_14656
theorem screenA148300Block14592_14656 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14592 screenA148300Boundary14656 screenA148300Rows14592_14656 :=
  screenA148300Block14592_14624.append screenA148300Block14624_14656

def screenA148300Rows14656_14720 : List CellEndpoint := screenA148300Rows14656_14688++screenA148300Rows14688_14720
theorem screenA148300Block14656_14720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14656 screenA148300Boundary14720 screenA148300Rows14656_14720 :=
  screenA148300Block14656_14688.append screenA148300Block14688_14720

def screenA148300Rows14592_14720 : List CellEndpoint := screenA148300Rows14592_14656++screenA148300Rows14656_14720
theorem screenA148300Block14592_14720 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14592 screenA148300Boundary14720 screenA148300Rows14592_14720 :=
  screenA148300Block14592_14656.append screenA148300Block14656_14720

def screenA148300Rows14720_14784 : List CellEndpoint := screenA148300Rows14720_14752++screenA148300Rows14752_14784
theorem screenA148300Block14720_14784 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14720 screenA148300Boundary14784 screenA148300Rows14720_14784 :=
  screenA148300Block14720_14752.append screenA148300Block14752_14784

def screenA148300Rows14784_14848 : List CellEndpoint := screenA148300Rows14784_14816++screenA148300Rows14816_14848
theorem screenA148300Block14784_14848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14784 screenA148300Boundary14848 screenA148300Rows14784_14848 :=
  screenA148300Block14784_14816.append screenA148300Block14816_14848

def screenA148300Rows14720_14848 : List CellEndpoint := screenA148300Rows14720_14784++screenA148300Rows14784_14848
theorem screenA148300Block14720_14848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14720 screenA148300Boundary14848 screenA148300Rows14720_14848 :=
  screenA148300Block14720_14784.append screenA148300Block14784_14848

def screenA148300Rows14592_14848 : List CellEndpoint := screenA148300Rows14592_14720++screenA148300Rows14720_14848
theorem screenA148300Block14592_14848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14592 screenA148300Boundary14848 screenA148300Rows14592_14848 :=
  screenA148300Block14592_14720.append screenA148300Block14720_14848

def screenA148300Rows14336_14848 : List CellEndpoint := screenA148300Rows14336_14592++screenA148300Rows14592_14848
theorem screenA148300Block14336_14848 : GridCertificateBlock screenA148300Parameters screenA148300Boundary14336 screenA148300Boundary14848 screenA148300Rows14336_14848 :=
  screenA148300Block14336_14592.append screenA148300Block14592_14848

end V8.RealModel.ScreenGrid
