import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows10240_10272 : List CellEndpoint := [
  ⟨3351989,3647755⟩,
  ⟨3351934,3647705⟩,
  ⟨3351878,3647654⟩,
  ⟨3351823,3647604⟩,
  ⟨3351768,3647554⟩,
  ⟨3351713,3647504⟩,
  ⟨3351657,3647454⟩,
  ⟨3351602,3647403⟩,
  ⟨3351547,3647353⟩,
  ⟨3351492,3647303⟩,
  ⟨3351436,3647253⟩,
  ⟨3351381,3647203⟩,
  ⟨3351326,3647153⟩,
  ⟨3351271,3647103⟩,
  ⟨3351216,3647052⟩,
  ⟨3351160,3647002⟩,
  ⟨3351105,3646952⟩,
  ⟨3351050,3646902⟩,
  ⟨3350995,3646852⟩,
  ⟨3350940,3646802⟩,
  ⟨3350884,3646752⟩,
  ⟨3350829,3646702⟩,
  ⟨3350774,3646651⟩,
  ⟨3350719,3646601⟩,
  ⟨3350664,3646551⟩,
  ⟨3350609,3646501⟩,
  ⟨3350553,3646451⟩,
  ⟨3350498,3646401⟩,
  ⟨3350443,3646351⟩,
  ⟨3350388,3646301⟩,
  ⟨3350333,3646251⟩,
  ⟨3350278,3646201⟩
]

theorem screenA142000Block10240_10272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary10272 screenA142000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10240 screenA142000Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10272_10304 : List CellEndpoint := [
  ⟨3350223,3646151⟩,
  ⟨3350167,3646101⟩,
  ⟨3350112,3646051⟩,
  ⟨3350057,3646000⟩,
  ⟨3350002,3645950⟩,
  ⟨3349947,3645900⟩,
  ⟨3349892,3645850⟩,
  ⟨3349837,3645800⟩,
  ⟨3349782,3645750⟩,
  ⟨3349727,3645700⟩,
  ⟨3349671,3645650⟩,
  ⟨3349616,3645600⟩,
  ⟨3349561,3645550⟩,
  ⟨3349506,3645500⟩,
  ⟨3349451,3645450⟩,
  ⟨3349396,3645400⟩,
  ⟨3349341,3645350⟩,
  ⟨3349286,3645300⟩,
  ⟨3349231,3645250⟩,
  ⟨3349176,3645200⟩,
  ⟨3349121,3645150⟩,
  ⟨3349066,3645100⟩,
  ⟨3349011,3645050⟩,
  ⟨3348956,3645000⟩,
  ⟨3348901,3644950⟩,
  ⟨3348846,3644900⟩,
  ⟨3348791,3644851⟩,
  ⟨3348736,3644801⟩,
  ⟨3348681,3644751⟩,
  ⟨3348626,3644701⟩,
  ⟨3348571,3644651⟩,
  ⟨3348516,3644601⟩
]

theorem screenA142000Block10272_10304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10272 screenA142000Boundary10304 screenA142000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10272 screenA142000Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10304_10336 : List CellEndpoint := [
  ⟨3348461,3644551⟩,
  ⟨3348406,3644501⟩,
  ⟨3348351,3644451⟩,
  ⟨3348296,3644401⟩,
  ⟨3348241,3644351⟩,
  ⟨3348186,3644301⟩,
  ⟨3348131,3644251⟩,
  ⟨3348076,3644202⟩,
  ⟨3348021,3644152⟩,
  ⟨3347966,3644102⟩,
  ⟨3347911,3644052⟩,
  ⟨3347856,3644002⟩,
  ⟨3347801,3643952⟩,
  ⟨3347746,3643902⟩,
  ⟨3347691,3643852⟩,
  ⟨3347636,3643803⟩,
  ⟨3347581,3643753⟩,
  ⟨3347526,3643703⟩,
  ⟨3347471,3643653⟩,
  ⟨3347416,3643603⟩,
  ⟨3347361,3643553⟩,
  ⟨3347306,3643503⟩,
  ⟨3347252,3643454⟩,
  ⟨3347197,3643404⟩,
  ⟨3347142,3643354⟩,
  ⟨3347087,3643304⟩,
  ⟨3347032,3643254⟩,
  ⟨3346977,3643205⟩,
  ⟨3346922,3643155⟩,
  ⟨3346867,3643105⟩,
  ⟨3346812,3643055⟩,
  ⟨3346757,3643005⟩
]

theorem screenA142000Block10304_10336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10304 screenA142000Boundary10336 screenA142000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10304 screenA142000Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10336_10368 : List CellEndpoint := [
  ⟨3346703,3642956⟩,
  ⟨3346648,3642906⟩,
  ⟨3346593,3642856⟩,
  ⟨3346538,3642806⟩,
  ⟨3346483,3642756⟩,
  ⟨3346428,3642707⟩,
  ⟨3346373,3642657⟩,
  ⟨3346319,3642607⟩,
  ⟨3346264,3642557⟩,
  ⟨3346209,3642508⟩,
  ⟨3346154,3642458⟩,
  ⟨3346099,3642408⟩,
  ⟨3346045,3642358⟩,
  ⟨3345990,3642309⟩,
  ⟨3345935,3642259⟩,
  ⟨3345880,3642209⟩,
  ⟨3345825,3642159⟩,
  ⟨3345770,3642110⟩,
  ⟨3345716,3642060⟩,
  ⟨3345661,3642010⟩,
  ⟨3345606,3641961⟩,
  ⟨3345551,3641911⟩,
  ⟨3345497,3641861⟩,
  ⟨3345442,3641812⟩,
  ⟨3345387,3641762⟩,
  ⟨3345332,3641712⟩,
  ⟨3345277,3641662⟩,
  ⟨3345223,3641613⟩,
  ⟨3345168,3641563⟩,
  ⟨3345113,3641513⟩,
  ⟨3345058,3641464⟩,
  ⟨3345004,3641414⟩
]

theorem screenA142000Block10336_10368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10336 screenA142000Boundary10368 screenA142000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10336 screenA142000Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10368_10400 : List CellEndpoint := [
  ⟨3344949,3641364⟩,
  ⟨3344894,3641315⟩,
  ⟨3344840,3641265⟩,
  ⟨3344785,3641216⟩,
  ⟨3344730,3641166⟩,
  ⟨3344675,3641116⟩,
  ⟨3344621,3641067⟩,
  ⟨3344566,3641017⟩,
  ⟨3344511,3640967⟩,
  ⟨3344457,3640918⟩,
  ⟨3344402,3640868⟩,
  ⟨3344347,3640819⟩,
  ⟨3344292,3640769⟩,
  ⟨3344238,3640719⟩,
  ⟨3344183,3640670⟩,
  ⟨3344128,3640620⟩,
  ⟨3344074,3640571⟩,
  ⟨3344019,3640521⟩,
  ⟨3343964,3640471⟩,
  ⟨3343910,3640422⟩,
  ⟨3343855,3640372⟩,
  ⟨3343801,3640323⟩,
  ⟨3343746,3640273⟩,
  ⟨3343691,3640224⟩,
  ⟨3343637,3640174⟩,
  ⟨3343582,3640124⟩,
  ⟨3343527,3640075⟩,
  ⟨3343473,3640025⟩,
  ⟨3343418,3639976⟩,
  ⟨3343364,3639926⟩,
  ⟨3343309,3639877⟩,
  ⟨3343254,3639827⟩
]

theorem screenA142000Block10368_10400 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10368 screenA142000Boundary10400 screenA142000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10368 screenA142000Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10400_10432 : List CellEndpoint := [
  ⟨3343200,3639778⟩,
  ⟨3343145,3639728⟩,
  ⟨3343091,3639679⟩,
  ⟨3343036,3639629⟩,
  ⟨3342981,3639580⟩,
  ⟨3342927,3639530⟩,
  ⟨3342872,3639481⟩,
  ⟨3342818,3639431⟩,
  ⟨3342763,3639382⟩,
  ⟨3342709,3639332⟩,
  ⟨3342654,3639283⟩,
  ⟨3342599,3639233⟩,
  ⟨3342545,3639184⟩,
  ⟨3342490,3639134⟩,
  ⟨3342436,3639085⟩,
  ⟨3342381,3639035⟩,
  ⟨3342327,3638986⟩,
  ⟨3342272,3638936⟩,
  ⟨3342218,3638887⟩,
  ⟨3342163,3638838⟩,
  ⟨3342109,3638788⟩,
  ⟨3342054,3638739⟩,
  ⟨3342000,3638689⟩,
  ⟨3341945,3638640⟩,
  ⟨3341891,3638590⟩,
  ⟨3341836,3638541⟩,
  ⟨3341782,3638492⟩,
  ⟨3341727,3638442⟩,
  ⟨3341673,3638393⟩,
  ⟨3341618,3638343⟩,
  ⟨3341564,3638294⟩,
  ⟨3341509,3638245⟩
]

theorem screenA142000Block10400_10432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10400 screenA142000Boundary10432 screenA142000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10400 screenA142000Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10432_10464 : List CellEndpoint := [
  ⟨3341455,3638195⟩,
  ⟨3341400,3638146⟩,
  ⟨3341346,3638096⟩,
  ⟨3341291,3638047⟩,
  ⟨3341237,3637998⟩,
  ⟨3341182,3637948⟩,
  ⟨3341128,3637899⟩,
  ⟨3341073,3637850⟩,
  ⟨3341019,3637800⟩,
  ⟨3340965,3637751⟩,
  ⟨3340910,3637702⟩,
  ⟨3340856,3637652⟩,
  ⟨3340801,3637603⟩,
  ⟨3340747,3637553⟩,
  ⟨3340692,3637504⟩,
  ⟨3340638,3637455⟩,
  ⟨3340584,3637406⟩,
  ⟨3340529,3637356⟩,
  ⟨3340475,3637307⟩,
  ⟨3340420,3637258⟩,
  ⟨3340366,3637208⟩,
  ⟨3340312,3637159⟩,
  ⟨3340257,3637110⟩,
  ⟨3340203,3637060⟩,
  ⟨3340148,3637011⟩,
  ⟨3340094,3636962⟩,
  ⟨3340040,3636913⟩,
  ⟨3339985,3636863⟩,
  ⟨3339931,3636814⟩,
  ⟨3339877,3636765⟩,
  ⟨3339822,3636715⟩,
  ⟨3339768,3636666⟩
]

theorem screenA142000Block10432_10464 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10432 screenA142000Boundary10464 screenA142000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10432 screenA142000Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10464_10496 : List CellEndpoint := [
  ⟨3339714,3636617⟩,
  ⟨3339659,3636568⟩,
  ⟨3339605,3636518⟩,
  ⟨3339550,3636469⟩,
  ⟨3339496,3636420⟩,
  ⟨3339442,3636371⟩,
  ⟨3339388,3636321⟩,
  ⟨3339333,3636272⟩,
  ⟨3339279,3636223⟩,
  ⟨3339225,3636174⟩,
  ⟨3339170,3636125⟩,
  ⟨3339116,3636075⟩,
  ⟨3339062,3636026⟩,
  ⟨3339007,3635977⟩,
  ⟨3338953,3635928⟩,
  ⟨3338899,3635879⟩,
  ⟨3338845,3635829⟩,
  ⟨3338790,3635780⟩,
  ⟨3338736,3635731⟩,
  ⟨3338682,3635682⟩,
  ⟨3338627,3635633⟩,
  ⟨3338573,3635583⟩,
  ⟨3338519,3635534⟩,
  ⟨3338465,3635485⟩,
  ⟨3338410,3635436⟩,
  ⟨3338356,3635387⟩,
  ⟨3338302,3635338⟩,
  ⟨3338248,3635289⟩,
  ⟨3338194,3635239⟩,
  ⟨3338139,3635190⟩,
  ⟨3338085,3635141⟩,
  ⟨3338031,3635092⟩
]

theorem screenA142000Block10464_10496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10464 screenA142000Boundary10496 screenA142000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10464 screenA142000Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10496_10528 : List CellEndpoint := [
  ⟨3337977,3635043⟩,
  ⟨3337922,3634994⟩,
  ⟨3337868,3634945⟩,
  ⟨3337814,3634895⟩,
  ⟨3337760,3634846⟩,
  ⟨3337706,3634797⟩,
  ⟨3337651,3634748⟩,
  ⟨3337597,3634699⟩,
  ⟨3337543,3634650⟩,
  ⟨3337489,3634601⟩,
  ⟨3337435,3634552⟩,
  ⟨3337381,3634503⟩,
  ⟨3337326,3634454⟩,
  ⟨3337272,3634405⟩,
  ⟨3337218,3634356⟩,
  ⟨3337164,3634306⟩,
  ⟨3337110,3634257⟩,
  ⟨3337056,3634208⟩,
  ⟨3337002,3634159⟩,
  ⟨3336947,3634110⟩,
  ⟨3336893,3634061⟩,
  ⟨3336839,3634012⟩,
  ⟨3336785,3633963⟩,
  ⟨3336731,3633914⟩,
  ⟨3336677,3633865⟩,
  ⟨3336623,3633816⟩,
  ⟨3336568,3633767⟩,
  ⟨3336514,3633718⟩,
  ⟨3336460,3633669⟩,
  ⟨3336406,3633620⟩,
  ⟨3336352,3633571⟩,
  ⟨3336298,3633522⟩
]

theorem screenA142000Block10496_10528 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10496 screenA142000Boundary10528 screenA142000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10496 screenA142000Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10528_10560 : List CellEndpoint := [
  ⟨3336244,3633473⟩,
  ⟨3336190,3633424⟩,
  ⟨3336136,3633375⟩,
  ⟨3336082,3633326⟩,
  ⟨3336028,3633277⟩,
  ⟨3335974,3633228⟩,
  ⟨3335919,3633179⟩,
  ⟨3335865,3633130⟩,
  ⟨3335811,3633081⟩,
  ⟨3335757,3633032⟩,
  ⟨3335703,3632983⟩,
  ⟨3335649,3632934⟩,
  ⟨3335595,3632885⟩,
  ⟨3335541,3632836⟩,
  ⟨3335487,3632787⟩,
  ⟨3335433,3632739⟩,
  ⟨3335379,3632690⟩,
  ⟨3335325,3632641⟩,
  ⟨3335271,3632592⟩,
  ⟨3335217,3632543⟩,
  ⟨3335163,3632494⟩,
  ⟨3335109,3632445⟩,
  ⟨3335055,3632396⟩,
  ⟨3335001,3632347⟩,
  ⟨3334947,3632298⟩,
  ⟨3334893,3632249⟩,
  ⟨3334839,3632201⟩,
  ⟨3334785,3632152⟩,
  ⟨3334731,3632103⟩,
  ⟨3334677,3632054⟩,
  ⟨3334623,3632005⟩,
  ⟨3334569,3631956⟩
]

theorem screenA142000Block10528_10560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10528 screenA142000Boundary10560 screenA142000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10528 screenA142000Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10560_10592 : List CellEndpoint := [
  ⟨3334515,3631907⟩,
  ⟨3334461,3631858⟩,
  ⟨3334407,3631810⟩,
  ⟨3334353,3631761⟩,
  ⟨3334300,3631712⟩,
  ⟨3334246,3631663⟩,
  ⟨3334192,3631614⟩,
  ⟨3334138,3631565⟩,
  ⟨3334084,3631516⟩,
  ⟨3334030,3631468⟩,
  ⟨3333976,3631419⟩,
  ⟨3333922,3631370⟩,
  ⟨3333868,3631321⟩,
  ⟨3333814,3631272⟩,
  ⟨3333760,3631224⟩,
  ⟨3333706,3631175⟩,
  ⟨3333653,3631126⟩,
  ⟨3333599,3631077⟩,
  ⟨3333545,3631028⟩,
  ⟨3333491,3630980⟩,
  ⟨3333437,3630931⟩,
  ⟨3333383,3630882⟩,
  ⟨3333329,3630833⟩,
  ⟨3333275,3630784⟩,
  ⟨3333222,3630736⟩,
  ⟨3333168,3630687⟩,
  ⟨3333114,3630638⟩,
  ⟨3333060,3630589⟩,
  ⟨3333006,3630541⟩,
  ⟨3332952,3630492⟩,
  ⟨3332898,3630443⟩,
  ⟨3332845,3630394⟩
]

theorem screenA142000Block10560_10592 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10560 screenA142000Boundary10592 screenA142000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10560 screenA142000Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10592_10624 : List CellEndpoint := [
  ⟨3332791,3630346⟩,
  ⟨3332737,3630297⟩,
  ⟨3332683,3630248⟩,
  ⟨3332629,3630200⟩,
  ⟨3332576,3630151⟩,
  ⟨3332522,3630102⟩,
  ⟨3332468,3630053⟩,
  ⟨3332414,3630005⟩,
  ⟨3332360,3629956⟩,
  ⟨3332306,3629907⟩,
  ⟨3332253,3629859⟩,
  ⟨3332199,3629810⟩,
  ⟨3332145,3629761⟩,
  ⟨3332091,3629712⟩,
  ⟨3332038,3629664⟩,
  ⟨3331984,3629615⟩,
  ⟨3331930,3629566⟩,
  ⟨3331876,3629518⟩,
  ⟨3331823,3629469⟩,
  ⟨3331769,3629420⟩,
  ⟨3331715,3629372⟩,
  ⟨3331661,3629323⟩,
  ⟨3331608,3629275⟩,
  ⟨3331554,3629226⟩,
  ⟨3331500,3629177⟩,
  ⟨3331446,3629129⟩,
  ⟨3331393,3629080⟩,
  ⟨3331339,3629031⟩,
  ⟨3331285,3628983⟩,
  ⟨3331231,3628934⟩,
  ⟨3331178,3628885⟩,
  ⟨3331124,3628837⟩
]

theorem screenA142000Block10592_10624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10592 screenA142000Boundary10624 screenA142000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10592 screenA142000Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10624_10656 : List CellEndpoint := [
  ⟨3331070,3628788⟩,
  ⟨3331017,3628740⟩,
  ⟨3330963,3628691⟩,
  ⟨3330909,3628642⟩,
  ⟨3330855,3628594⟩,
  ⟨3330802,3628545⟩,
  ⟨3330748,3628497⟩,
  ⟨3330694,3628448⟩,
  ⟨3330641,3628400⟩,
  ⟨3330587,3628351⟩,
  ⟨3330533,3628302⟩,
  ⟨3330480,3628254⟩,
  ⟨3330426,3628205⟩,
  ⟨3330372,3628157⟩,
  ⟨3330319,3628108⟩,
  ⟨3330265,3628060⟩,
  ⟨3330211,3628011⟩,
  ⟨3330158,3627963⟩,
  ⟨3330104,3627914⟩,
  ⟨3330050,3627865⟩,
  ⟨3329997,3627817⟩,
  ⟨3329943,3627768⟩,
  ⟨3329890,3627720⟩,
  ⟨3329836,3627671⟩,
  ⟨3329782,3627623⟩,
  ⟨3329729,3627574⟩,
  ⟨3329675,3627526⟩,
  ⟨3329622,3627477⟩,
  ⟨3329568,3627429⟩,
  ⟨3329514,3627380⟩,
  ⟨3329461,3627332⟩,
  ⟨3329407,3627283⟩
]

theorem screenA142000Block10624_10656 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10624 screenA142000Boundary10656 screenA142000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10624 screenA142000Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10656_10688 : List CellEndpoint := [
  ⟨3329354,3627235⟩,
  ⟨3329300,3627186⟩,
  ⟨3329246,3627138⟩,
  ⟨3329193,3627089⟩,
  ⟨3329139,3627041⟩,
  ⟨3329086,3626993⟩,
  ⟨3329032,3626944⟩,
  ⟨3328979,3626896⟩,
  ⟨3328925,3626847⟩,
  ⟨3328872,3626799⟩,
  ⟨3328818,3626750⟩,
  ⟨3328765,3626702⟩,
  ⟨3328711,3626653⟩,
  ⟨3328657,3626605⟩,
  ⟨3328604,3626557⟩,
  ⟨3328550,3626508⟩,
  ⟨3328497,3626460⟩,
  ⟨3328443,3626411⟩,
  ⟨3328390,3626363⟩,
  ⟨3328336,3626315⟩,
  ⟨3328283,3626266⟩,
  ⟨3328229,3626218⟩,
  ⟨3328176,3626169⟩,
  ⟨3328122,3626121⟩,
  ⟨3328069,3626073⟩,
  ⟨3328015,3626024⟩,
  ⟨3327962,3625976⟩,
  ⟨3327908,3625927⟩,
  ⟨3327855,3625879⟩,
  ⟨3327802,3625831⟩,
  ⟨3327748,3625782⟩,
  ⟨3327695,3625734⟩
]

theorem screenA142000Block10656_10688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10656 screenA142000Boundary10688 screenA142000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10656 screenA142000Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10688_10720 : List CellEndpoint := [
  ⟨3327641,3625686⟩,
  ⟨3327588,3625637⟩,
  ⟨3327534,3625589⟩,
  ⟨3327481,3625541⟩,
  ⟨3327427,3625492⟩,
  ⟨3327374,3625444⟩,
  ⟨3327320,3625396⟩,
  ⟨3327267,3625347⟩,
  ⟨3327214,3625299⟩,
  ⟨3327160,3625251⟩,
  ⟨3327107,3625202⟩,
  ⟨3327053,3625154⟩,
  ⟨3327000,3625106⟩,
  ⟨3326947,3625057⟩,
  ⟨3326893,3625009⟩,
  ⟨3326840,3624961⟩,
  ⟨3326786,3624913⟩,
  ⟨3326733,3624864⟩,
  ⟨3326680,3624816⟩,
  ⟨3326626,3624768⟩,
  ⟨3326573,3624719⟩,
  ⟨3326520,3624671⟩,
  ⟨3326466,3624623⟩,
  ⟨3326413,3624575⟩,
  ⟨3326359,3624526⟩,
  ⟨3326306,3624478⟩,
  ⟨3326253,3624430⟩,
  ⟨3326199,3624382⟩,
  ⟨3326146,3624333⟩,
  ⟨3326093,3624285⟩,
  ⟨3326039,3624237⟩,
  ⟨3325986,3624189⟩
]

theorem screenA142000Block10688_10720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10688 screenA142000Boundary10720 screenA142000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10688 screenA142000Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10720_10752 : List CellEndpoint := [
  ⟨3325933,3624140⟩,
  ⟨3325879,3624092⟩,
  ⟨3325826,3624044⟩,
  ⟨3325773,3623996⟩,
  ⟨3325719,3623948⟩,
  ⟨3325666,3623899⟩,
  ⟨3325613,3623851⟩,
  ⟨3325559,3623803⟩,
  ⟨3325506,3623755⟩,
  ⟨3325453,3623707⟩,
  ⟨3325400,3623658⟩,
  ⟨3325346,3623610⟩,
  ⟨3325293,3623562⟩,
  ⟨3325240,3623514⟩,
  ⟨3325186,3623466⟩,
  ⟨3325133,3623417⟩,
  ⟨3325080,3623369⟩,
  ⟨3325027,3623321⟩,
  ⟨3324973,3623273⟩,
  ⟨3324920,3623225⟩,
  ⟨3324867,3623177⟩,
  ⟨3324814,3623129⟩,
  ⟨3324760,3623080⟩,
  ⟨3324707,3623032⟩,
  ⟨3324654,3622984⟩,
  ⟨3324601,3622936⟩,
  ⟨3324547,3622888⟩,
  ⟨3324494,3622840⟩,
  ⟨3324441,3622792⟩,
  ⟨3324388,3622744⟩,
  ⟨3324334,3622695⟩,
  ⟨3324281,3622647⟩
]

theorem screenA142000Block10720_10752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10720 screenA142000Boundary10752 screenA142000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 10720 screenA142000Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows10240_10304 : List CellEndpoint := screenA142000Rows10240_10272++screenA142000Rows10272_10304
theorem screenA142000Block10240_10304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary10304 screenA142000Rows10240_10304 :=
  screenA142000Block10240_10272.append screenA142000Block10272_10304

def screenA142000Rows10304_10368 : List CellEndpoint := screenA142000Rows10304_10336++screenA142000Rows10336_10368
theorem screenA142000Block10304_10368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10304 screenA142000Boundary10368 screenA142000Rows10304_10368 :=
  screenA142000Block10304_10336.append screenA142000Block10336_10368

def screenA142000Rows10240_10368 : List CellEndpoint := screenA142000Rows10240_10304++screenA142000Rows10304_10368
theorem screenA142000Block10240_10368 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary10368 screenA142000Rows10240_10368 :=
  screenA142000Block10240_10304.append screenA142000Block10304_10368

def screenA142000Rows10368_10432 : List CellEndpoint := screenA142000Rows10368_10400++screenA142000Rows10400_10432
theorem screenA142000Block10368_10432 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10368 screenA142000Boundary10432 screenA142000Rows10368_10432 :=
  screenA142000Block10368_10400.append screenA142000Block10400_10432

def screenA142000Rows10432_10496 : List CellEndpoint := screenA142000Rows10432_10464++screenA142000Rows10464_10496
theorem screenA142000Block10432_10496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10432 screenA142000Boundary10496 screenA142000Rows10432_10496 :=
  screenA142000Block10432_10464.append screenA142000Block10464_10496

def screenA142000Rows10368_10496 : List CellEndpoint := screenA142000Rows10368_10432++screenA142000Rows10432_10496
theorem screenA142000Block10368_10496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10368 screenA142000Boundary10496 screenA142000Rows10368_10496 :=
  screenA142000Block10368_10432.append screenA142000Block10432_10496

def screenA142000Rows10240_10496 : List CellEndpoint := screenA142000Rows10240_10368++screenA142000Rows10368_10496
theorem screenA142000Block10240_10496 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary10496 screenA142000Rows10240_10496 :=
  screenA142000Block10240_10368.append screenA142000Block10368_10496

def screenA142000Rows10496_10560 : List CellEndpoint := screenA142000Rows10496_10528++screenA142000Rows10528_10560
theorem screenA142000Block10496_10560 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10496 screenA142000Boundary10560 screenA142000Rows10496_10560 :=
  screenA142000Block10496_10528.append screenA142000Block10528_10560

def screenA142000Rows10560_10624 : List CellEndpoint := screenA142000Rows10560_10592++screenA142000Rows10592_10624
theorem screenA142000Block10560_10624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10560 screenA142000Boundary10624 screenA142000Rows10560_10624 :=
  screenA142000Block10560_10592.append screenA142000Block10592_10624

def screenA142000Rows10496_10624 : List CellEndpoint := screenA142000Rows10496_10560++screenA142000Rows10560_10624
theorem screenA142000Block10496_10624 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10496 screenA142000Boundary10624 screenA142000Rows10496_10624 :=
  screenA142000Block10496_10560.append screenA142000Block10560_10624

def screenA142000Rows10624_10688 : List CellEndpoint := screenA142000Rows10624_10656++screenA142000Rows10656_10688
theorem screenA142000Block10624_10688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10624 screenA142000Boundary10688 screenA142000Rows10624_10688 :=
  screenA142000Block10624_10656.append screenA142000Block10656_10688

def screenA142000Rows10688_10752 : List CellEndpoint := screenA142000Rows10688_10720++screenA142000Rows10720_10752
theorem screenA142000Block10688_10752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10688 screenA142000Boundary10752 screenA142000Rows10688_10752 :=
  screenA142000Block10688_10720.append screenA142000Block10720_10752

def screenA142000Rows10624_10752 : List CellEndpoint := screenA142000Rows10624_10688++screenA142000Rows10688_10752
theorem screenA142000Block10624_10752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10624 screenA142000Boundary10752 screenA142000Rows10624_10752 :=
  screenA142000Block10624_10688.append screenA142000Block10688_10752

def screenA142000Rows10496_10752 : List CellEndpoint := screenA142000Rows10496_10624++screenA142000Rows10624_10752
theorem screenA142000Block10496_10752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10496 screenA142000Boundary10752 screenA142000Rows10496_10752 :=
  screenA142000Block10496_10624.append screenA142000Block10624_10752

def screenA142000Rows10240_10752 : List CellEndpoint := screenA142000Rows10240_10496++screenA142000Rows10496_10752
theorem screenA142000Block10240_10752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary10240 screenA142000Boundary10752 screenA142000Rows10240_10752 :=
  screenA142000Block10240_10496.append screenA142000Block10496_10752

end V8.RealModel.ScreenGrid
