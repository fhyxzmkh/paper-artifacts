import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows14336_14368 : List CellEndpoint := [
  ⟨3200968,3514661⟩,
  ⟨3200925,3514624⟩,
  ⟨3200883,3514587⟩,
  ⟨3200841,3514550⟩,
  ⟨3200798,3514513⟩,
  ⟨3200756,3514476⟩,
  ⟨3200714,3514439⟩,
  ⟨3200671,3514402⟩,
  ⟨3200629,3514365⟩,
  ⟨3200587,3514328⟩,
  ⟨3200544,3514291⟩,
  ⟨3200502,3514254⟩,
  ⟨3200460,3514217⟩,
  ⟨3200417,3514180⟩,
  ⟨3200375,3514143⟩,
  ⟨3200333,3514106⟩,
  ⟨3200290,3514069⟩,
  ⟨3200248,3514032⟩,
  ⟨3200206,3513995⟩,
  ⟨3200164,3513957⟩,
  ⟨3200121,3513920⟩,
  ⟨3200079,3513883⟩,
  ⟨3200037,3513846⟩,
  ⟨3199994,3513809⟩,
  ⟨3199952,3513772⟩,
  ⟨3199910,3513735⟩,
  ⟨3199867,3513698⟩,
  ⟨3199825,3513661⟩,
  ⟨3199783,3513624⟩,
  ⟨3199741,3513588⟩,
  ⟨3199698,3513551⟩,
  ⟨3199656,3513514⟩
]

theorem screenA165100Block14336_14368 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary14368 screenA165100Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14336 screenA165100Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14368_14400 : List CellEndpoint := [
  ⟨3199614,3513477⟩,
  ⟨3199572,3513440⟩,
  ⟨3199529,3513403⟩,
  ⟨3199487,3513366⟩,
  ⟨3199445,3513329⟩,
  ⟨3199402,3513292⟩,
  ⟨3199360,3513255⟩,
  ⟨3199318,3513218⟩,
  ⟨3199276,3513181⟩,
  ⟨3199233,3513144⟩,
  ⟨3199191,3513107⟩,
  ⟨3199149,3513070⟩,
  ⟨3199107,3513033⟩,
  ⟨3199064,3512996⟩,
  ⟨3199022,3512959⟩,
  ⟨3198980,3512922⟩,
  ⟨3198938,3512885⟩,
  ⟨3198896,3512848⟩,
  ⟨3198853,3512811⟩,
  ⟨3198811,3512774⟩,
  ⟨3198769,3512737⟩,
  ⟨3198727,3512700⟩,
  ⟨3198684,3512664⟩,
  ⟨3198642,3512627⟩,
  ⟨3198600,3512590⟩,
  ⟨3198558,3512553⟩,
  ⟨3198516,3512516⟩,
  ⟨3198473,3512479⟩,
  ⟨3198431,3512442⟩,
  ⟨3198389,3512405⟩,
  ⟨3198347,3512368⟩,
  ⟨3198305,3512331⟩
]

theorem screenA165100Block14368_14400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14368 screenA165100Boundary14400 screenA165100Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14368 screenA165100Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14400_14432 : List CellEndpoint := [
  ⟨3198262,3512294⟩,
  ⟨3198220,3512257⟩,
  ⟨3198178,3512221⟩,
  ⟨3198136,3512184⟩,
  ⟨3198094,3512147⟩,
  ⟨3198051,3512110⟩,
  ⟨3198009,3512073⟩,
  ⟨3197967,3512036⟩,
  ⟨3197925,3511999⟩,
  ⟨3197883,3511962⟩,
  ⟨3197840,3511925⟩,
  ⟨3197798,3511888⟩,
  ⟨3197756,3511852⟩,
  ⟨3197714,3511815⟩,
  ⟨3197672,3511778⟩,
  ⟨3197630,3511741⟩,
  ⟨3197587,3511704⟩,
  ⟨3197545,3511667⟩,
  ⟨3197503,3511630⟩,
  ⟨3197461,3511593⟩,
  ⟨3197419,3511557⟩,
  ⟨3197377,3511520⟩,
  ⟨3197335,3511483⟩,
  ⟨3197292,3511446⟩,
  ⟨3197250,3511409⟩,
  ⟨3197208,3511372⟩,
  ⟨3197166,3511335⟩,
  ⟨3197124,3511299⟩,
  ⟨3197082,3511262⟩,
  ⟨3197040,3511225⟩,
  ⟨3196997,3511188⟩,
  ⟨3196955,3511151⟩
]

theorem screenA165100Block14400_14432 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14400 screenA165100Boundary14432 screenA165100Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14400 screenA165100Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14432_14464 : List CellEndpoint := [
  ⟨3196913,3511114⟩,
  ⟨3196871,3511078⟩,
  ⟨3196829,3511041⟩,
  ⟨3196787,3511004⟩,
  ⟨3196745,3510967⟩,
  ⟨3196703,3510930⟩,
  ⟨3196660,3510893⟩,
  ⟨3196618,3510857⟩,
  ⟨3196576,3510820⟩,
  ⟨3196534,3510783⟩,
  ⟨3196492,3510746⟩,
  ⟨3196450,3510709⟩,
  ⟨3196408,3510672⟩,
  ⟨3196366,3510636⟩,
  ⟨3196324,3510599⟩,
  ⟨3196281,3510562⟩,
  ⟨3196239,3510525⟩,
  ⟨3196197,3510488⟩,
  ⟨3196155,3510452⟩,
  ⟨3196113,3510415⟩,
  ⟨3196071,3510378⟩,
  ⟨3196029,3510341⟩,
  ⟨3195987,3510304⟩,
  ⟨3195945,3510268⟩,
  ⟨3195903,3510231⟩,
  ⟨3195861,3510194⟩,
  ⟨3195819,3510157⟩,
  ⟨3195776,3510121⟩,
  ⟨3195734,3510084⟩,
  ⟨3195692,3510047⟩,
  ⟨3195650,3510010⟩,
  ⟨3195608,3509973⟩
]

theorem screenA165100Block14432_14464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14432 screenA165100Boundary14464 screenA165100Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14432 screenA165100Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14464_14496 : List CellEndpoint := [
  ⟨3195566,3509937⟩,
  ⟨3195524,3509900⟩,
  ⟨3195482,3509863⟩,
  ⟨3195440,3509826⟩,
  ⟨3195398,3509790⟩,
  ⟨3195356,3509753⟩,
  ⟨3195314,3509716⟩,
  ⟨3195272,3509679⟩,
  ⟨3195230,3509643⟩,
  ⟨3195188,3509606⟩,
  ⟨3195146,3509569⟩,
  ⟨3195104,3509532⟩,
  ⟨3195062,3509496⟩,
  ⟨3195020,3509459⟩,
  ⟨3194978,3509422⟩,
  ⟨3194935,3509385⟩,
  ⟨3194893,3509349⟩,
  ⟨3194851,3509312⟩,
  ⟨3194809,3509275⟩,
  ⟨3194767,3509238⟩,
  ⟨3194725,3509202⟩,
  ⟨3194683,3509165⟩,
  ⟨3194641,3509128⟩,
  ⟨3194599,3509092⟩,
  ⟨3194557,3509055⟩,
  ⟨3194515,3509018⟩,
  ⟨3194473,3508981⟩,
  ⟨3194431,3508945⟩,
  ⟨3194389,3508908⟩,
  ⟨3194347,3508871⟩,
  ⟨3194305,3508835⟩,
  ⟨3194263,3508798⟩
]

theorem screenA165100Block14464_14496 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14464 screenA165100Boundary14496 screenA165100Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14464 screenA165100Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14496_14528 : List CellEndpoint := [
  ⟨3194221,3508761⟩,
  ⟨3194179,3508725⟩,
  ⟨3194137,3508688⟩,
  ⟨3194095,3508651⟩,
  ⟨3194053,3508614⟩,
  ⟨3194011,3508578⟩,
  ⟨3193969,3508541⟩,
  ⟨3193927,3508504⟩,
  ⟨3193885,3508468⟩,
  ⟨3193843,3508431⟩,
  ⟨3193801,3508394⟩,
  ⟨3193759,3508358⟩,
  ⟨3193717,3508321⟩,
  ⟨3193675,3508284⟩,
  ⟨3193633,3508248⟩,
  ⟨3193592,3508211⟩,
  ⟨3193550,3508174⟩,
  ⟨3193508,3508138⟩,
  ⟨3193466,3508101⟩,
  ⟨3193424,3508064⟩,
  ⟨3193382,3508028⟩,
  ⟨3193340,3507991⟩,
  ⟨3193298,3507954⟩,
  ⟨3193256,3507918⟩,
  ⟨3193214,3507881⟩,
  ⟨3193172,3507844⟩,
  ⟨3193130,3507808⟩,
  ⟨3193088,3507771⟩,
  ⟨3193046,3507735⟩,
  ⟨3193004,3507698⟩,
  ⟨3192962,3507661⟩,
  ⟨3192920,3507625⟩
]

theorem screenA165100Block14496_14528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14496 screenA165100Boundary14528 screenA165100Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14496 screenA165100Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14528_14560 : List CellEndpoint := [
  ⟨3192878,3507588⟩,
  ⟨3192837,3507551⟩,
  ⟨3192795,3507515⟩,
  ⟨3192753,3507478⟩,
  ⟨3192711,3507442⟩,
  ⟨3192669,3507405⟩,
  ⟨3192627,3507368⟩,
  ⟨3192585,3507332⟩,
  ⟨3192543,3507295⟩,
  ⟨3192501,3507258⟩,
  ⟨3192459,3507222⟩,
  ⟨3192417,3507185⟩,
  ⟨3192375,3507149⟩,
  ⟨3192334,3507112⟩,
  ⟨3192292,3507075⟩,
  ⟨3192250,3507039⟩,
  ⟨3192208,3507002⟩,
  ⟨3192166,3506966⟩,
  ⟨3192124,3506929⟩,
  ⟨3192082,3506893⟩,
  ⟨3192040,3506856⟩,
  ⟨3191998,3506819⟩,
  ⟨3191957,3506783⟩,
  ⟨3191915,3506746⟩,
  ⟨3191873,3506710⟩,
  ⟨3191831,3506673⟩,
  ⟨3191789,3506636⟩,
  ⟨3191747,3506600⟩,
  ⟨3191705,3506563⟩,
  ⟨3191663,3506527⟩,
  ⟨3191622,3506490⟩,
  ⟨3191580,3506454⟩
]

theorem screenA165100Block14528_14560 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14528 screenA165100Boundary14560 screenA165100Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14528 screenA165100Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14560_14592 : List CellEndpoint := [
  ⟨3191538,3506417⟩,
  ⟨3191496,3506381⟩,
  ⟨3191454,3506344⟩,
  ⟨3191412,3506307⟩,
  ⟨3191370,3506271⟩,
  ⟨3191329,3506234⟩,
  ⟨3191287,3506198⟩,
  ⟨3191245,3506161⟩,
  ⟨3191203,3506125⟩,
  ⟨3191161,3506088⟩,
  ⟨3191119,3506052⟩,
  ⟨3191078,3506015⟩,
  ⟨3191036,3505979⟩,
  ⟨3190994,3505942⟩,
  ⟨3190952,3505905⟩,
  ⟨3190910,3505869⟩,
  ⟨3190868,3505832⟩,
  ⟨3190827,3505796⟩,
  ⟨3190785,3505759⟩,
  ⟨3190743,3505723⟩,
  ⟨3190701,3505686⟩,
  ⟨3190659,3505650⟩,
  ⟨3190618,3505613⟩,
  ⟨3190576,3505577⟩,
  ⟨3190534,3505540⟩,
  ⟨3190492,3505504⟩,
  ⟨3190450,3505467⟩,
  ⟨3190408,3505431⟩,
  ⟨3190367,3505394⟩,
  ⟨3190325,3505358⟩,
  ⟨3190283,3505321⟩,
  ⟨3190241,3505285⟩
]

theorem screenA165100Block14560_14592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14560 screenA165100Boundary14592 screenA165100Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14560 screenA165100Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14592_14624 : List CellEndpoint := [
  ⟨3190200,3505248⟩,
  ⟨3190158,3505212⟩,
  ⟨3190116,3505175⟩,
  ⟨3190074,3505139⟩,
  ⟨3190032,3505102⟩,
  ⟨3189991,3505066⟩,
  ⟨3189949,3505029⟩,
  ⟨3189907,3504993⟩,
  ⟨3189865,3504957⟩,
  ⟨3189824,3504920⟩,
  ⟨3189782,3504884⟩,
  ⟨3189740,3504847⟩,
  ⟨3189698,3504811⟩,
  ⟨3189656,3504774⟩,
  ⟨3189615,3504738⟩,
  ⟨3189573,3504701⟩,
  ⟨3189531,3504665⟩,
  ⟨3189489,3504628⟩,
  ⟨3189448,3504592⟩,
  ⟨3189406,3504555⟩,
  ⟨3189364,3504519⟩,
  ⟨3189322,3504483⟩,
  ⟨3189281,3504446⟩,
  ⟨3189239,3504410⟩,
  ⟨3189197,3504373⟩,
  ⟨3189155,3504337⟩,
  ⟨3189114,3504300⟩,
  ⟨3189072,3504264⟩,
  ⟨3189030,3504228⟩,
  ⟨3188989,3504191⟩,
  ⟨3188947,3504155⟩,
  ⟨3188905,3504118⟩
]

theorem screenA165100Block14592_14624 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14592 screenA165100Boundary14624 screenA165100Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14592 screenA165100Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14624_14656 : List CellEndpoint := [
  ⟨3188863,3504082⟩,
  ⟨3188822,3504045⟩,
  ⟨3188780,3504009⟩,
  ⟨3188738,3503973⟩,
  ⟨3188696,3503936⟩,
  ⟨3188655,3503900⟩,
  ⟨3188613,3503863⟩,
  ⟨3188571,3503827⟩,
  ⟨3188530,3503791⟩,
  ⟨3188488,3503754⟩,
  ⟨3188446,3503718⟩,
  ⟨3188405,3503681⟩,
  ⟨3188363,3503645⟩,
  ⟨3188321,3503609⟩,
  ⟨3188279,3503572⟩,
  ⟨3188238,3503536⟩,
  ⟨3188196,3503499⟩,
  ⟨3188154,3503463⟩,
  ⟨3188113,3503427⟩,
  ⟨3188071,3503390⟩,
  ⟨3188029,3503354⟩,
  ⟨3187988,3503318⟩,
  ⟨3187946,3503281⟩,
  ⟨3187904,3503245⟩,
  ⟨3187863,3503208⟩,
  ⟨3187821,3503172⟩,
  ⟨3187779,3503136⟩,
  ⟨3187738,3503099⟩,
  ⟨3187696,3503063⟩,
  ⟨3187654,3503027⟩,
  ⟨3187613,3502990⟩,
  ⟨3187571,3502954⟩
]

theorem screenA165100Block14624_14656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14624 screenA165100Boundary14656 screenA165100Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14624 screenA165100Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14656_14688 : List CellEndpoint := [
  ⟨3187529,3502918⟩,
  ⟨3187488,3502881⟩,
  ⟨3187446,3502845⟩,
  ⟨3187404,3502809⟩,
  ⟨3187363,3502772⟩,
  ⟨3187321,3502736⟩,
  ⟨3187279,3502699⟩,
  ⟨3187238,3502663⟩,
  ⟨3187196,3502627⟩,
  ⟨3187154,3502590⟩,
  ⟨3187113,3502554⟩,
  ⟨3187071,3502518⟩,
  ⟨3187029,3502482⟩,
  ⟨3186988,3502445⟩,
  ⟨3186946,3502409⟩,
  ⟨3186905,3502373⟩,
  ⟨3186863,3502336⟩,
  ⟨3186821,3502300⟩,
  ⟨3186780,3502264⟩,
  ⟨3186738,3502227⟩,
  ⟨3186696,3502191⟩,
  ⟨3186655,3502155⟩,
  ⟨3186613,3502118⟩,
  ⟨3186572,3502082⟩,
  ⟨3186530,3502046⟩,
  ⟨3186488,3502009⟩,
  ⟨3186447,3501973⟩,
  ⟨3186405,3501937⟩,
  ⟨3186364,3501901⟩,
  ⟨3186322,3501864⟩,
  ⟨3186280,3501828⟩,
  ⟨3186239,3501792⟩
]

theorem screenA165100Block14656_14688 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14656 screenA165100Boundary14688 screenA165100Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14656 screenA165100Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14688_14720 : List CellEndpoint := [
  ⟨3186197,3501755⟩,
  ⟨3186156,3501719⟩,
  ⟨3186114,3501683⟩,
  ⟨3186072,3501647⟩,
  ⟨3186031,3501610⟩,
  ⟨3185989,3501574⟩,
  ⟨3185948,3501538⟩,
  ⟨3185906,3501502⟩,
  ⟨3185864,3501465⟩,
  ⟨3185823,3501429⟩,
  ⟨3185781,3501393⟩,
  ⟨3185740,3501356⟩,
  ⟨3185698,3501320⟩,
  ⟨3185657,3501284⟩,
  ⟨3185615,3501248⟩,
  ⟨3185573,3501211⟩,
  ⟨3185532,3501175⟩,
  ⟨3185490,3501139⟩,
  ⟨3185449,3501103⟩,
  ⟨3185407,3501066⟩,
  ⟨3185366,3501030⟩,
  ⟨3185324,3500994⟩,
  ⟨3185283,3500958⟩,
  ⟨3185241,3500922⟩,
  ⟨3185199,3500885⟩,
  ⟨3185158,3500849⟩,
  ⟨3185116,3500813⟩,
  ⟨3185075,3500777⟩,
  ⟨3185033,3500740⟩,
  ⟨3184992,3500704⟩,
  ⟨3184950,3500668⟩,
  ⟨3184909,3500632⟩
]

theorem screenA165100Block14688_14720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14688 screenA165100Boundary14720 screenA165100Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14688 screenA165100Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14720_14752 : List CellEndpoint := [
  ⟨3184867,3500596⟩,
  ⟨3184826,3500559⟩,
  ⟨3184784,3500523⟩,
  ⟨3184743,3500487⟩,
  ⟨3184701,3500451⟩,
  ⟨3184660,3500415⟩,
  ⟨3184618,3500378⟩,
  ⟨3184577,3500342⟩,
  ⟨3184535,3500306⟩,
  ⟨3184494,3500270⟩,
  ⟨3184452,3500234⟩,
  ⟨3184411,3500197⟩,
  ⟨3184369,3500161⟩,
  ⟨3184328,3500125⟩,
  ⟨3184286,3500089⟩,
  ⟨3184245,3500053⟩,
  ⟨3184203,3500016⟩,
  ⟨3184162,3499980⟩,
  ⟨3184120,3499944⟩,
  ⟨3184079,3499908⟩,
  ⟨3184037,3499872⟩,
  ⟨3183996,3499836⟩,
  ⟨3183954,3499799⟩,
  ⟨3183913,3499763⟩,
  ⟨3183871,3499727⟩,
  ⟨3183830,3499691⟩,
  ⟨3183788,3499655⟩,
  ⟨3183747,3499619⟩,
  ⟨3183705,3499582⟩,
  ⟨3183664,3499546⟩,
  ⟨3183622,3499510⟩,
  ⟨3183581,3499474⟩
]

theorem screenA165100Block14720_14752 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14720 screenA165100Boundary14752 screenA165100Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14720 screenA165100Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14752_14784 : List CellEndpoint := [
  ⟨3183539,3499438⟩,
  ⟨3183498,3499402⟩,
  ⟨3183457,3499366⟩,
  ⟨3183415,3499329⟩,
  ⟨3183374,3499293⟩,
  ⟨3183332,3499257⟩,
  ⟨3183291,3499221⟩,
  ⟨3183249,3499185⟩,
  ⟨3183208,3499149⟩,
  ⟨3183166,3499113⟩,
  ⟨3183125,3499076⟩,
  ⟨3183084,3499040⟩,
  ⟨3183042,3499004⟩,
  ⟨3183001,3498968⟩,
  ⟨3182959,3498932⟩,
  ⟨3182918,3498896⟩,
  ⟨3182876,3498860⟩,
  ⟨3182835,3498824⟩,
  ⟨3182794,3498788⟩,
  ⟨3182752,3498751⟩,
  ⟨3182711,3498715⟩,
  ⟨3182669,3498679⟩,
  ⟨3182628,3498643⟩,
  ⟨3182586,3498607⟩,
  ⟨3182545,3498571⟩,
  ⟨3182504,3498535⟩,
  ⟨3182462,3498499⟩,
  ⟨3182421,3498463⟩,
  ⟨3182379,3498427⟩,
  ⟨3182338,3498390⟩,
  ⟨3182297,3498354⟩,
  ⟨3182255,3498318⟩
]

theorem screenA165100Block14752_14784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14752 screenA165100Boundary14784 screenA165100Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14752 screenA165100Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14784_14816 : List CellEndpoint := [
  ⟨3182214,3498282⟩,
  ⟨3182172,3498246⟩,
  ⟨3182131,3498210⟩,
  ⟨3182090,3498174⟩,
  ⟨3182048,3498138⟩,
  ⟨3182007,3498102⟩,
  ⟨3181965,3498066⟩,
  ⟨3181924,3498030⟩,
  ⟨3181883,3497994⟩,
  ⟨3181841,3497958⟩,
  ⟨3181800,3497922⟩,
  ⟨3181759,3497886⟩,
  ⟨3181717,3497849⟩,
  ⟨3181676,3497813⟩,
  ⟨3181634,3497777⟩,
  ⟨3181593,3497741⟩,
  ⟨3181552,3497705⟩,
  ⟨3181510,3497669⟩,
  ⟨3181469,3497633⟩,
  ⟨3181428,3497597⟩,
  ⟨3181386,3497561⟩,
  ⟨3181345,3497525⟩,
  ⟨3181304,3497489⟩,
  ⟨3181262,3497453⟩,
  ⟨3181221,3497417⟩,
  ⟨3181180,3497381⟩,
  ⟨3181138,3497345⟩,
  ⟨3181097,3497309⟩,
  ⟨3181056,3497273⟩,
  ⟨3181014,3497237⟩,
  ⟨3180973,3497201⟩,
  ⟨3180932,3497165⟩
]

theorem screenA165100Block14784_14816 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14784 screenA165100Boundary14816 screenA165100Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14784 screenA165100Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14816_14848 : List CellEndpoint := [
  ⟨3180890,3497129⟩,
  ⟨3180849,3497093⟩,
  ⟨3180808,3497057⟩,
  ⟨3180766,3497021⟩,
  ⟨3180725,3496985⟩,
  ⟨3180684,3496949⟩,
  ⟨3180642,3496913⟩,
  ⟨3180601,3496877⟩,
  ⟨3180560,3496841⟩,
  ⟨3180518,3496805⟩,
  ⟨3180477,3496769⟩,
  ⟨3180436,3496733⟩,
  ⟨3180394,3496697⟩,
  ⟨3180353,3496661⟩,
  ⟨3180312,3496625⟩,
  ⟨3180271,3496589⟩,
  ⟨3180229,3496553⟩,
  ⟨3180188,3496517⟩,
  ⟨3180147,3496481⟩,
  ⟨3180105,3496445⟩,
  ⟨3180064,3496409⟩,
  ⟨3180023,3496373⟩,
  ⟨3179981,3496337⟩,
  ⟨3179940,3496301⟩,
  ⟨3179899,3496265⟩,
  ⟨3179858,3496229⟩,
  ⟨3179816,3496193⟩,
  ⟨3179775,3496157⟩,
  ⟨3179734,3496121⟩,
  ⟨3179693,3496085⟩,
  ⟨3179651,3496050⟩,
  ⟨3179610,3496014⟩
]

theorem screenA165100Block14816_14848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14816 screenA165100Boundary14848 screenA165100Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 14816 screenA165100Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows14336_14400 : List CellEndpoint := screenA165100Rows14336_14368++screenA165100Rows14368_14400
theorem screenA165100Block14336_14400 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary14400 screenA165100Rows14336_14400 :=
  screenA165100Block14336_14368.append screenA165100Block14368_14400

def screenA165100Rows14400_14464 : List CellEndpoint := screenA165100Rows14400_14432++screenA165100Rows14432_14464
theorem screenA165100Block14400_14464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14400 screenA165100Boundary14464 screenA165100Rows14400_14464 :=
  screenA165100Block14400_14432.append screenA165100Block14432_14464

def screenA165100Rows14336_14464 : List CellEndpoint := screenA165100Rows14336_14400++screenA165100Rows14400_14464
theorem screenA165100Block14336_14464 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary14464 screenA165100Rows14336_14464 :=
  screenA165100Block14336_14400.append screenA165100Block14400_14464

def screenA165100Rows14464_14528 : List CellEndpoint := screenA165100Rows14464_14496++screenA165100Rows14496_14528
theorem screenA165100Block14464_14528 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14464 screenA165100Boundary14528 screenA165100Rows14464_14528 :=
  screenA165100Block14464_14496.append screenA165100Block14496_14528

def screenA165100Rows14528_14592 : List CellEndpoint := screenA165100Rows14528_14560++screenA165100Rows14560_14592
theorem screenA165100Block14528_14592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14528 screenA165100Boundary14592 screenA165100Rows14528_14592 :=
  screenA165100Block14528_14560.append screenA165100Block14560_14592

def screenA165100Rows14464_14592 : List CellEndpoint := screenA165100Rows14464_14528++screenA165100Rows14528_14592
theorem screenA165100Block14464_14592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14464 screenA165100Boundary14592 screenA165100Rows14464_14592 :=
  screenA165100Block14464_14528.append screenA165100Block14528_14592

def screenA165100Rows14336_14592 : List CellEndpoint := screenA165100Rows14336_14464++screenA165100Rows14464_14592
theorem screenA165100Block14336_14592 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary14592 screenA165100Rows14336_14592 :=
  screenA165100Block14336_14464.append screenA165100Block14464_14592

def screenA165100Rows14592_14656 : List CellEndpoint := screenA165100Rows14592_14624++screenA165100Rows14624_14656
theorem screenA165100Block14592_14656 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14592 screenA165100Boundary14656 screenA165100Rows14592_14656 :=
  screenA165100Block14592_14624.append screenA165100Block14624_14656

def screenA165100Rows14656_14720 : List CellEndpoint := screenA165100Rows14656_14688++screenA165100Rows14688_14720
theorem screenA165100Block14656_14720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14656 screenA165100Boundary14720 screenA165100Rows14656_14720 :=
  screenA165100Block14656_14688.append screenA165100Block14688_14720

def screenA165100Rows14592_14720 : List CellEndpoint := screenA165100Rows14592_14656++screenA165100Rows14656_14720
theorem screenA165100Block14592_14720 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14592 screenA165100Boundary14720 screenA165100Rows14592_14720 :=
  screenA165100Block14592_14656.append screenA165100Block14656_14720

def screenA165100Rows14720_14784 : List CellEndpoint := screenA165100Rows14720_14752++screenA165100Rows14752_14784
theorem screenA165100Block14720_14784 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14720 screenA165100Boundary14784 screenA165100Rows14720_14784 :=
  screenA165100Block14720_14752.append screenA165100Block14752_14784

def screenA165100Rows14784_14848 : List CellEndpoint := screenA165100Rows14784_14816++screenA165100Rows14816_14848
theorem screenA165100Block14784_14848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14784 screenA165100Boundary14848 screenA165100Rows14784_14848 :=
  screenA165100Block14784_14816.append screenA165100Block14816_14848

def screenA165100Rows14720_14848 : List CellEndpoint := screenA165100Rows14720_14784++screenA165100Rows14784_14848
theorem screenA165100Block14720_14848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14720 screenA165100Boundary14848 screenA165100Rows14720_14848 :=
  screenA165100Block14720_14784.append screenA165100Block14784_14848

def screenA165100Rows14592_14848 : List CellEndpoint := screenA165100Rows14592_14720++screenA165100Rows14720_14848
theorem screenA165100Block14592_14848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14592 screenA165100Boundary14848 screenA165100Rows14592_14848 :=
  screenA165100Block14592_14720.append screenA165100Block14720_14848

def screenA165100Rows14336_14848 : List CellEndpoint := screenA165100Rows14336_14592++screenA165100Rows14592_14848
theorem screenA165100Block14336_14848 : GridCertificateBlock screenA165100Parameters screenA165100Boundary14336 screenA165100Boundary14848 screenA165100Rows14336_14848 :=
  screenA165100Block14336_14592.append screenA165100Block14592_14848

end V8.RealModel.ScreenGrid
