import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows09728_09760 : List CellEndpoint := [
  ⟨3335126,3632465⟩,
  ⟨3335068,3632412⟩,
  ⟨3335009,3632359⟩,
  ⟨3334951,3632306⟩,
  ⟨3334892,3632253⟩,
  ⟨3334833,3632200⟩,
  ⟨3334775,3632147⟩,
  ⟨3334716,3632094⟩,
  ⟨3334658,3632041⟩,
  ⟨3334599,3631988⟩,
  ⟨3334541,3631935⟩,
  ⟨3334482,3631882⟩,
  ⟨3334424,3631829⟩,
  ⟨3334365,3631776⟩,
  ⟨3334307,3631723⟩,
  ⟨3334248,3631670⟩,
  ⟨3334190,3631617⟩,
  ⟨3334131,3631564⟩,
  ⟨3334073,3631511⟩,
  ⟨3334014,3631458⟩,
  ⟨3333956,3631405⟩,
  ⟨3333898,3631352⟩,
  ⟨3333839,3631299⟩,
  ⟨3333781,3631246⟩,
  ⟨3333722,3631193⟩,
  ⟨3333664,3631140⟩,
  ⟨3333605,3631087⟩,
  ⟨3333547,3631034⟩,
  ⟨3333488,3630982⟩,
  ⟨3333430,3630929⟩,
  ⟨3333372,3630876⟩,
  ⟨3333313,3630823⟩
]

theorem screenA121100Block09728_09760 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09728 screenA121100Boundary09760 screenA121100Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9728 screenA121100Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09760_09792 : List CellEndpoint := [
  ⟨3333255,3630770⟩,
  ⟨3333196,3630717⟩,
  ⟨3333138,3630664⟩,
  ⟨3333080,3630611⟩,
  ⟨3333021,3630558⟩,
  ⟨3332963,3630506⟩,
  ⟨3332904,3630453⟩,
  ⟨3332846,3630400⟩,
  ⟨3332788,3630347⟩,
  ⟨3332729,3630294⟩,
  ⟨3332671,3630241⟩,
  ⟨3332613,3630189⟩,
  ⟨3332554,3630136⟩,
  ⟨3332496,3630083⟩,
  ⟨3332438,3630030⟩,
  ⟨3332379,3629977⟩,
  ⟨3332321,3629924⟩,
  ⟨3332263,3629872⟩,
  ⟨3332204,3629819⟩,
  ⟨3332146,3629766⟩,
  ⟨3332088,3629713⟩,
  ⟨3332029,3629660⟩,
  ⟨3331971,3629608⟩,
  ⟨3331913,3629555⟩,
  ⟨3331854,3629502⟩,
  ⟨3331796,3629449⟩,
  ⟨3331738,3629397⟩,
  ⟨3331680,3629344⟩,
  ⟨3331621,3629291⟩,
  ⟨3331563,3629238⟩,
  ⟨3331505,3629186⟩,
  ⟨3331446,3629133⟩
]

theorem screenA121100Block09760_09792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09760 screenA121100Boundary09792 screenA121100Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9760 screenA121100Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09792_09824 : List CellEndpoint := [
  ⟨3331388,3629080⟩,
  ⟨3331330,3629027⟩,
  ⟨3331272,3628975⟩,
  ⟨3331213,3628922⟩,
  ⟨3331155,3628869⟩,
  ⟨3331097,3628817⟩,
  ⟨3331039,3628764⟩,
  ⟨3330980,3628711⟩,
  ⟨3330922,3628658⟩,
  ⟨3330864,3628606⟩,
  ⟨3330806,3628553⟩,
  ⟨3330748,3628500⟩,
  ⟨3330689,3628448⟩,
  ⟨3330631,3628395⟩,
  ⟨3330573,3628342⟩,
  ⟨3330515,3628290⟩,
  ⟨3330457,3628237⟩,
  ⟨3330398,3628184⟩,
  ⟨3330340,3628132⟩,
  ⟨3330282,3628079⟩,
  ⟨3330224,3628026⟩,
  ⟨3330166,3627974⟩,
  ⟨3330107,3627921⟩,
  ⟨3330049,3627869⟩,
  ⟨3329991,3627816⟩,
  ⟨3329933,3627763⟩,
  ⟨3329875,3627711⟩,
  ⟨3329817,3627658⟩,
  ⟨3329759,3627605⟩,
  ⟨3329700,3627553⟩,
  ⟨3329642,3627500⟩,
  ⟨3329584,3627448⟩
]

theorem screenA121100Block09792_09824 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09792 screenA121100Boundary09824 screenA121100Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9792 screenA121100Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09824_09856 : List CellEndpoint := [
  ⟨3329526,3627395⟩,
  ⟨3329468,3627343⟩,
  ⟨3329410,3627290⟩,
  ⟨3329352,3627237⟩,
  ⟨3329294,3627185⟩,
  ⟨3329236,3627132⟩,
  ⟨3329178,3627080⟩,
  ⟨3329119,3627027⟩,
  ⟨3329061,3626975⟩,
  ⟨3329003,3626922⟩,
  ⟨3328945,3626870⟩,
  ⟨3328887,3626817⟩,
  ⟨3328829,3626764⟩,
  ⟨3328771,3626712⟩,
  ⟨3328713,3626659⟩,
  ⟨3328655,3626607⟩,
  ⟨3328597,3626554⟩,
  ⟨3328539,3626502⟩,
  ⟨3328481,3626449⟩,
  ⟨3328423,3626397⟩,
  ⟨3328365,3626344⟩,
  ⟨3328307,3626292⟩,
  ⟨3328249,3626239⟩,
  ⟨3328191,3626187⟩,
  ⟨3328133,3626134⟩,
  ⟨3328075,3626082⟩,
  ⟨3328017,3626030⟩,
  ⟨3327959,3625977⟩,
  ⟨3327901,3625925⟩,
  ⟨3327843,3625872⟩,
  ⟨3327785,3625820⟩,
  ⟨3327727,3625767⟩
]

theorem screenA121100Block09824_09856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09824 screenA121100Boundary09856 screenA121100Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9824 screenA121100Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09856_09888 : List CellEndpoint := [
  ⟨3327669,3625715⟩,
  ⟨3327611,3625662⟩,
  ⟨3327553,3625610⟩,
  ⟨3327495,3625558⟩,
  ⟨3327437,3625505⟩,
  ⟨3327379,3625453⟩,
  ⟨3327321,3625400⟩,
  ⟨3327263,3625348⟩,
  ⟨3327205,3625296⟩,
  ⟨3327147,3625243⟩,
  ⟨3327090,3625191⟩,
  ⟨3327032,3625138⟩,
  ⟨3326974,3625086⟩,
  ⟨3326916,3625034⟩,
  ⟨3326858,3624981⟩,
  ⟨3326800,3624929⟩,
  ⟨3326742,3624877⟩,
  ⟨3326684,3624824⟩,
  ⟨3326626,3624772⟩,
  ⟨3326568,3624719⟩,
  ⟨3326511,3624667⟩,
  ⟨3326453,3624615⟩,
  ⟨3326395,3624562⟩,
  ⟨3326337,3624510⟩,
  ⟨3326279,3624458⟩,
  ⟨3326221,3624405⟩,
  ⟨3326163,3624353⟩,
  ⟨3326106,3624301⟩,
  ⟨3326048,3624249⟩,
  ⟨3325990,3624196⟩,
  ⟨3325932,3624144⟩,
  ⟨3325874,3624092⟩
]

theorem screenA121100Block09856_09888 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09856 screenA121100Boundary09888 screenA121100Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9856 screenA121100Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09888_09920 : List CellEndpoint := [
  ⟨3325816,3624039⟩,
  ⟨3325759,3623987⟩,
  ⟨3325701,3623935⟩,
  ⟨3325643,3623883⟩,
  ⟨3325585,3623830⟩,
  ⟨3325527,3623778⟩,
  ⟨3325470,3623726⟩,
  ⟨3325412,3623673⟩,
  ⟨3325354,3623621⟩,
  ⟨3325296,3623569⟩,
  ⟨3325238,3623517⟩,
  ⟨3325181,3623465⟩,
  ⟨3325123,3623412⟩,
  ⟨3325065,3623360⟩,
  ⟨3325007,3623308⟩,
  ⟨3324950,3623256⟩,
  ⟨3324892,3623203⟩,
  ⟨3324834,3623151⟩,
  ⟨3324776,3623099⟩,
  ⟨3324719,3623047⟩,
  ⟨3324661,3622995⟩,
  ⟨3324603,3622942⟩,
  ⟨3324545,3622890⟩,
  ⟨3324488,3622838⟩,
  ⟨3324430,3622786⟩,
  ⟨3324372,3622734⟩,
  ⟨3324315,3622682⟩,
  ⟨3324257,3622629⟩,
  ⟨3324199,3622577⟩,
  ⟨3324141,3622525⟩,
  ⟨3324084,3622473⟩,
  ⟨3324026,3622421⟩
]

theorem screenA121100Block09888_09920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09888 screenA121100Boundary09920 screenA121100Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9888 screenA121100Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09920_09952 : List CellEndpoint := [
  ⟨3323968,3622369⟩,
  ⟨3323911,3622316⟩,
  ⟨3323853,3622264⟩,
  ⟨3323795,3622212⟩,
  ⟨3323738,3622160⟩,
  ⟨3323680,3622108⟩,
  ⟨3323622,3622056⟩,
  ⟨3323565,3622004⟩,
  ⟨3323507,3621952⟩,
  ⟨3323450,3621900⟩,
  ⟨3323392,3621847⟩,
  ⟨3323334,3621795⟩,
  ⟨3323277,3621743⟩,
  ⟨3323219,3621691⟩,
  ⟨3323161,3621639⟩,
  ⟨3323104,3621587⟩,
  ⟨3323046,3621535⟩,
  ⟨3322989,3621483⟩,
  ⟨3322931,3621431⟩,
  ⟨3322873,3621379⟩,
  ⟨3322816,3621327⟩,
  ⟨3322758,3621275⟩,
  ⟨3322701,3621223⟩,
  ⟨3322643,3621171⟩,
  ⟨3322586,3621119⟩,
  ⟨3322528,3621067⟩,
  ⟨3322470,3621015⟩,
  ⟨3322413,3620963⟩,
  ⟨3322355,3620911⟩,
  ⟨3322298,3620859⟩,
  ⟨3322240,3620807⟩,
  ⟨3322183,3620755⟩
]

theorem screenA121100Block09920_09952 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09920 screenA121100Boundary09952 screenA121100Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9920 screenA121100Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09952_09984 : List CellEndpoint := [
  ⟨3322125,3620703⟩,
  ⟨3322068,3620651⟩,
  ⟨3322010,3620599⟩,
  ⟨3321953,3620547⟩,
  ⟨3321895,3620495⟩,
  ⟨3321838,3620443⟩,
  ⟨3321780,3620391⟩,
  ⟨3321723,3620339⟩,
  ⟨3321665,3620287⟩,
  ⟨3321608,3620235⟩,
  ⟨3321550,3620183⟩,
  ⟨3321493,3620131⟩,
  ⟨3321435,3620079⟩,
  ⟨3321378,3620027⟩,
  ⟨3321320,3619975⟩,
  ⟨3321263,3619923⟩,
  ⟨3321205,3619871⟩,
  ⟨3321148,3619819⟩,
  ⟨3321090,3619767⟩,
  ⟨3321033,3619716⟩,
  ⟨3320975,3619664⟩,
  ⟨3320918,3619612⟩,
  ⟨3320861,3619560⟩,
  ⟨3320803,3619508⟩,
  ⟨3320746,3619456⟩,
  ⟨3320688,3619404⟩,
  ⟨3320631,3619352⟩,
  ⟨3320573,3619300⟩,
  ⟨3320516,3619249⟩,
  ⟨3320459,3619197⟩,
  ⟨3320401,3619145⟩,
  ⟨3320344,3619093⟩
]

theorem screenA121100Block09952_09984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09952 screenA121100Boundary09984 screenA121100Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9952 screenA121100Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09984_10016 : List CellEndpoint := [
  ⟨3320286,3619041⟩,
  ⟨3320229,3618989⟩,
  ⟨3320172,3618938⟩,
  ⟨3320114,3618886⟩,
  ⟨3320057,3618834⟩,
  ⟨3320000,3618782⟩,
  ⟨3319942,3618730⟩,
  ⟨3319885,3618678⟩,
  ⟨3319827,3618627⟩,
  ⟨3319770,3618575⟩,
  ⟨3319713,3618523⟩,
  ⟨3319655,3618471⟩,
  ⟨3319598,3618419⟩,
  ⟨3319541,3618368⟩,
  ⟨3319483,3618316⟩,
  ⟨3319426,3618264⟩,
  ⟨3319369,3618212⟩,
  ⟨3319311,3618160⟩,
  ⟨3319254,3618109⟩,
  ⟨3319197,3618057⟩,
  ⟨3319139,3618005⟩,
  ⟨3319082,3617953⟩,
  ⟨3319025,3617902⟩,
  ⟨3318968,3617850⟩,
  ⟨3318910,3617798⟩,
  ⟨3318853,3617746⟩,
  ⟨3318796,3617695⟩,
  ⟨3318738,3617643⟩,
  ⟨3318681,3617591⟩,
  ⟨3318624,3617540⟩,
  ⟨3318567,3617488⟩,
  ⟨3318509,3617436⟩
]

theorem screenA121100Block09984_10016 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09984 screenA121100Boundary10016 screenA121100Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 9984 screenA121100Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10016_10048 : List CellEndpoint := [
  ⟨3318452,3617384⟩,
  ⟨3318395,3617333⟩,
  ⟨3318338,3617281⟩,
  ⟨3318280,3617229⟩,
  ⟨3318223,3617178⟩,
  ⟨3318166,3617126⟩,
  ⟨3318109,3617074⟩,
  ⟨3318052,3617023⟩,
  ⟨3317994,3616971⟩,
  ⟨3317937,3616919⟩,
  ⟨3317880,3616868⟩,
  ⟨3317823,3616816⟩,
  ⟨3317766,3616764⟩,
  ⟨3317708,3616713⟩,
  ⟨3317651,3616661⟩,
  ⟨3317594,3616609⟩,
  ⟨3317537,3616558⟩,
  ⟨3317480,3616506⟩,
  ⟨3317422,3616455⟩,
  ⟨3317365,3616403⟩,
  ⟨3317308,3616351⟩,
  ⟨3317251,3616300⟩,
  ⟨3317194,3616248⟩,
  ⟨3317137,3616197⟩,
  ⟨3317080,3616145⟩,
  ⟨3317022,3616093⟩,
  ⟨3316965,3616042⟩,
  ⟨3316908,3615990⟩,
  ⟨3316851,3615939⟩,
  ⟨3316794,3615887⟩,
  ⟨3316737,3615835⟩,
  ⟨3316680,3615784⟩
]

theorem screenA121100Block10016_10048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10016 screenA121100Boundary10048 screenA121100Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10016 screenA121100Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10048_10080 : List CellEndpoint := [
  ⟨3316623,3615732⟩,
  ⟨3316565,3615681⟩,
  ⟨3316508,3615629⟩,
  ⟨3316451,3615578⟩,
  ⟨3316394,3615526⟩,
  ⟨3316337,3615475⟩,
  ⟨3316280,3615423⟩,
  ⟨3316223,3615372⟩,
  ⟨3316166,3615320⟩,
  ⟨3316109,3615269⟩,
  ⟨3316052,3615217⟩,
  ⟨3315995,3615166⟩,
  ⟨3315938,3615114⟩,
  ⟨3315881,3615062⟩,
  ⟨3315824,3615011⟩,
  ⟨3315767,3614960⟩,
  ⟨3315709,3614908⟩,
  ⟨3315652,3614857⟩,
  ⟨3315595,3614805⟩,
  ⟨3315538,3614754⟩,
  ⟨3315481,3614702⟩,
  ⟨3315424,3614651⟩,
  ⟨3315367,3614599⟩,
  ⟨3315310,3614548⟩,
  ⟨3315253,3614496⟩,
  ⟨3315196,3614445⟩,
  ⟨3315139,3614393⟩,
  ⟨3315082,3614342⟩,
  ⟨3315025,3614291⟩,
  ⟨3314968,3614239⟩,
  ⟨3314911,3614188⟩,
  ⟨3314854,3614136⟩
]

theorem screenA121100Block10048_10080 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10048 screenA121100Boundary10080 screenA121100Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10048 screenA121100Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10080_10112 : List CellEndpoint := [
  ⟨3314797,3614085⟩,
  ⟨3314740,3614033⟩,
  ⟨3314683,3613982⟩,
  ⟨3314627,3613931⟩,
  ⟨3314570,3613879⟩,
  ⟨3314513,3613828⟩,
  ⟨3314456,3613776⟩,
  ⟨3314399,3613725⟩,
  ⟨3314342,3613674⟩,
  ⟨3314285,3613622⟩,
  ⟨3314228,3613571⟩,
  ⟨3314171,3613520⟩,
  ⟨3314114,3613468⟩,
  ⟨3314057,3613417⟩,
  ⟨3314000,3613365⟩,
  ⟨3313943,3613314⟩,
  ⟨3313886,3613263⟩,
  ⟨3313830,3613211⟩,
  ⟨3313773,3613160⟩,
  ⟨3313716,3613109⟩,
  ⟨3313659,3613057⟩,
  ⟨3313602,3613006⟩,
  ⟨3313545,3612955⟩,
  ⟨3313488,3612903⟩,
  ⟨3313431,3612852⟩,
  ⟨3313374,3612801⟩,
  ⟨3313318,3612750⟩,
  ⟨3313261,3612698⟩,
  ⟨3313204,3612647⟩,
  ⟨3313147,3612596⟩,
  ⟨3313090,3612544⟩,
  ⟨3313033,3612493⟩
]

theorem screenA121100Block10080_10112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10080 screenA121100Boundary10112 screenA121100Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10080 screenA121100Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10112_10144 : List CellEndpoint := [
  ⟨3312977,3612442⟩,
  ⟨3312920,3612391⟩,
  ⟨3312863,3612339⟩,
  ⟨3312806,3612288⟩,
  ⟨3312749,3612237⟩,
  ⟨3312693,3612186⟩,
  ⟨3312636,3612134⟩,
  ⟨3312579,3612083⟩,
  ⟨3312522,3612032⟩,
  ⟨3312465,3611981⟩,
  ⟨3312409,3611929⟩,
  ⟨3312352,3611878⟩,
  ⟨3312295,3611827⟩,
  ⟨3312238,3611776⟩,
  ⟨3312181,3611724⟩,
  ⟨3312125,3611673⟩,
  ⟨3312068,3611622⟩,
  ⟨3312011,3611571⟩,
  ⟨3311954,3611520⟩,
  ⟨3311898,3611468⟩,
  ⟨3311841,3611417⟩,
  ⟨3311784,3611366⟩,
  ⟨3311728,3611315⟩,
  ⟨3311671,3611264⟩,
  ⟨3311614,3611213⟩,
  ⟨3311557,3611161⟩,
  ⟨3311501,3611110⟩,
  ⟨3311444,3611059⟩,
  ⟨3311387,3611008⟩,
  ⟨3311331,3610957⟩,
  ⟨3311274,3610906⟩,
  ⟨3311217,3610855⟩
]

theorem screenA121100Block10112_10144 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10112 screenA121100Boundary10144 screenA121100Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10112 screenA121100Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10144_10176 : List CellEndpoint := [
  ⟨3311161,3610803⟩,
  ⟨3311104,3610752⟩,
  ⟨3311047,3610701⟩,
  ⟨3310990,3610650⟩,
  ⟨3310934,3610599⟩,
  ⟨3310877,3610548⟩,
  ⟨3310820,3610497⟩,
  ⟨3310764,3610446⟩,
  ⟨3310707,3610395⟩,
  ⟨3310651,3610343⟩,
  ⟨3310594,3610292⟩,
  ⟨3310537,3610241⟩,
  ⟨3310481,3610190⟩,
  ⟨3310424,3610139⟩,
  ⟨3310367,3610088⟩,
  ⟨3310311,3610037⟩,
  ⟨3310254,3609986⟩,
  ⟨3310197,3609935⟩,
  ⟨3310141,3609884⟩,
  ⟨3310084,3609833⟩,
  ⟨3310028,3609782⟩,
  ⟨3309971,3609731⟩,
  ⟨3309914,3609680⟩,
  ⟨3309858,3609629⟩,
  ⟨3309801,3609578⟩,
  ⟨3309745,3609527⟩,
  ⟨3309688,3609476⟩,
  ⟨3309631,3609425⟩,
  ⟨3309575,3609373⟩,
  ⟨3309518,3609322⟩,
  ⟨3309462,3609271⟩,
  ⟨3309405,3609220⟩
]

theorem screenA121100Block10144_10176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10144 screenA121100Boundary10176 screenA121100Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10144 screenA121100Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10176_10208 : List CellEndpoint := [
  ⟨3309349,3609169⟩,
  ⟨3309292,3609119⟩,
  ⟨3309236,3609068⟩,
  ⟨3309179,3609017⟩,
  ⟨3309122,3608966⟩,
  ⟨3309066,3608915⟩,
  ⟨3309009,3608864⟩,
  ⟨3308953,3608813⟩,
  ⟨3308896,3608762⟩,
  ⟨3308840,3608711⟩,
  ⟨3308783,3608660⟩,
  ⟨3308727,3608609⟩,
  ⟨3308670,3608558⟩,
  ⟨3308614,3608507⟩,
  ⟨3308557,3608456⟩,
  ⟨3308501,3608405⟩,
  ⟨3308444,3608354⟩,
  ⟨3308388,3608303⟩,
  ⟨3308331,3608252⟩,
  ⟨3308275,3608201⟩,
  ⟨3308218,3608151⟩,
  ⟨3308162,3608100⟩,
  ⟨3308105,3608049⟩,
  ⟨3308049,3607998⟩,
  ⟨3307992,3607947⟩,
  ⟨3307936,3607896⟩,
  ⟨3307880,3607845⟩,
  ⟨3307823,3607794⟩,
  ⟨3307767,3607743⟩,
  ⟨3307710,3607693⟩,
  ⟨3307654,3607642⟩,
  ⟨3307597,3607591⟩
]

theorem screenA121100Block10176_10208 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10176 screenA121100Boundary10208 screenA121100Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10176 screenA121100Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10208_10240 : List CellEndpoint := [
  ⟨3307541,3607540⟩,
  ⟨3307485,3607489⟩,
  ⟨3307428,3607438⟩,
  ⟨3307372,3607388⟩,
  ⟨3307315,3607337⟩,
  ⟨3307259,3607286⟩,
  ⟨3307203,3607235⟩,
  ⟨3307146,3607184⟩,
  ⟨3307090,3607133⟩,
  ⟨3307033,3607083⟩,
  ⟨3306977,3607032⟩,
  ⟨3306921,3606981⟩,
  ⟨3306864,3606930⟩,
  ⟨3306808,3606879⟩,
  ⟨3306752,3606829⟩,
  ⟨3306695,3606778⟩,
  ⟨3306639,3606727⟩,
  ⟨3306583,3606676⟩,
  ⟨3306526,3606625⟩,
  ⟨3306470,3606575⟩,
  ⟨3306414,3606524⟩,
  ⟨3306357,3606473⟩,
  ⟨3306301,3606422⟩,
  ⟨3306245,3606372⟩,
  ⟨3306188,3606321⟩,
  ⟨3306132,3606270⟩,
  ⟨3306076,3606219⟩,
  ⟨3306019,3606169⟩,
  ⟨3305963,3606118⟩,
  ⟨3305907,3606067⟩,
  ⟨3305850,3606016⟩,
  ⟨3305794,3605966⟩
]

theorem screenA121100Block10208_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10208 screenA121100Boundary10240 screenA121100Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10208 screenA121100Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows09728_09792 : List CellEndpoint := screenA121100Rows09728_09760++screenA121100Rows09760_09792
theorem screenA121100Block09728_09792 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09728 screenA121100Boundary09792 screenA121100Rows09728_09792 :=
  screenA121100Block09728_09760.append screenA121100Block09760_09792

def screenA121100Rows09792_09856 : List CellEndpoint := screenA121100Rows09792_09824++screenA121100Rows09824_09856
theorem screenA121100Block09792_09856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09792 screenA121100Boundary09856 screenA121100Rows09792_09856 :=
  screenA121100Block09792_09824.append screenA121100Block09824_09856

def screenA121100Rows09728_09856 : List CellEndpoint := screenA121100Rows09728_09792++screenA121100Rows09792_09856
theorem screenA121100Block09728_09856 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09728 screenA121100Boundary09856 screenA121100Rows09728_09856 :=
  screenA121100Block09728_09792.append screenA121100Block09792_09856

def screenA121100Rows09856_09920 : List CellEndpoint := screenA121100Rows09856_09888++screenA121100Rows09888_09920
theorem screenA121100Block09856_09920 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09856 screenA121100Boundary09920 screenA121100Rows09856_09920 :=
  screenA121100Block09856_09888.append screenA121100Block09888_09920

def screenA121100Rows09920_09984 : List CellEndpoint := screenA121100Rows09920_09952++screenA121100Rows09952_09984
theorem screenA121100Block09920_09984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09920 screenA121100Boundary09984 screenA121100Rows09920_09984 :=
  screenA121100Block09920_09952.append screenA121100Block09952_09984

def screenA121100Rows09856_09984 : List CellEndpoint := screenA121100Rows09856_09920++screenA121100Rows09920_09984
theorem screenA121100Block09856_09984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09856 screenA121100Boundary09984 screenA121100Rows09856_09984 :=
  screenA121100Block09856_09920.append screenA121100Block09920_09984

def screenA121100Rows09728_09984 : List CellEndpoint := screenA121100Rows09728_09856++screenA121100Rows09856_09984
theorem screenA121100Block09728_09984 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09728 screenA121100Boundary09984 screenA121100Rows09728_09984 :=
  screenA121100Block09728_09856.append screenA121100Block09856_09984

def screenA121100Rows09984_10048 : List CellEndpoint := screenA121100Rows09984_10016++screenA121100Rows10016_10048
theorem screenA121100Block09984_10048 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09984 screenA121100Boundary10048 screenA121100Rows09984_10048 :=
  screenA121100Block09984_10016.append screenA121100Block10016_10048

def screenA121100Rows10048_10112 : List CellEndpoint := screenA121100Rows10048_10080++screenA121100Rows10080_10112
theorem screenA121100Block10048_10112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10048 screenA121100Boundary10112 screenA121100Rows10048_10112 :=
  screenA121100Block10048_10080.append screenA121100Block10080_10112

def screenA121100Rows09984_10112 : List CellEndpoint := screenA121100Rows09984_10048++screenA121100Rows10048_10112
theorem screenA121100Block09984_10112 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09984 screenA121100Boundary10112 screenA121100Rows09984_10112 :=
  screenA121100Block09984_10048.append screenA121100Block10048_10112

def screenA121100Rows10112_10176 : List CellEndpoint := screenA121100Rows10112_10144++screenA121100Rows10144_10176
theorem screenA121100Block10112_10176 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10112 screenA121100Boundary10176 screenA121100Rows10112_10176 :=
  screenA121100Block10112_10144.append screenA121100Block10144_10176

def screenA121100Rows10176_10240 : List CellEndpoint := screenA121100Rows10176_10208++screenA121100Rows10208_10240
theorem screenA121100Block10176_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10176 screenA121100Boundary10240 screenA121100Rows10176_10240 :=
  screenA121100Block10176_10208.append screenA121100Block10208_10240

def screenA121100Rows10112_10240 : List CellEndpoint := screenA121100Rows10112_10176++screenA121100Rows10176_10240
theorem screenA121100Block10112_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10112 screenA121100Boundary10240 screenA121100Rows10112_10240 :=
  screenA121100Block10112_10176.append screenA121100Block10176_10240

def screenA121100Rows09984_10240 : List CellEndpoint := screenA121100Rows09984_10112++screenA121100Rows10112_10240
theorem screenA121100Block09984_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09984 screenA121100Boundary10240 screenA121100Rows09984_10240 :=
  screenA121100Block09984_10112.append screenA121100Block10112_10240

def screenA121100Rows09728_10240 : List CellEndpoint := screenA121100Rows09728_09984++screenA121100Rows09984_10240
theorem screenA121100Block09728_10240 : GridCertificateBlock screenA121100Parameters screenA121100Boundary09728 screenA121100Boundary10240 screenA121100Rows09728_10240 :=
  screenA121100Block09728_09984.append screenA121100Block09984_10240

end V8.RealModel.ScreenGrid
