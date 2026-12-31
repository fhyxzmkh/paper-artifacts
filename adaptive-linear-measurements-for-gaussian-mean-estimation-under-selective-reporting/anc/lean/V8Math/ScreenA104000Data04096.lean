import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows04096_04128 : List CellEndpoint := [
  ⟨3750398,4017505⟩,
  ⟨3750275,4017390⟩,
  ⟨3750153,4017275⟩,
  ⟨3750030,4017160⟩,
  ⟨3749908,4017045⟩,
  ⟨3749786,4016930⟩,
  ⟨3749664,4016815⟩,
  ⟨3749541,4016700⟩,
  ⟨3749419,4016585⟩,
  ⟨3749297,4016470⟩,
  ⟨3749175,4016355⟩,
  ⟨3749052,4016240⟩,
  ⟨3748930,4016125⟩,
  ⟨3748808,4016011⟩,
  ⟨3748686,4015896⟩,
  ⟨3748564,4015781⟩,
  ⟨3748442,4015667⟩,
  ⟨3748320,4015552⟩,
  ⟨3748198,4015437⟩,
  ⟨3748076,4015323⟩,
  ⟨3747954,4015208⟩,
  ⟨3747832,4015093⟩,
  ⟨3747710,4014979⟩,
  ⟨3747589,4014864⟩,
  ⟨3747467,4014750⟩,
  ⟨3747345,4014635⟩,
  ⟨3747223,4014521⟩,
  ⟨3747101,4014406⟩,
  ⟨3746980,4014292⟩,
  ⟨3746858,4014178⟩,
  ⟨3746736,4014063⟩,
  ⟨3746615,4013949⟩
]

theorem screenA104000Block04096_04128 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary04128 screenA104000Rows04096_04128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4096 screenA104000Rows04096_04128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04128_04160 : List CellEndpoint := [
  ⟨3746493,4013835⟩,
  ⟨3746372,4013720⟩,
  ⟨3746250,4013606⟩,
  ⟨3746128,4013492⟩,
  ⟨3746007,4013378⟩,
  ⟨3745885,4013263⟩,
  ⟨3745764,4013149⟩,
  ⟨3745643,4013035⟩,
  ⟨3745521,4012921⟩,
  ⟨3745400,4012807⟩,
  ⟨3745278,4012693⟩,
  ⟨3745157,4012579⟩,
  ⟨3745036,4012465⟩,
  ⟨3744915,4012351⟩,
  ⟨3744793,4012237⟩,
  ⟨3744672,4012123⟩,
  ⟨3744551,4012009⟩,
  ⟨3744430,4011895⟩,
  ⟨3744309,4011781⟩,
  ⟨3744187,4011667⟩,
  ⟨3744066,4011553⟩,
  ⟨3743945,4011440⟩,
  ⟨3743824,4011326⟩,
  ⟨3743703,4011212⟩,
  ⟨3743582,4011098⟩,
  ⟨3743461,4010985⟩,
  ⟨3743340,4010871⟩,
  ⟨3743219,4010757⟩,
  ⟨3743098,4010644⟩,
  ⟨3742978,4010530⟩,
  ⟨3742857,4010417⟩,
  ⟨3742736,4010303⟩
]

theorem screenA104000Block04128_04160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04128 screenA104000Boundary04160 screenA104000Rows04128_04160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4128 screenA104000Rows04128_04160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04160_04192 : List CellEndpoint := [
  ⟨3742615,4010190⟩,
  ⟨3742494,4010076⟩,
  ⟨3742374,4009963⟩,
  ⟨3742253,4009849⟩,
  ⟨3742132,4009736⟩,
  ⟨3742012,4009622⟩,
  ⟨3741891,4009509⟩,
  ⟨3741770,4009396⟩,
  ⟨3741650,4009282⟩,
  ⟨3741529,4009169⟩,
  ⟨3741409,4009056⟩,
  ⟨3741288,4008942⟩,
  ⟨3741168,4008829⟩,
  ⟨3741047,4008716⟩,
  ⟨3740927,4008603⟩,
  ⟨3740806,4008490⟩,
  ⟨3740686,4008376⟩,
  ⟨3740566,4008263⟩,
  ⟨3740445,4008150⟩,
  ⟨3740325,4008037⟩,
  ⟨3740205,4007924⟩,
  ⟨3740084,4007811⟩,
  ⟨3739964,4007698⟩,
  ⟨3739844,4007585⟩,
  ⟨3739724,4007472⟩,
  ⟨3739604,4007359⟩,
  ⟨3739484,4007246⟩,
  ⟨3739363,4007133⟩,
  ⟨3739243,4007021⟩,
  ⟨3739123,4006908⟩,
  ⟨3739003,4006795⟩,
  ⟨3738883,4006682⟩
]

theorem screenA104000Block04160_04192 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04160 screenA104000Boundary04192 screenA104000Rows04160_04192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4160 screenA104000Rows04160_04192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04192_04224 : List CellEndpoint := [
  ⟨3738763,4006569⟩,
  ⟨3738643,4006457⟩,
  ⟨3738523,4006344⟩,
  ⟨3738403,4006231⟩,
  ⟨3738284,4006119⟩,
  ⟨3738164,4006006⟩,
  ⟨3738044,4005893⟩,
  ⟨3737924,4005781⟩,
  ⟨3737804,4005668⟩,
  ⟨3737685,4005556⟩,
  ⟨3737565,4005443⟩,
  ⟨3737445,4005331⟩,
  ⟨3737325,4005218⟩,
  ⟨3737206,4005106⟩,
  ⟨3737086,4004993⟩,
  ⟨3736967,4004881⟩,
  ⟨3736847,4004769⟩,
  ⟨3736727,4004656⟩,
  ⟨3736608,4004544⟩,
  ⟨3736488,4004432⟩,
  ⟨3736369,4004319⟩,
  ⟨3736249,4004207⟩,
  ⟨3736130,4004095⟩,
  ⟨3736011,4003983⟩,
  ⟨3735891,4003871⟩,
  ⟨3735772,4003758⟩,
  ⟨3735653,4003646⟩,
  ⟨3735533,4003534⟩,
  ⟨3735414,4003422⟩,
  ⟨3735295,4003310⟩,
  ⟨3735175,4003198⟩,
  ⟨3735056,4003086⟩
]

theorem screenA104000Block04192_04224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04192 screenA104000Boundary04224 screenA104000Rows04192_04224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4192 screenA104000Rows04192_04224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04224_04256 : List CellEndpoint := [
  ⟨3734937,4002974⟩,
  ⟨3734818,4002862⟩,
  ⟨3734699,4002750⟩,
  ⟨3734580,4002638⟩,
  ⟨3734461,4002526⟩,
  ⟨3734342,4002414⟩,
  ⟨3734223,4002303⟩,
  ⟨3734104,4002191⟩,
  ⟨3733985,4002079⟩,
  ⟨3733866,4001967⟩,
  ⟨3733747,4001855⟩,
  ⟨3733628,4001744⟩,
  ⟨3733509,4001632⟩,
  ⟨3733390,4001520⟩,
  ⟨3733271,4001409⟩,
  ⟨3733152,4001297⟩,
  ⟨3733034,4001185⟩,
  ⟨3732915,4001074⟩,
  ⟨3732796,4000962⟩,
  ⟨3732677,4000851⟩,
  ⟨3732559,4000739⟩,
  ⟨3732440,4000628⟩,
  ⟨3732321,4000516⟩,
  ⟨3732203,4000405⟩,
  ⟨3732084,4000293⟩,
  ⟨3731966,4000182⟩,
  ⟨3731847,4000071⟩,
  ⟨3731728,3999959⟩,
  ⟨3731610,3999848⟩,
  ⟨3731492,3999737⟩,
  ⟨3731373,3999625⟩,
  ⟨3731255,3999514⟩
]

theorem screenA104000Block04224_04256 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04224 screenA104000Boundary04256 screenA104000Rows04224_04256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4224 screenA104000Rows04224_04256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04256_04288 : List CellEndpoint := [
  ⟨3731136,3999403⟩,
  ⟨3731018,3999292⟩,
  ⟨3730900,3999180⟩,
  ⟨3730781,3999069⟩,
  ⟨3730663,3998958⟩,
  ⟨3730545,3998847⟩,
  ⟨3730426,3998736⟩,
  ⟨3730308,3998625⟩,
  ⟨3730190,3998514⟩,
  ⟨3730072,3998403⟩,
  ⟨3729954,3998292⟩,
  ⟨3729835,3998181⟩,
  ⟨3729717,3998070⟩,
  ⟨3729599,3997959⟩,
  ⟨3729481,3997848⟩,
  ⟨3729363,3997737⟩,
  ⟨3729245,3997626⟩,
  ⟨3729127,3997515⟩,
  ⟨3729009,3997405⟩,
  ⟨3728891,3997294⟩,
  ⟨3728773,3997183⟩,
  ⟨3728656,3997072⟩,
  ⟨3728538,3996962⟩,
  ⟨3728420,3996851⟩,
  ⟨3728302,3996740⟩,
  ⟨3728184,3996630⟩,
  ⟨3728066,3996519⟩,
  ⟨3727949,3996408⟩,
  ⟨3727831,3996298⟩,
  ⟨3727713,3996187⟩,
  ⟨3727596,3996077⟩,
  ⟨3727478,3995966⟩
]

theorem screenA104000Block04256_04288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04256 screenA104000Boundary04288 screenA104000Rows04256_04288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4256 screenA104000Rows04256_04288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04288_04320 : List CellEndpoint := [
  ⟨3727360,3995856⟩,
  ⟨3727243,3995745⟩,
  ⟨3727125,3995635⟩,
  ⟨3727008,3995524⟩,
  ⟨3726890,3995414⟩,
  ⟨3726773,3995304⟩,
  ⟨3726655,3995193⟩,
  ⟨3726538,3995083⟩,
  ⟨3726420,3994973⟩,
  ⟨3726303,3994862⟩,
  ⟨3726186,3994752⟩,
  ⟨3726068,3994642⟩,
  ⟨3725951,3994531⟩,
  ⟨3725834,3994421⟩,
  ⟨3725716,3994311⟩,
  ⟨3725599,3994201⟩,
  ⟨3725482,3994091⟩,
  ⟨3725365,3993981⟩,
  ⟨3725247,3993871⟩,
  ⟨3725130,3993761⟩,
  ⟨3725013,3993651⟩,
  ⟨3724896,3993541⟩,
  ⟨3724779,3993431⟩,
  ⟨3724662,3993321⟩,
  ⟨3724545,3993211⟩,
  ⟨3724428,3993101⟩,
  ⟨3724311,3992991⟩,
  ⟨3724194,3992881⟩,
  ⟨3724077,3992771⟩,
  ⟨3723960,3992661⟩,
  ⟨3723843,3992551⟩,
  ⟨3723726,3992442⟩
]

theorem screenA104000Block04288_04320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04288 screenA104000Boundary04320 screenA104000Rows04288_04320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4288 screenA104000Rows04288_04320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04320_04352 : List CellEndpoint := [
  ⟨3723609,3992332⟩,
  ⟨3723492,3992222⟩,
  ⟨3723376,3992112⟩,
  ⟨3723259,3992003⟩,
  ⟨3723142,3991893⟩,
  ⟨3723025,3991783⟩,
  ⟨3722909,3991674⟩,
  ⟨3722792,3991564⟩,
  ⟨3722675,3991455⟩,
  ⟨3722559,3991345⟩,
  ⟨3722442,3991236⟩,
  ⟨3722325,3991126⟩,
  ⟨3722209,3991017⟩,
  ⟨3722092,3990907⟩,
  ⟨3721976,3990798⟩,
  ⟨3721859,3990688⟩,
  ⟨3721743,3990579⟩,
  ⟨3721626,3990469⟩,
  ⟨3721510,3990360⟩,
  ⟨3721393,3990251⟩,
  ⟨3721277,3990141⟩,
  ⟨3721161,3990032⟩,
  ⟨3721044,3989923⟩,
  ⟨3720928,3989814⟩,
  ⟨3720812,3989704⟩,
  ⟨3720695,3989595⟩,
  ⟨3720579,3989486⟩,
  ⟨3720463,3989377⟩,
  ⟨3720347,3989268⟩,
  ⟨3720231,3989159⟩,
  ⟨3720114,3989050⟩,
  ⟨3719998,3988940⟩
]

theorem screenA104000Block04320_04352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04320 screenA104000Boundary04352 screenA104000Rows04320_04352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4320 screenA104000Rows04320_04352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04352_04384 : List CellEndpoint := [
  ⟨3719882,3988831⟩,
  ⟨3719766,3988722⟩,
  ⟨3719650,3988613⟩,
  ⟨3719534,3988504⟩,
  ⟨3719418,3988395⟩,
  ⟨3719302,3988287⟩,
  ⟨3719186,3988178⟩,
  ⟨3719070,3988069⟩,
  ⟨3718954,3987960⟩,
  ⟨3718838,3987851⟩,
  ⟨3718722,3987742⟩,
  ⟨3718607,3987633⟩,
  ⟨3718491,3987525⟩,
  ⟨3718375,3987416⟩,
  ⟨3718259,3987307⟩,
  ⟨3718143,3987198⟩,
  ⟨3718028,3987090⟩,
  ⟨3717912,3986981⟩,
  ⟨3717796,3986873⟩,
  ⟨3717681,3986764⟩,
  ⟨3717565,3986655⟩,
  ⟨3717449,3986547⟩,
  ⟨3717334,3986438⟩,
  ⟨3717218,3986330⟩,
  ⟨3717103,3986221⟩,
  ⟨3716987,3986113⟩,
  ⟨3716872,3986004⟩,
  ⟨3716756,3985896⟩,
  ⟨3716641,3985787⟩,
  ⟨3716525,3985679⟩,
  ⟨3716410,3985571⟩,
  ⟨3716295,3985462⟩
]

theorem screenA104000Block04352_04384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04352 screenA104000Boundary04384 screenA104000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4352 screenA104000Rows04352_04384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04384_04416 : List CellEndpoint := [
  ⟨3716179,3985354⟩,
  ⟨3716064,3985246⟩,
  ⟨3715949,3985137⟩,
  ⟨3715833,3985029⟩,
  ⟨3715718,3984921⟩,
  ⟨3715603,3984813⟩,
  ⟨3715487,3984704⟩,
  ⟨3715372,3984596⟩,
  ⟨3715257,3984488⟩,
  ⟨3715142,3984380⟩,
  ⟨3715027,3984272⟩,
  ⟨3714912,3984164⟩,
  ⟨3714797,3984056⟩,
  ⟨3714682,3983948⟩,
  ⟨3714567,3983840⟩,
  ⟨3714452,3983732⟩,
  ⟨3714337,3983624⟩,
  ⟨3714222,3983516⟩,
  ⟨3714107,3983408⟩,
  ⟨3713992,3983300⟩,
  ⟨3713877,3983192⟩,
  ⟨3713762,3983084⟩,
  ⟨3713647,3982976⟩,
  ⟨3713532,3982868⟩,
  ⟨3713417,3982761⟩,
  ⟨3713303,3982653⟩,
  ⟨3713188,3982545⟩,
  ⟨3713073,3982437⟩,
  ⟨3712958,3982330⟩,
  ⟨3712844,3982222⟩,
  ⟨3712729,3982114⟩,
  ⟨3712614,3982007⟩
]

theorem screenA104000Block04384_04416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04384 screenA104000Boundary04416 screenA104000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4384 screenA104000Rows04384_04416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04416_04448 : List CellEndpoint := [
  ⟨3712500,3981899⟩,
  ⟨3712385,3981791⟩,
  ⟨3712271,3981684⟩,
  ⟨3712156,3981576⟩,
  ⟨3712041,3981469⟩,
  ⟨3711927,3981361⟩,
  ⟨3711812,3981254⟩,
  ⟨3711698,3981146⟩,
  ⟨3711584,3981039⟩,
  ⟨3711469,3980931⟩,
  ⟨3711355,3980824⟩,
  ⟨3711240,3980716⟩,
  ⟨3711126,3980609⟩,
  ⟨3711012,3980502⟩,
  ⟨3710897,3980394⟩,
  ⟨3710783,3980287⟩,
  ⟨3710669,3980180⟩,
  ⟨3710555,3980072⟩,
  ⟨3710440,3979965⟩,
  ⟨3710326,3979858⟩,
  ⟨3710212,3979751⟩,
  ⟨3710098,3979644⟩,
  ⟨3709984,3979536⟩,
  ⟨3709870,3979429⟩,
  ⟨3709755,3979322⟩,
  ⟨3709641,3979215⟩,
  ⟨3709527,3979108⟩,
  ⟨3709413,3979001⟩,
  ⟨3709299,3978894⟩,
  ⟨3709185,3978787⟩,
  ⟨3709071,3978680⟩,
  ⟨3708957,3978573⟩
]

theorem screenA104000Block04416_04448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04416 screenA104000Boundary04448 screenA104000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4416 screenA104000Rows04416_04448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04448_04480 : List CellEndpoint := [
  ⟨3708844,3978466⟩,
  ⟨3708730,3978359⟩,
  ⟨3708616,3978252⟩,
  ⟨3708502,3978145⟩,
  ⟨3708388,3978039⟩,
  ⟨3708274,3977932⟩,
  ⟨3708161,3977825⟩,
  ⟨3708047,3977718⟩,
  ⟨3707933,3977611⟩,
  ⟨3707819,3977505⟩,
  ⟨3707706,3977398⟩,
  ⟨3707592,3977291⟩,
  ⟨3707478,3977185⟩,
  ⟨3707365,3977078⟩,
  ⟨3707251,3976971⟩,
  ⟨3707138,3976865⟩,
  ⟨3707024,3976758⟩,
  ⟨3706911,3976651⟩,
  ⟨3706797,3976545⟩,
  ⟨3706684,3976438⟩,
  ⟨3706570,3976332⟩,
  ⟨3706457,3976225⟩,
  ⟨3706343,3976119⟩,
  ⟨3706230,3976012⟩,
  ⟨3706116,3975906⟩,
  ⟨3706003,3975800⟩,
  ⟨3705890,3975693⟩,
  ⟨3705776,3975587⟩,
  ⟨3705663,3975481⟩,
  ⟨3705550,3975374⟩,
  ⟨3705437,3975268⟩,
  ⟨3705324,3975162⟩
]

theorem screenA104000Block04448_04480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04448 screenA104000Boundary04480 screenA104000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4448 screenA104000Rows04448_04480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04480_04512 : List CellEndpoint := [
  ⟨3705210,3975055⟩,
  ⟨3705097,3974949⟩,
  ⟨3704984,3974843⟩,
  ⟨3704871,3974737⟩,
  ⟨3704758,3974631⟩,
  ⟨3704645,3974524⟩,
  ⟨3704532,3974418⟩,
  ⟨3704419,3974312⟩,
  ⟨3704306,3974206⟩,
  ⟨3704193,3974100⟩,
  ⟨3704080,3973994⟩,
  ⟨3703967,3973888⟩,
  ⟨3703854,3973782⟩,
  ⟨3703741,3973676⟩,
  ⟨3703628,3973570⟩,
  ⟨3703515,3973464⟩,
  ⟨3703402,3973358⟩,
  ⟨3703289,3973252⟩,
  ⟨3703177,3973146⟩,
  ⟨3703064,3973041⟩,
  ⟨3702951,3972935⟩,
  ⟨3702838,3972829⟩,
  ⟨3702726,3972723⟩,
  ⟨3702613,3972617⟩,
  ⟨3702500,3972512⟩,
  ⟨3702388,3972406⟩,
  ⟨3702275,3972300⟩,
  ⟨3702162,3972194⟩,
  ⟨3702050,3972089⟩,
  ⟨3701937,3971983⟩,
  ⟨3701825,3971877⟩,
  ⟨3701712,3971772⟩
]

theorem screenA104000Block04480_04512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04480 screenA104000Boundary04512 screenA104000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4480 screenA104000Rows04480_04512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04512_04544 : List CellEndpoint := [
  ⟨3701600,3971666⟩,
  ⟨3701487,3971561⟩,
  ⟨3701375,3971455⟩,
  ⟨3701262,3971350⟩,
  ⟨3701150,3971244⟩,
  ⟨3701038,3971139⟩,
  ⟨3700925,3971033⟩,
  ⟨3700813,3970928⟩,
  ⟨3700701,3970822⟩,
  ⟨3700588,3970717⟩,
  ⟨3700476,3970612⟩,
  ⟨3700364,3970506⟩,
  ⟨3700252,3970401⟩,
  ⟨3700139,3970296⟩,
  ⟨3700027,3970190⟩,
  ⟨3699915,3970085⟩,
  ⟨3699803,3969980⟩,
  ⟨3699691,3969875⟩,
  ⟨3699579,3969769⟩,
  ⟨3699467,3969664⟩,
  ⟨3699354,3969559⟩,
  ⟨3699242,3969454⟩,
  ⟨3699130,3969349⟩,
  ⟨3699018,3969244⟩,
  ⟨3698906,3969139⟩,
  ⟨3698794,3969033⟩,
  ⟨3698683,3968928⟩,
  ⟨3698571,3968823⟩,
  ⟨3698459,3968718⟩,
  ⟨3698347,3968613⟩,
  ⟨3698235,3968508⟩,
  ⟨3698123,3968403⟩
]

theorem screenA104000Block04512_04544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04512 screenA104000Boundary04544 screenA104000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4512 screenA104000Rows04512_04544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04544_04576 : List CellEndpoint := [
  ⟨3698011,3968299⟩,
  ⟨3697900,3968194⟩,
  ⟨3697788,3968089⟩,
  ⟨3697676,3967984⟩,
  ⟨3697564,3967879⟩,
  ⟨3697453,3967774⟩,
  ⟨3697341,3967669⟩,
  ⟨3697229,3967565⟩,
  ⟨3697118,3967460⟩,
  ⟨3697006,3967355⟩,
  ⟨3696895,3967250⟩,
  ⟨3696783,3967146⟩,
  ⟨3696671,3967041⟩,
  ⟨3696560,3966936⟩,
  ⟨3696448,3966832⟩,
  ⟨3696337,3966727⟩,
  ⟨3696226,3966623⟩,
  ⟨3696114,3966518⟩,
  ⟨3696003,3966414⟩,
  ⟨3695891,3966309⟩,
  ⟨3695780,3966204⟩,
  ⟨3695669,3966100⟩,
  ⟨3695557,3965996⟩,
  ⟨3695446,3965891⟩,
  ⟨3695335,3965787⟩,
  ⟨3695223,3965682⟩,
  ⟨3695112,3965578⟩,
  ⟨3695001,3965473⟩,
  ⟨3694890,3965369⟩,
  ⟨3694779,3965265⟩,
  ⟨3694667,3965160⟩,
  ⟨3694556,3965056⟩
]

theorem screenA104000Block04544_04576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04544 screenA104000Boundary04576 screenA104000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4544 screenA104000Rows04544_04576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04576_04608 : List CellEndpoint := [
  ⟨3694445,3964952⟩,
  ⟨3694334,3964848⟩,
  ⟨3694223,3964743⟩,
  ⟨3694112,3964639⟩,
  ⟨3694001,3964535⟩,
  ⟨3693890,3964431⟩,
  ⟨3693779,3964327⟩,
  ⟨3693668,3964223⟩,
  ⟨3693557,3964119⟩,
  ⟨3693446,3964014⟩,
  ⟨3693335,3963910⟩,
  ⟨3693224,3963806⟩,
  ⟨3693113,3963702⟩,
  ⟨3693003,3963598⟩,
  ⟨3692892,3963494⟩,
  ⟨3692781,3963390⟩,
  ⟨3692670,3963286⟩,
  ⟨3692559,3963182⟩,
  ⟨3692449,3963079⟩,
  ⟨3692338,3962975⟩,
  ⟨3692227,3962871⟩,
  ⟨3692117,3962767⟩,
  ⟨3692006,3962663⟩,
  ⟨3691895,3962559⟩,
  ⟨3691785,3962456⟩,
  ⟨3691674,3962352⟩,
  ⟨3691564,3962248⟩,
  ⟨3691453,3962144⟩,
  ⟨3691342,3962041⟩,
  ⟨3691232,3961937⟩,
  ⟨3691122,3961833⟩,
  ⟨3691011,3961730⟩
]

theorem screenA104000Block04576_04608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04576 screenA104000Boundary04608 screenA104000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 4576 screenA104000Rows04576_04608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows04096_04160 : List CellEndpoint := screenA104000Rows04096_04128++screenA104000Rows04128_04160
theorem screenA104000Block04096_04160 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary04160 screenA104000Rows04096_04160 :=
  screenA104000Block04096_04128.append screenA104000Block04128_04160

def screenA104000Rows04160_04224 : List CellEndpoint := screenA104000Rows04160_04192++screenA104000Rows04192_04224
theorem screenA104000Block04160_04224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04160 screenA104000Boundary04224 screenA104000Rows04160_04224 :=
  screenA104000Block04160_04192.append screenA104000Block04192_04224

def screenA104000Rows04096_04224 : List CellEndpoint := screenA104000Rows04096_04160++screenA104000Rows04160_04224
theorem screenA104000Block04096_04224 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary04224 screenA104000Rows04096_04224 :=
  screenA104000Block04096_04160.append screenA104000Block04160_04224

def screenA104000Rows04224_04288 : List CellEndpoint := screenA104000Rows04224_04256++screenA104000Rows04256_04288
theorem screenA104000Block04224_04288 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04224 screenA104000Boundary04288 screenA104000Rows04224_04288 :=
  screenA104000Block04224_04256.append screenA104000Block04256_04288

def screenA104000Rows04288_04352 : List CellEndpoint := screenA104000Rows04288_04320++screenA104000Rows04320_04352
theorem screenA104000Block04288_04352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04288 screenA104000Boundary04352 screenA104000Rows04288_04352 :=
  screenA104000Block04288_04320.append screenA104000Block04320_04352

def screenA104000Rows04224_04352 : List CellEndpoint := screenA104000Rows04224_04288++screenA104000Rows04288_04352
theorem screenA104000Block04224_04352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04224 screenA104000Boundary04352 screenA104000Rows04224_04352 :=
  screenA104000Block04224_04288.append screenA104000Block04288_04352

def screenA104000Rows04096_04352 : List CellEndpoint := screenA104000Rows04096_04224++screenA104000Rows04224_04352
theorem screenA104000Block04096_04352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary04352 screenA104000Rows04096_04352 :=
  screenA104000Block04096_04224.append screenA104000Block04224_04352

def screenA104000Rows04352_04416 : List CellEndpoint := screenA104000Rows04352_04384++screenA104000Rows04384_04416
theorem screenA104000Block04352_04416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04352 screenA104000Boundary04416 screenA104000Rows04352_04416 :=
  screenA104000Block04352_04384.append screenA104000Block04384_04416

def screenA104000Rows04416_04480 : List CellEndpoint := screenA104000Rows04416_04448++screenA104000Rows04448_04480
theorem screenA104000Block04416_04480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04416 screenA104000Boundary04480 screenA104000Rows04416_04480 :=
  screenA104000Block04416_04448.append screenA104000Block04448_04480

def screenA104000Rows04352_04480 : List CellEndpoint := screenA104000Rows04352_04416++screenA104000Rows04416_04480
theorem screenA104000Block04352_04480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04352 screenA104000Boundary04480 screenA104000Rows04352_04480 :=
  screenA104000Block04352_04416.append screenA104000Block04416_04480

def screenA104000Rows04480_04544 : List CellEndpoint := screenA104000Rows04480_04512++screenA104000Rows04512_04544
theorem screenA104000Block04480_04544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04480 screenA104000Boundary04544 screenA104000Rows04480_04544 :=
  screenA104000Block04480_04512.append screenA104000Block04512_04544

def screenA104000Rows04544_04608 : List CellEndpoint := screenA104000Rows04544_04576++screenA104000Rows04576_04608
theorem screenA104000Block04544_04608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04544 screenA104000Boundary04608 screenA104000Rows04544_04608 :=
  screenA104000Block04544_04576.append screenA104000Block04576_04608

def screenA104000Rows04480_04608 : List CellEndpoint := screenA104000Rows04480_04544++screenA104000Rows04544_04608
theorem screenA104000Block04480_04608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04480 screenA104000Boundary04608 screenA104000Rows04480_04608 :=
  screenA104000Block04480_04544.append screenA104000Block04544_04608

def screenA104000Rows04352_04608 : List CellEndpoint := screenA104000Rows04352_04480++screenA104000Rows04480_04608
theorem screenA104000Block04352_04608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04352 screenA104000Boundary04608 screenA104000Rows04352_04608 :=
  screenA104000Block04352_04480.append screenA104000Block04480_04608

def screenA104000Rows04096_04608 : List CellEndpoint := screenA104000Rows04096_04352++screenA104000Rows04352_04608
theorem screenA104000Block04096_04608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary04096 screenA104000Boundary04608 screenA104000Rows04096_04608 :=
  screenA104000Block04096_04352.append screenA104000Block04352_04608

end V8.RealModel.ScreenGrid
