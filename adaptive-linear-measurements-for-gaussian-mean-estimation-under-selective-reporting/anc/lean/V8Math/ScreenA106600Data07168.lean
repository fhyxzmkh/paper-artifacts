import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows07168_07200 : List CellEndpoint := [
  ⟨3466025,3751801⟩,
  ⟨3465949,3751731⟩,
  ⟨3465874,3751661⟩,
  ⟨3465798,3751591⟩,
  ⟨3465723,3751521⟩,
  ⟨3465647,3751451⟩,
  ⟨3465572,3751382⟩,
  ⟨3465496,3751312⟩,
  ⟨3465421,3751242⟩,
  ⟨3465345,3751172⟩,
  ⟨3465270,3751102⟩,
  ⟨3465194,3751032⟩,
  ⟨3465119,3750962⟩,
  ⟨3465043,3750893⟩,
  ⟨3464968,3750823⟩,
  ⟨3464893,3750753⟩,
  ⟨3464817,3750683⟩,
  ⟨3464742,3750613⟩,
  ⟨3464666,3750544⟩,
  ⟨3464591,3750474⟩,
  ⟨3464516,3750404⟩,
  ⟨3464440,3750334⟩,
  ⟨3464365,3750264⟩,
  ⟨3464290,3750195⟩,
  ⟨3464214,3750125⟩,
  ⟨3464139,3750055⟩,
  ⟨3464064,3749986⟩,
  ⟨3463988,3749916⟩,
  ⟨3463913,3749846⟩,
  ⟨3463838,3749776⟩,
  ⟨3463763,3749707⟩,
  ⟨3463687,3749637⟩
]

theorem screenA106600Block07168_07200 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary07200 screenA106600Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7168 screenA106600Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07200_07232 : List CellEndpoint := [
  ⟨3463612,3749567⟩,
  ⟨3463537,3749498⟩,
  ⟨3463462,3749428⟩,
  ⟨3463386,3749358⟩,
  ⟨3463311,3749289⟩,
  ⟨3463236,3749219⟩,
  ⟨3463161,3749150⟩,
  ⟨3463085,3749080⟩,
  ⟨3463010,3749010⟩,
  ⟨3462935,3748941⟩,
  ⟨3462860,3748871⟩,
  ⟨3462785,3748802⟩,
  ⟨3462710,3748732⟩,
  ⟨3462634,3748663⟩,
  ⟨3462559,3748593⟩,
  ⟨3462484,3748523⟩,
  ⟨3462409,3748454⟩,
  ⟨3462334,3748384⟩,
  ⟨3462259,3748315⟩,
  ⟨3462184,3748245⟩,
  ⟨3462109,3748176⟩,
  ⟨3462034,3748106⟩,
  ⟨3461959,3748037⟩,
  ⟨3461883,3747967⟩,
  ⟨3461808,3747898⟩,
  ⟨3461733,3747828⟩,
  ⟨3461658,3747759⟩,
  ⟨3461583,3747690⟩,
  ⟨3461508,3747620⟩,
  ⟨3461433,3747551⟩,
  ⟨3461358,3747481⟩,
  ⟨3461283,3747412⟩
]

theorem screenA106600Block07200_07232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07200 screenA106600Boundary07232 screenA106600Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7200 screenA106600Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07232_07264 : List CellEndpoint := [
  ⟨3461208,3747343⟩,
  ⟨3461133,3747273⟩,
  ⟨3461058,3747204⟩,
  ⟨3460984,3747134⟩,
  ⟨3460909,3747065⟩,
  ⟨3460834,3746996⟩,
  ⟨3460759,3746926⟩,
  ⟨3460684,3746857⟩,
  ⟨3460609,3746788⟩,
  ⟨3460534,3746718⟩,
  ⟨3460459,3746649⟩,
  ⟨3460384,3746580⟩,
  ⟨3460309,3746510⟩,
  ⟨3460234,3746441⟩,
  ⟨3460160,3746372⟩,
  ⟨3460085,3746303⟩,
  ⟨3460010,3746233⟩,
  ⟨3459935,3746164⟩,
  ⟨3459860,3746095⟩,
  ⟨3459785,3746026⟩,
  ⟨3459711,3745956⟩,
  ⟨3459636,3745887⟩,
  ⟨3459561,3745818⟩,
  ⟨3459486,3745749⟩,
  ⟨3459411,3745680⟩,
  ⟨3459337,3745610⟩,
  ⟨3459262,3745541⟩,
  ⟨3459187,3745472⟩,
  ⟨3459112,3745403⟩,
  ⟨3459038,3745334⟩,
  ⟨3458963,3745265⟩,
  ⟨3458888,3745195⟩
]

theorem screenA106600Block07232_07264 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07232 screenA106600Boundary07264 screenA106600Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7232 screenA106600Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07264_07296 : List CellEndpoint := [
  ⟨3458814,3745126⟩,
  ⟨3458739,3745057⟩,
  ⟨3458664,3744988⟩,
  ⟨3458590,3744919⟩,
  ⟨3458515,3744850⟩,
  ⟨3458440,3744781⟩,
  ⟨3458366,3744712⟩,
  ⟨3458291,3744643⟩,
  ⟨3458216,3744574⟩,
  ⟨3458142,3744505⟩,
  ⟨3458067,3744436⟩,
  ⟨3457992,3744366⟩,
  ⟨3457918,3744297⟩,
  ⟨3457843,3744228⟩,
  ⟨3457769,3744159⟩,
  ⟨3457694,3744090⟩,
  ⟨3457619,3744021⟩,
  ⟨3457545,3743952⟩,
  ⟨3457470,3743883⟩,
  ⟨3457396,3743815⟩,
  ⟨3457321,3743746⟩,
  ⟨3457247,3743677⟩,
  ⟨3457172,3743608⟩,
  ⟨3457098,3743539⟩,
  ⟨3457023,3743470⟩,
  ⟨3456949,3743401⟩,
  ⟨3456874,3743332⟩,
  ⟨3456800,3743263⟩,
  ⟨3456725,3743194⟩,
  ⟨3456651,3743125⟩,
  ⟨3456576,3743056⟩,
  ⟨3456502,3742988⟩
]

theorem screenA106600Block07264_07296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07264 screenA106600Boundary07296 screenA106600Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7264 screenA106600Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07296_07328 : List CellEndpoint := [
  ⟨3456427,3742919⟩,
  ⟨3456353,3742850⟩,
  ⟨3456279,3742781⟩,
  ⟨3456204,3742712⟩,
  ⟨3456130,3742643⟩,
  ⟨3456055,3742575⟩,
  ⟨3455981,3742506⟩,
  ⟨3455907,3742437⟩,
  ⟨3455832,3742368⟩,
  ⟨3455758,3742299⟩,
  ⟨3455684,3742231⟩,
  ⟨3455609,3742162⟩,
  ⟨3455535,3742093⟩,
  ⟨3455460,3742024⟩,
  ⟨3455386,3741956⟩,
  ⟨3455312,3741887⟩,
  ⟨3455238,3741818⟩,
  ⟨3455163,3741749⟩,
  ⟨3455089,3741681⟩,
  ⟨3455015,3741612⟩,
  ⟨3454940,3741543⟩,
  ⟨3454866,3741475⟩,
  ⟨3454792,3741406⟩,
  ⟨3454718,3741337⟩,
  ⟨3454643,3741269⟩,
  ⟨3454569,3741200⟩,
  ⟨3454495,3741131⟩,
  ⟨3454421,3741063⟩,
  ⟨3454347,3740994⟩,
  ⟨3454272,3740925⟩,
  ⟨3454198,3740857⟩,
  ⟨3454124,3740788⟩
]

theorem screenA106600Block07296_07328 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07296 screenA106600Boundary07328 screenA106600Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7296 screenA106600Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07328_07360 : List CellEndpoint := [
  ⟨3454050,3740720⟩,
  ⟨3453976,3740651⟩,
  ⟨3453902,3740582⟩,
  ⟨3453827,3740514⟩,
  ⟨3453753,3740445⟩,
  ⟨3453679,3740377⟩,
  ⟨3453605,3740308⟩,
  ⟨3453531,3740240⟩,
  ⟨3453457,3740171⟩,
  ⟨3453383,3740103⟩,
  ⟨3453309,3740034⟩,
  ⟨3453235,3739966⟩,
  ⟨3453161,3739897⟩,
  ⟨3453087,3739829⟩,
  ⟨3453013,3739760⟩,
  ⟨3452939,3739692⟩,
  ⟨3452864,3739623⟩,
  ⟨3452790,3739555⟩,
  ⟨3452716,3739486⟩,
  ⟨3452642,3739418⟩,
  ⟨3452568,3739349⟩,
  ⟨3452494,3739281⟩,
  ⟨3452420,3739213⟩,
  ⟨3452347,3739144⟩,
  ⟨3452273,3739076⟩,
  ⟨3452199,3739007⟩,
  ⟨3452125,3738939⟩,
  ⟨3452051,3738871⟩,
  ⟨3451977,3738802⟩,
  ⟨3451903,3738734⟩,
  ⟨3451829,3738666⟩,
  ⟨3451755,3738597⟩
]

theorem screenA106600Block07328_07360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07328 screenA106600Boundary07360 screenA106600Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7328 screenA106600Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07360_07392 : List CellEndpoint := [
  ⟨3451681,3738529⟩,
  ⟨3451607,3738461⟩,
  ⟨3451533,3738392⟩,
  ⟨3451460,3738324⟩,
  ⟨3451386,3738256⟩,
  ⟨3451312,3738187⟩,
  ⟨3451238,3738119⟩,
  ⟨3451164,3738051⟩,
  ⟨3451090,3737983⟩,
  ⟨3451016,3737914⟩,
  ⟨3450943,3737846⟩,
  ⟨3450869,3737778⟩,
  ⟨3450795,3737710⟩,
  ⟨3450721,3737641⟩,
  ⟨3450647,3737573⟩,
  ⟨3450574,3737505⟩,
  ⟨3450500,3737437⟩,
  ⟨3450426,3737368⟩,
  ⟨3450352,3737300⟩,
  ⟨3450279,3737232⟩,
  ⟨3450205,3737164⟩,
  ⟨3450131,3737096⟩,
  ⟨3450057,3737028⟩,
  ⟨3449984,3736959⟩,
  ⟨3449910,3736891⟩,
  ⟨3449836,3736823⟩,
  ⟨3449763,3736755⟩,
  ⟨3449689,3736687⟩,
  ⟨3449615,3736619⟩,
  ⟨3449542,3736551⟩,
  ⟨3449468,3736483⟩,
  ⟨3449394,3736415⟩
]

theorem screenA106600Block07360_07392 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07360 screenA106600Boundary07392 screenA106600Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7360 screenA106600Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07392_07424 : List CellEndpoint := [
  ⟨3449321,3736347⟩,
  ⟨3449247,3736278⟩,
  ⟨3449173,3736210⟩,
  ⟨3449100,3736142⟩,
  ⟨3449026,3736074⟩,
  ⟨3448953,3736006⟩,
  ⟨3448879,3735938⟩,
  ⟨3448805,3735870⟩,
  ⟨3448732,3735802⟩,
  ⟨3448658,3735734⟩,
  ⟨3448585,3735666⟩,
  ⟨3448511,3735598⟩,
  ⟨3448438,3735530⟩,
  ⟨3448364,3735462⟩,
  ⟨3448291,3735394⟩,
  ⟨3448217,3735326⟩,
  ⟨3448144,3735258⟩,
  ⟨3448070,3735191⟩,
  ⟨3447997,3735123⟩,
  ⟨3447923,3735055⟩,
  ⟨3447850,3734987⟩,
  ⟨3447776,3734919⟩,
  ⟨3447703,3734851⟩,
  ⟨3447629,3734783⟩,
  ⟨3447556,3734715⟩,
  ⟨3447482,3734647⟩,
  ⟨3447409,3734580⟩,
  ⟨3447336,3734512⟩,
  ⟨3447262,3734444⟩,
  ⟨3447189,3734376⟩,
  ⟨3447115,3734308⟩,
  ⟨3447042,3734240⟩
]

theorem screenA106600Block07392_07424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07392 screenA106600Boundary07424 screenA106600Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7392 screenA106600Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07424_07456 : List CellEndpoint := [
  ⟨3446969,3734173⟩,
  ⟨3446895,3734105⟩,
  ⟨3446822,3734037⟩,
  ⟨3446749,3733969⟩,
  ⟨3446675,3733901⟩,
  ⟨3446602,3733834⟩,
  ⟨3446529,3733766⟩,
  ⟨3446455,3733698⟩,
  ⟨3446382,3733630⟩,
  ⟨3446309,3733563⟩,
  ⟨3446235,3733495⟩,
  ⟨3446162,3733427⟩,
  ⟨3446089,3733359⟩,
  ⟨3446016,3733292⟩,
  ⟨3445942,3733224⟩,
  ⟨3445869,3733156⟩,
  ⟨3445796,3733089⟩,
  ⟨3445723,3733021⟩,
  ⟨3445649,3732953⟩,
  ⟨3445576,3732886⟩,
  ⟨3445503,3732818⟩,
  ⟨3445430,3732750⟩,
  ⟨3445357,3732683⟩,
  ⟨3445283,3732615⟩,
  ⟨3445210,3732547⟩,
  ⟨3445137,3732480⟩,
  ⟨3445064,3732412⟩,
  ⟨3444991,3732345⟩,
  ⟨3444918,3732277⟩,
  ⟨3444845,3732209⟩,
  ⟨3444771,3732142⟩,
  ⟨3444698,3732074⟩
]

theorem screenA106600Block07424_07456 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07424 screenA106600Boundary07456 screenA106600Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7424 screenA106600Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07456_07488 : List CellEndpoint := [
  ⟨3444625,3732007⟩,
  ⟨3444552,3731939⟩,
  ⟨3444479,3731872⟩,
  ⟨3444406,3731804⟩,
  ⟨3444333,3731737⟩,
  ⟨3444260,3731669⟩,
  ⟨3444187,3731602⟩,
  ⟨3444114,3731534⟩,
  ⟨3444040,3731467⟩,
  ⟨3443967,3731399⟩,
  ⟨3443894,3731332⟩,
  ⟨3443821,3731264⟩,
  ⟨3443748,3731197⟩,
  ⟨3443675,3731129⟩,
  ⟨3443602,3731062⟩,
  ⟨3443529,3730994⟩,
  ⟨3443456,3730927⟩,
  ⟨3443383,3730859⟩,
  ⟨3443310,3730792⟩,
  ⟨3443237,3730725⟩,
  ⟨3443164,3730657⟩,
  ⟨3443091,3730590⟩,
  ⟨3443019,3730522⟩,
  ⟨3442946,3730455⟩,
  ⟨3442873,3730388⟩,
  ⟨3442800,3730320⟩,
  ⟨3442727,3730253⟩,
  ⟨3442654,3730186⟩,
  ⟨3442581,3730118⟩,
  ⟨3442508,3730051⟩,
  ⟨3442435,3729984⟩,
  ⟨3442362,3729916⟩
]

theorem screenA106600Block07456_07488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07456 screenA106600Boundary07488 screenA106600Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7456 screenA106600Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07488_07520 : List CellEndpoint := [
  ⟨3442290,3729849⟩,
  ⟨3442217,3729782⟩,
  ⟨3442144,3729714⟩,
  ⟨3442071,3729647⟩,
  ⟨3441998,3729580⟩,
  ⟨3441925,3729513⟩,
  ⟨3441853,3729445⟩,
  ⟨3441780,3729378⟩,
  ⟨3441707,3729311⟩,
  ⟨3441634,3729244⟩,
  ⟨3441562,3729176⟩,
  ⟨3441489,3729109⟩,
  ⟨3441416,3729042⟩,
  ⟨3441343,3728975⟩,
  ⟨3441270,3728908⟩,
  ⟨3441198,3728840⟩,
  ⟨3441125,3728773⟩,
  ⟨3441052,3728706⟩,
  ⟨3440980,3728639⟩,
  ⟨3440907,3728572⟩,
  ⟨3440834,3728505⟩,
  ⟨3440762,3728438⟩,
  ⟨3440689,3728370⟩,
  ⟨3440616,3728303⟩,
  ⟨3440544,3728236⟩,
  ⟨3440471,3728169⟩,
  ⟨3440398,3728102⟩,
  ⟨3440326,3728035⟩,
  ⟨3440253,3727968⟩,
  ⟨3440180,3727901⟩,
  ⟨3440108,3727834⟩,
  ⟨3440035,3727767⟩
]

theorem screenA106600Block07488_07520 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07488 screenA106600Boundary07520 screenA106600Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7488 screenA106600Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07520_07552 : List CellEndpoint := [
  ⟨3439963,3727700⟩,
  ⟨3439890,3727632⟩,
  ⟨3439817,3727565⟩,
  ⟨3439745,3727498⟩,
  ⟨3439672,3727431⟩,
  ⟨3439600,3727364⟩,
  ⟨3439527,3727297⟩,
  ⟨3439455,3727230⟩,
  ⟨3439382,3727163⟩,
  ⟨3439310,3727096⟩,
  ⟨3439237,3727029⟩,
  ⟨3439165,3726962⟩,
  ⟨3439092,3726896⟩,
  ⟨3439020,3726829⟩,
  ⟨3438947,3726762⟩,
  ⟨3438875,3726695⟩,
  ⟨3438802,3726628⟩,
  ⟨3438730,3726561⟩,
  ⟨3438657,3726494⟩,
  ⟨3438585,3726427⟩,
  ⟨3438512,3726360⟩,
  ⟨3438440,3726293⟩,
  ⟨3438367,3726226⟩,
  ⟨3438295,3726160⟩,
  ⟨3438223,3726093⟩,
  ⟨3438150,3726026⟩,
  ⟨3438078,3725959⟩,
  ⟨3438005,3725892⟩,
  ⟨3437933,3725825⟩,
  ⟨3437861,3725758⟩,
  ⟨3437788,3725692⟩,
  ⟨3437716,3725625⟩
]

theorem screenA106600Block07520_07552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07520 screenA106600Boundary07552 screenA106600Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7520 screenA106600Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07552_07584 : List CellEndpoint := [
  ⟨3437644,3725558⟩,
  ⟨3437571,3725491⟩,
  ⟨3437499,3725424⟩,
  ⟨3437427,3725358⟩,
  ⟨3437354,3725291⟩,
  ⟨3437282,3725224⟩,
  ⟨3437210,3725157⟩,
  ⟨3437137,3725091⟩,
  ⟨3437065,3725024⟩,
  ⟨3436993,3724957⟩,
  ⟨3436920,3724890⟩,
  ⟨3436848,3724824⟩,
  ⟨3436776,3724757⟩,
  ⟨3436704,3724690⟩,
  ⟨3436631,3724624⟩,
  ⟨3436559,3724557⟩,
  ⟨3436487,3724490⟩,
  ⟨3436415,3724424⟩,
  ⟨3436343,3724357⟩,
  ⟨3436270,3724290⟩,
  ⟨3436198,3724224⟩,
  ⟨3436126,3724157⟩,
  ⟨3436054,3724090⟩,
  ⟨3435982,3724024⟩,
  ⟨3435909,3723957⟩,
  ⟨3435837,3723891⟩,
  ⟨3435765,3723824⟩,
  ⟨3435693,3723757⟩,
  ⟨3435621,3723691⟩,
  ⟨3435549,3723624⟩,
  ⟨3435477,3723558⟩,
  ⟨3435405,3723491⟩
]

theorem screenA106600Block07552_07584 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07552 screenA106600Boundary07584 screenA106600Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7552 screenA106600Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07584_07616 : List CellEndpoint := [
  ⟨3435332,3723424⟩,
  ⟨3435260,3723358⟩,
  ⟨3435188,3723291⟩,
  ⟨3435116,3723225⟩,
  ⟨3435044,3723158⟩,
  ⟨3434972,3723092⟩,
  ⟨3434900,3723025⟩,
  ⟨3434828,3722959⟩,
  ⟨3434756,3722892⟩,
  ⟨3434684,3722826⟩,
  ⟨3434612,3722759⟩,
  ⟨3434540,3722693⟩,
  ⟨3434468,3722626⟩,
  ⟨3434396,3722560⟩,
  ⟨3434324,3722494⟩,
  ⟨3434252,3722427⟩,
  ⟨3434180,3722361⟩,
  ⟨3434108,3722294⟩,
  ⟨3434036,3722228⟩,
  ⟨3433964,3722161⟩,
  ⟨3433892,3722095⟩,
  ⟨3433820,3722029⟩,
  ⟨3433748,3721962⟩,
  ⟨3433676,3721896⟩,
  ⟨3433604,3721830⟩,
  ⟨3433533,3721763⟩,
  ⟨3433461,3721697⟩,
  ⟨3433389,3721630⟩,
  ⟨3433317,3721564⟩,
  ⟨3433245,3721498⟩,
  ⟨3433173,3721431⟩,
  ⟨3433101,3721365⟩
]

theorem screenA106600Block07584_07616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07584 screenA106600Boundary07616 screenA106600Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7584 screenA106600Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07616_07648 : List CellEndpoint := [
  ⟨3433030,3721299⟩,
  ⟨3432958,3721233⟩,
  ⟨3432886,3721166⟩,
  ⟨3432814,3721100⟩,
  ⟨3432742,3721034⟩,
  ⟨3432670,3720967⟩,
  ⟨3432599,3720901⟩,
  ⟨3432527,3720835⟩,
  ⟨3432455,3720769⟩,
  ⟨3432383,3720702⟩,
  ⟨3432312,3720636⟩,
  ⟨3432240,3720570⟩,
  ⟨3432168,3720504⟩,
  ⟨3432096,3720438⟩,
  ⟨3432025,3720371⟩,
  ⟨3431953,3720305⟩,
  ⟨3431881,3720239⟩,
  ⟨3431809,3720173⟩,
  ⟨3431738,3720107⟩,
  ⟨3431666,3720040⟩,
  ⟨3431594,3719974⟩,
  ⟨3431523,3719908⟩,
  ⟨3431451,3719842⟩,
  ⟨3431379,3719776⟩,
  ⟨3431308,3719710⟩,
  ⟨3431236,3719644⟩,
  ⟨3431164,3719578⟩,
  ⟨3431093,3719511⟩,
  ⟨3431021,3719445⟩,
  ⟨3430950,3719379⟩,
  ⟨3430878,3719313⟩,
  ⟨3430806,3719247⟩
]

theorem screenA106600Block07616_07648 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07616 screenA106600Boundary07648 screenA106600Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7616 screenA106600Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07648_07680 : List CellEndpoint := [
  ⟨3430735,3719181⟩,
  ⟨3430663,3719115⟩,
  ⟨3430592,3719049⟩,
  ⟨3430520,3718983⟩,
  ⟨3430448,3718917⟩,
  ⟨3430377,3718851⟩,
  ⟨3430305,3718785⟩,
  ⟨3430234,3718719⟩,
  ⟨3430162,3718653⟩,
  ⟨3430091,3718587⟩,
  ⟨3430019,3718521⟩,
  ⟨3429948,3718455⟩,
  ⟨3429876,3718389⟩,
  ⟨3429804,3718323⟩,
  ⟨3429733,3718257⟩,
  ⟨3429661,3718191⟩,
  ⟨3429590,3718125⟩,
  ⟨3429519,3718059⟩,
  ⟨3429447,3717993⟩,
  ⟨3429376,3717927⟩,
  ⟨3429304,3717861⟩,
  ⟨3429233,3717795⟩,
  ⟨3429161,3717730⟩,
  ⟨3429090,3717664⟩,
  ⟨3429018,3717598⟩,
  ⟨3428947,3717532⟩,
  ⟨3428876,3717466⟩,
  ⟨3428804,3717400⟩,
  ⟨3428733,3717334⟩,
  ⟨3428661,3717268⟩,
  ⟨3428590,3717203⟩,
  ⟨3428519,3717137⟩
]

theorem screenA106600Block07648_07680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07648 screenA106600Boundary07680 screenA106600Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 7648 screenA106600Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows07168_07232 : List CellEndpoint := screenA106600Rows07168_07200++screenA106600Rows07200_07232
theorem screenA106600Block07168_07232 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary07232 screenA106600Rows07168_07232 :=
  screenA106600Block07168_07200.append screenA106600Block07200_07232

def screenA106600Rows07232_07296 : List CellEndpoint := screenA106600Rows07232_07264++screenA106600Rows07264_07296
theorem screenA106600Block07232_07296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07232 screenA106600Boundary07296 screenA106600Rows07232_07296 :=
  screenA106600Block07232_07264.append screenA106600Block07264_07296

def screenA106600Rows07168_07296 : List CellEndpoint := screenA106600Rows07168_07232++screenA106600Rows07232_07296
theorem screenA106600Block07168_07296 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary07296 screenA106600Rows07168_07296 :=
  screenA106600Block07168_07232.append screenA106600Block07232_07296

def screenA106600Rows07296_07360 : List CellEndpoint := screenA106600Rows07296_07328++screenA106600Rows07328_07360
theorem screenA106600Block07296_07360 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07296 screenA106600Boundary07360 screenA106600Rows07296_07360 :=
  screenA106600Block07296_07328.append screenA106600Block07328_07360

def screenA106600Rows07360_07424 : List CellEndpoint := screenA106600Rows07360_07392++screenA106600Rows07392_07424
theorem screenA106600Block07360_07424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07360 screenA106600Boundary07424 screenA106600Rows07360_07424 :=
  screenA106600Block07360_07392.append screenA106600Block07392_07424

def screenA106600Rows07296_07424 : List CellEndpoint := screenA106600Rows07296_07360++screenA106600Rows07360_07424
theorem screenA106600Block07296_07424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07296 screenA106600Boundary07424 screenA106600Rows07296_07424 :=
  screenA106600Block07296_07360.append screenA106600Block07360_07424

def screenA106600Rows07168_07424 : List CellEndpoint := screenA106600Rows07168_07296++screenA106600Rows07296_07424
theorem screenA106600Block07168_07424 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary07424 screenA106600Rows07168_07424 :=
  screenA106600Block07168_07296.append screenA106600Block07296_07424

def screenA106600Rows07424_07488 : List CellEndpoint := screenA106600Rows07424_07456++screenA106600Rows07456_07488
theorem screenA106600Block07424_07488 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07424 screenA106600Boundary07488 screenA106600Rows07424_07488 :=
  screenA106600Block07424_07456.append screenA106600Block07456_07488

def screenA106600Rows07488_07552 : List CellEndpoint := screenA106600Rows07488_07520++screenA106600Rows07520_07552
theorem screenA106600Block07488_07552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07488 screenA106600Boundary07552 screenA106600Rows07488_07552 :=
  screenA106600Block07488_07520.append screenA106600Block07520_07552

def screenA106600Rows07424_07552 : List CellEndpoint := screenA106600Rows07424_07488++screenA106600Rows07488_07552
theorem screenA106600Block07424_07552 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07424 screenA106600Boundary07552 screenA106600Rows07424_07552 :=
  screenA106600Block07424_07488.append screenA106600Block07488_07552

def screenA106600Rows07552_07616 : List CellEndpoint := screenA106600Rows07552_07584++screenA106600Rows07584_07616
theorem screenA106600Block07552_07616 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07552 screenA106600Boundary07616 screenA106600Rows07552_07616 :=
  screenA106600Block07552_07584.append screenA106600Block07584_07616

def screenA106600Rows07616_07680 : List CellEndpoint := screenA106600Rows07616_07648++screenA106600Rows07648_07680
theorem screenA106600Block07616_07680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07616 screenA106600Boundary07680 screenA106600Rows07616_07680 :=
  screenA106600Block07616_07648.append screenA106600Block07648_07680

def screenA106600Rows07552_07680 : List CellEndpoint := screenA106600Rows07552_07616++screenA106600Rows07616_07680
theorem screenA106600Block07552_07680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07552 screenA106600Boundary07680 screenA106600Rows07552_07680 :=
  screenA106600Block07552_07616.append screenA106600Block07616_07680

def screenA106600Rows07424_07680 : List CellEndpoint := screenA106600Rows07424_07552++screenA106600Rows07552_07680
theorem screenA106600Block07424_07680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07424 screenA106600Boundary07680 screenA106600Rows07424_07680 :=
  screenA106600Block07424_07552.append screenA106600Block07552_07680

def screenA106600Rows07168_07680 : List CellEndpoint := screenA106600Rows07168_07424++screenA106600Rows07424_07680
theorem screenA106600Block07168_07680 : GridCertificateBlock screenA106600Parameters screenA106600Boundary07168 screenA106600Boundary07680 screenA106600Rows07168_07680 :=
  screenA106600Block07168_07424.append screenA106600Block07424_07680

end V8.RealModel.ScreenGrid
