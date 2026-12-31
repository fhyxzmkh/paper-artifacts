import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows15872_15904 : List CellEndpoint := [
  ⟨3314857,3619060⟩,
  ⟨3314820,3619028⟩,
  ⟨3314783,3618995⟩,
  ⟨3314746,3618963⟩,
  ⟨3314709,3618930⟩,
  ⟨3314672,3618897⟩,
  ⟨3314635,3618865⟩,
  ⟨3314598,3618832⟩,
  ⟨3314561,3618800⟩,
  ⟨3314524,3618767⟩,
  ⟨3314487,3618734⟩,
  ⟨3314450,3618702⟩,
  ⟨3314413,3618669⟩,
  ⟨3314376,3618637⟩,
  ⟨3314339,3618604⟩,
  ⟨3314302,3618571⟩,
  ⟨3314265,3618539⟩,
  ⟨3314228,3618506⟩,
  ⟨3314191,3618474⟩,
  ⟨3314154,3618441⟩,
  ⟨3314117,3618409⟩,
  ⟨3314080,3618376⟩,
  ⟨3314043,3618343⟩,
  ⟨3314006,3618311⟩,
  ⟨3313969,3618278⟩,
  ⟨3313932,3618246⟩,
  ⟨3313895,3618213⟩,
  ⟨3313858,3618181⟩,
  ⟨3313821,3618148⟩,
  ⟨3313784,3618115⟩,
  ⟨3313747,3618083⟩,
  ⟨3313710,3618050⟩
]

theorem screenA294200Block15872_15904 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15872 screenA294200Boundary15904 screenA294200Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15872 screenA294200Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15904_15936 : List CellEndpoint := [
  ⟨3313673,3618018⟩,
  ⟨3313636,3617985⟩,
  ⟨3313599,3617953⟩,
  ⟨3313562,3617920⟩,
  ⟨3313525,3617888⟩,
  ⟨3313488,3617855⟩,
  ⟨3313451,3617822⟩,
  ⟨3313414,3617790⟩,
  ⟨3313377,3617757⟩,
  ⟨3313340,3617725⟩,
  ⟨3313304,3617692⟩,
  ⟨3313267,3617660⟩,
  ⟨3313230,3617627⟩,
  ⟨3313193,3617595⟩,
  ⟨3313156,3617562⟩,
  ⟨3313119,3617530⟩,
  ⟨3313082,3617497⟩,
  ⟨3313045,3617465⟩,
  ⟨3313008,3617432⟩,
  ⟨3312971,3617400⟩,
  ⟨3312934,3617367⟩,
  ⟨3312897,3617335⟩,
  ⟨3312860,3617302⟩,
  ⟨3312823,3617269⟩,
  ⟨3312786,3617237⟩,
  ⟨3312750,3617204⟩,
  ⟨3312713,3617172⟩,
  ⟨3312676,3617139⟩,
  ⟨3312639,3617107⟩,
  ⟨3312602,3617074⟩,
  ⟨3312565,3617042⟩,
  ⟨3312528,3617009⟩
]

theorem screenA294200Block15904_15936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15904 screenA294200Boundary15936 screenA294200Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15904 screenA294200Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15936_15968 : List CellEndpoint := [
  ⟨3312491,3616977⟩,
  ⟨3312454,3616944⟩,
  ⟨3312417,3616912⟩,
  ⟨3312380,3616879⟩,
  ⟨3312344,3616847⟩,
  ⟨3312307,3616814⟩,
  ⟨3312270,3616782⟩,
  ⟨3312233,3616749⟩,
  ⟨3312196,3616717⟩,
  ⟨3312159,3616685⟩,
  ⟨3312122,3616652⟩,
  ⟨3312085,3616620⟩,
  ⟨3312048,3616587⟩,
  ⟨3312012,3616555⟩,
  ⟨3311975,3616522⟩,
  ⟨3311938,3616490⟩,
  ⟨3311901,3616457⟩,
  ⟨3311864,3616425⟩,
  ⟨3311827,3616392⟩,
  ⟨3311790,3616360⟩,
  ⟨3311753,3616327⟩,
  ⟨3311717,3616295⟩,
  ⟨3311680,3616262⟩,
  ⟨3311643,3616230⟩,
  ⟨3311606,3616197⟩,
  ⟨3311569,3616165⟩,
  ⟨3311532,3616133⟩,
  ⟨3311495,3616100⟩,
  ⟨3311459,3616068⟩,
  ⟨3311422,3616035⟩,
  ⟨3311385,3616003⟩,
  ⟨3311348,3615970⟩
]

theorem screenA294200Block15936_15968 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15936 screenA294200Boundary15968 screenA294200Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15936 screenA294200Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15968_16000 : List CellEndpoint := [
  ⟨3311311,3615938⟩,
  ⟨3311274,3615905⟩,
  ⟨3311237,3615873⟩,
  ⟨3311201,3615841⟩,
  ⟨3311164,3615808⟩,
  ⟨3311127,3615776⟩,
  ⟨3311090,3615743⟩,
  ⟨3311053,3615711⟩,
  ⟨3311016,3615678⟩,
  ⟨3310980,3615646⟩,
  ⟨3310943,3615614⟩,
  ⟨3310906,3615581⟩,
  ⟨3310869,3615549⟩,
  ⟨3310832,3615516⟩,
  ⟨3310795,3615484⟩,
  ⟨3310759,3615451⟩,
  ⟨3310722,3615419⟩,
  ⟨3310685,3615387⟩,
  ⟨3310648,3615354⟩,
  ⟨3310611,3615322⟩,
  ⟨3310574,3615289⟩,
  ⟨3310538,3615257⟩,
  ⟨3310501,3615225⟩,
  ⟨3310464,3615192⟩,
  ⟨3310427,3615160⟩,
  ⟨3310390,3615127⟩,
  ⟨3310354,3615095⟩,
  ⟨3310317,3615063⟩,
  ⟨3310280,3615030⟩,
  ⟨3310243,3614998⟩,
  ⟨3310206,3614965⟩,
  ⟨3310170,3614933⟩
]

theorem screenA294200Block15968_16000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15968 screenA294200Boundary16000 screenA294200Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 15968 screenA294200Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16000_16032 : List CellEndpoint := [
  ⟨3310133,3614901⟩,
  ⟨3310096,3614868⟩,
  ⟨3310059,3614836⟩,
  ⟨3310022,3614804⟩,
  ⟨3309986,3614771⟩,
  ⟨3309949,3614739⟩,
  ⟨3309912,3614706⟩,
  ⟨3309875,3614674⟩,
  ⟨3309838,3614642⟩,
  ⟨3309802,3614609⟩,
  ⟨3309765,3614577⟩,
  ⟨3309728,3614545⟩,
  ⟨3309691,3614512⟩,
  ⟨3309654,3614480⟩,
  ⟨3309618,3614447⟩,
  ⟨3309581,3614415⟩,
  ⟨3309544,3614383⟩,
  ⟨3309507,3614350⟩,
  ⟨3309471,3614318⟩,
  ⟨3309434,3614286⟩,
  ⟨3309397,3614253⟩,
  ⟨3309360,3614221⟩,
  ⟨3309324,3614189⟩,
  ⟨3309287,3614156⟩,
  ⟨3309250,3614124⟩,
  ⟨3309213,3614092⟩,
  ⟨3309176,3614059⟩,
  ⟨3309140,3614027⟩,
  ⟨3309103,3613995⟩,
  ⟨3309066,3613962⟩,
  ⟨3309029,3613930⟩,
  ⟨3308993,3613898⟩
]

theorem screenA294200Block16000_16032 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16000 screenA294200Boundary16032 screenA294200Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16000 screenA294200Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16032_16064 : List CellEndpoint := [
  ⟨3308956,3613865⟩,
  ⟨3308919,3613833⟩,
  ⟨3308882,3613801⟩,
  ⟨3308846,3613768⟩,
  ⟨3308809,3613736⟩,
  ⟨3308772,3613704⟩,
  ⟨3308736,3613671⟩,
  ⟨3308699,3613639⟩,
  ⟨3308662,3613607⟩,
  ⟨3308625,3613574⟩,
  ⟨3308589,3613542⟩,
  ⟨3308552,3613510⟩,
  ⟨3308515,3613478⟩,
  ⟨3308478,3613445⟩,
  ⟨3308442,3613413⟩,
  ⟨3308405,3613381⟩,
  ⟨3308368,3613348⟩,
  ⟨3308332,3613316⟩,
  ⟨3308295,3613284⟩,
  ⟨3308258,3613251⟩,
  ⟨3308221,3613219⟩,
  ⟨3308185,3613187⟩,
  ⟨3308148,3613155⟩,
  ⟨3308111,3613122⟩,
  ⟨3308075,3613090⟩,
  ⟨3308038,3613058⟩,
  ⟨3308001,3613025⟩,
  ⟨3307965,3612993⟩,
  ⟨3307928,3612961⟩,
  ⟨3307891,3612929⟩,
  ⟨3307854,3612896⟩,
  ⟨3307818,3612864⟩
]

theorem screenA294200Block16032_16064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16032 screenA294200Boundary16064 screenA294200Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16032 screenA294200Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16064_16096 : List CellEndpoint := [
  ⟨3307781,3612832⟩,
  ⟨3307744,3612799⟩,
  ⟨3307708,3612767⟩,
  ⟨3307671,3612735⟩,
  ⟨3307634,3612703⟩,
  ⟨3307598,3612670⟩,
  ⟨3307561,3612638⟩,
  ⟨3307524,3612606⟩,
  ⟨3307488,3612574⟩,
  ⟨3307451,3612541⟩,
  ⟨3307414,3612509⟩,
  ⟨3307378,3612477⟩,
  ⟨3307341,3612445⟩,
  ⟨3307304,3612412⟩,
  ⟨3307268,3612380⟩,
  ⟨3307231,3612348⟩,
  ⟨3307194,3612316⟩,
  ⟨3307158,3612283⟩,
  ⟨3307121,3612251⟩,
  ⟨3307084,3612219⟩,
  ⟨3307048,3612187⟩,
  ⟨3307011,3612154⟩,
  ⟨3306974,3612122⟩,
  ⟨3306938,3612090⟩,
  ⟨3306901,3612058⟩,
  ⟨3306865,3612025⟩,
  ⟨3306828,3611993⟩,
  ⟨3306791,3611961⟩,
  ⟨3306755,3611929⟩,
  ⟨3306718,3611897⟩,
  ⟨3306681,3611864⟩,
  ⟨3306645,3611832⟩
]

theorem screenA294200Block16064_16096 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16064 screenA294200Boundary16096 screenA294200Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16064 screenA294200Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16096_16128 : List CellEndpoint := [
  ⟨3306608,3611800⟩,
  ⟨3306571,3611768⟩,
  ⟨3306535,3611736⟩,
  ⟨3306498,3611703⟩,
  ⟨3306462,3611671⟩,
  ⟨3306425,3611639⟩,
  ⟨3306388,3611607⟩,
  ⟨3306352,3611574⟩,
  ⟨3306315,3611542⟩,
  ⟨3306278,3611510⟩,
  ⟨3306242,3611478⟩,
  ⟨3306205,3611446⟩,
  ⟨3306169,3611413⟩,
  ⟨3306132,3611381⟩,
  ⟨3306095,3611349⟩,
  ⟨3306059,3611317⟩,
  ⟨3306022,3611285⟩,
  ⟨3305986,3611253⟩,
  ⟨3305949,3611220⟩,
  ⟨3305912,3611188⟩,
  ⟨3305876,3611156⟩,
  ⟨3305839,3611124⟩,
  ⟨3305803,3611092⟩,
  ⟨3305766,3611059⟩,
  ⟨3305729,3611027⟩,
  ⟨3305693,3610995⟩,
  ⟨3305656,3610963⟩,
  ⟨3305620,3610931⟩,
  ⟨3305583,3610899⟩,
  ⟨3305546,3610866⟩,
  ⟨3305510,3610834⟩,
  ⟨3305473,3610802⟩
]

theorem screenA294200Block16096_16128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16096 screenA294200Boundary16128 screenA294200Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16096 screenA294200Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16128_16160 : List CellEndpoint := [
  ⟨3305437,3610770⟩,
  ⟨3305400,3610738⟩,
  ⟨3305364,3610706⟩,
  ⟨3305327,3610673⟩,
  ⟨3305290,3610641⟩,
  ⟨3305254,3610609⟩,
  ⟨3305217,3610577⟩,
  ⟨3305181,3610545⟩,
  ⟨3305144,3610513⟩,
  ⟨3305108,3610481⟩,
  ⟨3305071,3610448⟩,
  ⟨3305034,3610416⟩,
  ⟨3304998,3610384⟩,
  ⟨3304961,3610352⟩,
  ⟨3304925,3610320⟩,
  ⟨3304888,3610288⟩,
  ⟨3304852,3610256⟩,
  ⟨3304815,3610223⟩,
  ⟨3304779,3610191⟩,
  ⟨3304742,3610159⟩,
  ⟨3304705,3610127⟩,
  ⟨3304669,3610095⟩,
  ⟨3304632,3610063⟩,
  ⟨3304596,3610031⟩,
  ⟨3304559,3609999⟩,
  ⟨3304523,3609966⟩,
  ⟨3304486,3609934⟩,
  ⟨3304450,3609902⟩,
  ⟨3304413,3609870⟩,
  ⟨3304377,3609838⟩,
  ⟨3304340,3609806⟩,
  ⟨3304304,3609774⟩
]

theorem screenA294200Block16128_16160 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16128 screenA294200Boundary16160 screenA294200Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16128 screenA294200Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16160_16192 : List CellEndpoint := [
  ⟨3304267,3609742⟩,
  ⟨3304231,3609710⟩,
  ⟨3304194,3609677⟩,
  ⟨3304157,3609645⟩,
  ⟨3304121,3609613⟩,
  ⟨3304084,3609581⟩,
  ⟨3304048,3609549⟩,
  ⟨3304011,3609517⟩,
  ⟨3303975,3609485⟩,
  ⟨3303938,3609453⟩,
  ⟨3303902,3609421⟩,
  ⟨3303865,3609389⟩,
  ⟨3303829,3609357⟩,
  ⟨3303792,3609324⟩,
  ⟨3303756,3609292⟩,
  ⟨3303719,3609260⟩,
  ⟨3303683,3609228⟩,
  ⟨3303646,3609196⟩,
  ⟨3303610,3609164⟩,
  ⟨3303573,3609132⟩,
  ⟨3303537,3609100⟩,
  ⟨3303500,3609068⟩,
  ⟨3303464,3609036⟩,
  ⟨3303427,3609004⟩,
  ⟨3303391,3608972⟩,
  ⟨3303354,3608940⟩,
  ⟨3303318,3608908⟩,
  ⟨3303282,3608876⟩,
  ⟨3303245,3608843⟩,
  ⟨3303209,3608811⟩,
  ⟨3303172,3608779⟩,
  ⟨3303136,3608747⟩
]

theorem screenA294200Block16160_16192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16160 screenA294200Boundary16192 screenA294200Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16160 screenA294200Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16192_16224 : List CellEndpoint := [
  ⟨3303099,3608715⟩,
  ⟨3303063,3608683⟩,
  ⟨3303026,3608651⟩,
  ⟨3302990,3608619⟩,
  ⟨3302953,3608587⟩,
  ⟨3302917,3608555⟩,
  ⟨3302880,3608523⟩,
  ⟨3302844,3608491⟩,
  ⟨3302807,3608459⟩,
  ⟨3302771,3608427⟩,
  ⟨3302735,3608395⟩,
  ⟨3302698,3608363⟩,
  ⟨3302662,3608331⟩,
  ⟨3302625,3608299⟩,
  ⟨3302589,3608267⟩,
  ⟨3302552,3608235⟩,
  ⟨3302516,3608203⟩,
  ⟨3302479,3608171⟩,
  ⟨3302443,3608139⟩,
  ⟨3302407,3608107⟩,
  ⟨3302370,3608075⟩,
  ⟨3302334,3608043⟩,
  ⟨3302297,3608011⟩,
  ⟨3302261,3607979⟩,
  ⟨3302224,3607947⟩,
  ⟨3302188,3607915⟩,
  ⟨3302152,3607883⟩,
  ⟨3302115,3607851⟩,
  ⟨3302079,3607819⟩,
  ⟨3302042,3607787⟩,
  ⟨3302006,3607755⟩,
  ⟨3301969,3607723⟩
]

theorem screenA294200Block16192_16224 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16192 screenA294200Boundary16224 screenA294200Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16192 screenA294200Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16224_16256 : List CellEndpoint := [
  ⟨3301933,3607691⟩,
  ⟨3301897,3607659⟩,
  ⟨3301860,3607627⟩,
  ⟨3301824,3607595⟩,
  ⟨3301787,3607563⟩,
  ⟨3301751,3607531⟩,
  ⟨3301715,3607499⟩,
  ⟨3301678,3607467⟩,
  ⟨3301642,3607435⟩,
  ⟨3301605,3607403⟩,
  ⟨3301569,3607371⟩,
  ⟨3301533,3607339⟩,
  ⟨3301496,3607307⟩,
  ⟨3301460,3607275⟩,
  ⟨3301423,3607243⟩,
  ⟨3301387,3607211⟩,
  ⟨3301351,3607179⟩,
  ⟨3301314,3607147⟩,
  ⟨3301278,3607115⟩,
  ⟨3301241,3607083⟩,
  ⟨3301205,3607051⟩,
  ⟨3301169,3607019⟩,
  ⟨3301132,3606987⟩,
  ⟨3301096,3606955⟩,
  ⟨3301060,3606923⟩,
  ⟨3301023,3606891⟩,
  ⟨3300987,3606859⟩,
  ⟨3300950,3606827⟩,
  ⟨3300914,3606795⟩,
  ⟨3300878,3606763⟩,
  ⟨3300841,3606732⟩,
  ⟨3300805,3606700⟩
]

theorem screenA294200Block16224_16256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16224 screenA294200Boundary16256 screenA294200Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16224 screenA294200Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16256_16288 : List CellEndpoint := [
  ⟨3300769,3606668⟩,
  ⟨3300732,3606636⟩,
  ⟨3300696,3606604⟩,
  ⟨3300659,3606572⟩,
  ⟨3300623,3606540⟩,
  ⟨3300587,3606508⟩,
  ⟨3300550,3606476⟩,
  ⟨3300514,3606444⟩,
  ⟨3300478,3606412⟩,
  ⟨3300441,3606380⟩,
  ⟨3300405,3606348⟩,
  ⟨3300369,3606316⟩,
  ⟨3300332,3606285⟩,
  ⟨3300296,3606253⟩,
  ⟨3300260,3606221⟩,
  ⟨3300223,3606189⟩,
  ⟨3300187,3606157⟩,
  ⟨3300151,3606125⟩,
  ⟨3300114,3606093⟩,
  ⟨3300078,3606061⟩,
  ⟨3300042,3606029⟩,
  ⟨3300005,3605997⟩,
  ⟨3299969,3605965⟩,
  ⟨3299933,3605934⟩,
  ⟨3299896,3605902⟩,
  ⟨3299860,3605870⟩,
  ⟨3299824,3605838⟩,
  ⟨3299787,3605806⟩,
  ⟨3299751,3605774⟩,
  ⟨3299715,3605742⟩,
  ⟨3299678,3605710⟩,
  ⟨3299642,3605678⟩
]

theorem screenA294200Block16256_16288 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16256 screenA294200Boundary16288 screenA294200Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16256 screenA294200Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16288_16320 : List CellEndpoint := [
  ⟨3299606,3605646⟩,
  ⟨3299569,3605615⟩,
  ⟨3299533,3605583⟩,
  ⟨3299497,3605551⟩,
  ⟨3299460,3605519⟩,
  ⟨3299424,3605487⟩,
  ⟨3299388,3605455⟩,
  ⟨3299352,3605423⟩,
  ⟨3299315,3605391⟩,
  ⟨3299279,3605360⟩,
  ⟨3299243,3605328⟩,
  ⟨3299206,3605296⟩,
  ⟨3299170,3605264⟩,
  ⟨3299134,3605232⟩,
  ⟨3299097,3605200⟩,
  ⟨3299061,3605168⟩,
  ⟨3299025,3605137⟩,
  ⟨3298989,3605105⟩,
  ⟨3298952,3605073⟩,
  ⟨3298916,3605041⟩,
  ⟨3298880,3605009⟩,
  ⟨3298844,3604977⟩,
  ⟨3298807,3604945⟩,
  ⟨3298771,3604914⟩,
  ⟨3298735,3604882⟩,
  ⟨3298698,3604850⟩,
  ⟨3298662,3604818⟩,
  ⟨3298626,3604786⟩,
  ⟨3298590,3604754⟩,
  ⟨3298553,3604723⟩,
  ⟨3298517,3604691⟩,
  ⟨3298481,3604659⟩
]

theorem screenA294200Block16288_16320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16288 screenA294200Boundary16320 screenA294200Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16288 screenA294200Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16320_16352 : List CellEndpoint := [
  ⟨3298445,3604627⟩,
  ⟨3298408,3604595⟩,
  ⟨3298372,3604563⟩,
  ⟨3298336,3604532⟩,
  ⟨3298300,3604500⟩,
  ⟨3298263,3604468⟩,
  ⟨3298227,3604436⟩,
  ⟨3298191,3604404⟩,
  ⟨3298155,3604373⟩,
  ⟨3298118,3604341⟩,
  ⟨3298082,3604309⟩,
  ⟨3298046,3604277⟩,
  ⟨3298010,3604245⟩,
  ⟨3297973,3604213⟩,
  ⟨3297937,3604182⟩,
  ⟨3297901,3604150⟩,
  ⟨3297865,3604118⟩,
  ⟨3297828,3604086⟩,
  ⟨3297792,3604054⟩,
  ⟨3297756,3604023⟩,
  ⟨3297720,3603991⟩,
  ⟨3297684,3603959⟩,
  ⟨3297647,3603927⟩,
  ⟨3297611,3603895⟩,
  ⟨3297575,3603864⟩,
  ⟨3297539,3603832⟩,
  ⟨3297503,3603800⟩,
  ⟨3297466,3603768⟩,
  ⟨3297430,3603737⟩,
  ⟨3297394,3603705⟩,
  ⟨3297358,3603673⟩,
  ⟨3297321,3603641⟩
]

theorem screenA294200Block16320_16352 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16320 screenA294200Boundary16352 screenA294200Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16320 screenA294200Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows16352_16384 : List CellEndpoint := [
  ⟨3297285,3603609⟩,
  ⟨3297249,3603578⟩,
  ⟨3297213,3603546⟩,
  ⟨3297177,3603514⟩,
  ⟨3297140,3603482⟩,
  ⟨3297104,3603451⟩,
  ⟨3297068,3603419⟩,
  ⟨3297032,3603387⟩,
  ⟨3296996,3603355⟩,
  ⟨3296960,3603324⟩,
  ⟨3296923,3603292⟩,
  ⟨3296887,3603260⟩,
  ⟨3296851,3603228⟩,
  ⟨3296815,3603196⟩,
  ⟨3296779,3603165⟩,
  ⟨3296742,3603133⟩,
  ⟨3296706,3603101⟩,
  ⟨3296670,3603069⟩,
  ⟨3296634,3603038⟩,
  ⟨3296598,3603006⟩,
  ⟨3296562,3602974⟩,
  ⟨3296525,3602943⟩,
  ⟨3296489,3602911⟩,
  ⟨3296453,3602879⟩,
  ⟨3296417,3602847⟩,
  ⟨3296381,3602816⟩,
  ⟨3296345,3602784⟩,
  ⟨3296308,3602752⟩,
  ⟨3296272,3602720⟩,
  ⟨3296236,3602689⟩,
  ⟨3296200,3602657⟩,
  ⟨3296164,3602625⟩
]

theorem screenA294200Block16352_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16352 screenA294200Boundary16384 screenA294200Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 16352 screenA294200Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows15872_15936 : List CellEndpoint := screenA294200Rows15872_15904++screenA294200Rows15904_15936
theorem screenA294200Block15872_15936 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15872 screenA294200Boundary15936 screenA294200Rows15872_15936 :=
  screenA294200Block15872_15904.append screenA294200Block15904_15936

def screenA294200Rows15936_16000 : List CellEndpoint := screenA294200Rows15936_15968++screenA294200Rows15968_16000
theorem screenA294200Block15936_16000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15936 screenA294200Boundary16000 screenA294200Rows15936_16000 :=
  screenA294200Block15936_15968.append screenA294200Block15968_16000

def screenA294200Rows15872_16000 : List CellEndpoint := screenA294200Rows15872_15936++screenA294200Rows15936_16000
theorem screenA294200Block15872_16000 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15872 screenA294200Boundary16000 screenA294200Rows15872_16000 :=
  screenA294200Block15872_15936.append screenA294200Block15936_16000

def screenA294200Rows16000_16064 : List CellEndpoint := screenA294200Rows16000_16032++screenA294200Rows16032_16064
theorem screenA294200Block16000_16064 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16000 screenA294200Boundary16064 screenA294200Rows16000_16064 :=
  screenA294200Block16000_16032.append screenA294200Block16032_16064

def screenA294200Rows16064_16128 : List CellEndpoint := screenA294200Rows16064_16096++screenA294200Rows16096_16128
theorem screenA294200Block16064_16128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16064 screenA294200Boundary16128 screenA294200Rows16064_16128 :=
  screenA294200Block16064_16096.append screenA294200Block16096_16128

def screenA294200Rows16000_16128 : List CellEndpoint := screenA294200Rows16000_16064++screenA294200Rows16064_16128
theorem screenA294200Block16000_16128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16000 screenA294200Boundary16128 screenA294200Rows16000_16128 :=
  screenA294200Block16000_16064.append screenA294200Block16064_16128

def screenA294200Rows15872_16128 : List CellEndpoint := screenA294200Rows15872_16000++screenA294200Rows16000_16128
theorem screenA294200Block15872_16128 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15872 screenA294200Boundary16128 screenA294200Rows15872_16128 :=
  screenA294200Block15872_16000.append screenA294200Block16000_16128

def screenA294200Rows16128_16192 : List CellEndpoint := screenA294200Rows16128_16160++screenA294200Rows16160_16192
theorem screenA294200Block16128_16192 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16128 screenA294200Boundary16192 screenA294200Rows16128_16192 :=
  screenA294200Block16128_16160.append screenA294200Block16160_16192

def screenA294200Rows16192_16256 : List CellEndpoint := screenA294200Rows16192_16224++screenA294200Rows16224_16256
theorem screenA294200Block16192_16256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16192 screenA294200Boundary16256 screenA294200Rows16192_16256 :=
  screenA294200Block16192_16224.append screenA294200Block16224_16256

def screenA294200Rows16128_16256 : List CellEndpoint := screenA294200Rows16128_16192++screenA294200Rows16192_16256
theorem screenA294200Block16128_16256 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16128 screenA294200Boundary16256 screenA294200Rows16128_16256 :=
  screenA294200Block16128_16192.append screenA294200Block16192_16256

def screenA294200Rows16256_16320 : List CellEndpoint := screenA294200Rows16256_16288++screenA294200Rows16288_16320
theorem screenA294200Block16256_16320 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16256 screenA294200Boundary16320 screenA294200Rows16256_16320 :=
  screenA294200Block16256_16288.append screenA294200Block16288_16320

def screenA294200Rows16320_16384 : List CellEndpoint := screenA294200Rows16320_16352++screenA294200Rows16352_16384
theorem screenA294200Block16320_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16320 screenA294200Boundary16384 screenA294200Rows16320_16384 :=
  screenA294200Block16320_16352.append screenA294200Block16352_16384

def screenA294200Rows16256_16384 : List CellEndpoint := screenA294200Rows16256_16320++screenA294200Rows16320_16384
theorem screenA294200Block16256_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16256 screenA294200Boundary16384 screenA294200Rows16256_16384 :=
  screenA294200Block16256_16320.append screenA294200Block16320_16384

def screenA294200Rows16128_16384 : List CellEndpoint := screenA294200Rows16128_16256++screenA294200Rows16256_16384
theorem screenA294200Block16128_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary16128 screenA294200Boundary16384 screenA294200Rows16128_16384 :=
  screenA294200Block16128_16256.append screenA294200Block16256_16384

def screenA294200Rows15872_16384 : List CellEndpoint := screenA294200Rows15872_16128++screenA294200Rows16128_16384
theorem screenA294200Block15872_16384 : GridCertificateBlock screenA294200Parameters screenA294200Boundary15872 screenA294200Boundary16384 screenA294200Rows15872_16384 :=
  screenA294200Block15872_16128.append screenA294200Block16128_16384

end V8.RealModel.ScreenGrid
