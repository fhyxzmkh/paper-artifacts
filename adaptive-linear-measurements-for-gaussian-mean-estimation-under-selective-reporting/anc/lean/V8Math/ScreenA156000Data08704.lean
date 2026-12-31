import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows08704_08736 : List CellEndpoint := [
  ⟨3470780,3757152⟩,
  ⟨3470717,3757095⟩,
  ⟨3470655,3757037⟩,
  ⟨3470592,3756980⟩,
  ⟨3470530,3756922⟩,
  ⟨3470467,3756865⟩,
  ⟨3470404,3756807⟩,
  ⟨3470342,3756750⟩,
  ⟨3470279,3756692⟩,
  ⟨3470217,3756635⟩,
  ⟨3470154,3756578⟩,
  ⟨3470092,3756520⟩,
  ⟨3470029,3756463⟩,
  ⟨3469967,3756405⟩,
  ⟨3469904,3756348⟩,
  ⟨3469842,3756290⟩,
  ⟨3469779,3756233⟩,
  ⟨3469717,3756175⟩,
  ⟨3469654,3756118⟩,
  ⟨3469592,3756061⟩,
  ⟨3469529,3756003⟩,
  ⟨3469467,3755946⟩,
  ⟨3469404,3755888⟩,
  ⟨3469342,3755831⟩,
  ⟨3469280,3755774⟩,
  ⟨3469217,3755716⟩,
  ⟨3469155,3755659⟩,
  ⟨3469092,3755601⟩,
  ⟨3469030,3755544⟩,
  ⟨3468967,3755487⟩,
  ⟨3468905,3755429⟩,
  ⟨3468843,3755372⟩
]

theorem screenA156000Block08704_08736 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08704 screenA156000Boundary08736 screenA156000Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8704 screenA156000Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08736_08768 : List CellEndpoint := [
  ⟨3468780,3755315⟩,
  ⟨3468718,3755257⟩,
  ⟨3468655,3755200⟩,
  ⟨3468593,3755143⟩,
  ⟨3468531,3755085⟩,
  ⟨3468468,3755028⟩,
  ⟨3468406,3754971⟩,
  ⟨3468344,3754914⟩,
  ⟨3468281,3754856⟩,
  ⟨3468219,3754799⟩,
  ⟨3468157,3754742⟩,
  ⟨3468094,3754684⟩,
  ⟨3468032,3754627⟩,
  ⟨3467970,3754570⟩,
  ⟨3467907,3754513⟩,
  ⟨3467845,3754455⟩,
  ⟨3467783,3754398⟩,
  ⟨3467720,3754341⟩,
  ⟨3467658,3754284⟩,
  ⟨3467596,3754226⟩,
  ⟨3467533,3754169⟩,
  ⟨3467471,3754112⟩,
  ⟨3467409,3754055⟩,
  ⟨3467347,3753998⟩,
  ⟨3467284,3753940⟩,
  ⟨3467222,3753883⟩,
  ⟨3467160,3753826⟩,
  ⟨3467098,3753769⟩,
  ⟨3467035,3753712⟩,
  ⟨3466973,3753654⟩,
  ⟨3466911,3753597⟩,
  ⟨3466849,3753540⟩
]

theorem screenA156000Block08736_08768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08736 screenA156000Boundary08768 screenA156000Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8736 screenA156000Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08768_08800 : List CellEndpoint := [
  ⟨3466786,3753483⟩,
  ⟨3466724,3753426⟩,
  ⟨3466662,3753369⟩,
  ⟨3466600,3753312⟩,
  ⟨3466538,3753254⟩,
  ⟨3466475,3753197⟩,
  ⟨3466413,3753140⟩,
  ⟨3466351,3753083⟩,
  ⟨3466289,3753026⟩,
  ⟨3466227,3752969⟩,
  ⟨3466164,3752912⟩,
  ⟨3466102,3752855⟩,
  ⟨3466040,3752798⟩,
  ⟨3465978,3752740⟩,
  ⟨3465916,3752683⟩,
  ⟨3465854,3752626⟩,
  ⟨3465792,3752569⟩,
  ⟨3465729,3752512⟩,
  ⟨3465667,3752455⟩,
  ⟨3465605,3752398⟩,
  ⟨3465543,3752341⟩,
  ⟨3465481,3752284⟩,
  ⟨3465419,3752227⟩,
  ⟨3465357,3752170⟩,
  ⟨3465295,3752113⟩,
  ⟨3465233,3752056⟩,
  ⟨3465171,3751999⟩,
  ⟨3465109,3751942⟩,
  ⟨3465046,3751885⟩,
  ⟨3464984,3751828⟩,
  ⟨3464922,3751771⟩,
  ⟨3464860,3751714⟩
]

theorem screenA156000Block08768_08800 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08768 screenA156000Boundary08800 screenA156000Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8768 screenA156000Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08800_08832 : List CellEndpoint := [
  ⟨3464798,3751657⟩,
  ⟨3464736,3751600⟩,
  ⟨3464674,3751543⟩,
  ⟨3464612,3751486⟩,
  ⟨3464550,3751429⟩,
  ⟨3464488,3751372⟩,
  ⟨3464426,3751315⟩,
  ⟨3464364,3751258⟩,
  ⟨3464302,3751201⟩,
  ⟨3464240,3751145⟩,
  ⟨3464178,3751088⟩,
  ⟨3464116,3751031⟩,
  ⟨3464054,3750974⟩,
  ⟨3463992,3750917⟩,
  ⟨3463930,3750860⟩,
  ⟨3463868,3750803⟩,
  ⟨3463806,3750746⟩,
  ⟨3463745,3750689⟩,
  ⟨3463683,3750632⟩,
  ⟨3463621,3750576⟩,
  ⟨3463559,3750519⟩,
  ⟨3463497,3750462⟩,
  ⟨3463435,3750405⟩,
  ⟨3463373,3750348⟩,
  ⟨3463311,3750291⟩,
  ⟨3463249,3750235⟩,
  ⟨3463187,3750178⟩,
  ⟨3463125,3750121⟩,
  ⟨3463064,3750064⟩,
  ⟨3463002,3750007⟩,
  ⟨3462940,3749951⟩,
  ⟨3462878,3749894⟩
]

theorem screenA156000Block08800_08832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08800 screenA156000Boundary08832 screenA156000Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8800 screenA156000Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08832_08864 : List CellEndpoint := [
  ⟨3462816,3749837⟩,
  ⟨3462754,3749780⟩,
  ⟨3462692,3749723⟩,
  ⟨3462631,3749667⟩,
  ⟨3462569,3749610⟩,
  ⟨3462507,3749553⟩,
  ⟨3462445,3749496⟩,
  ⟨3462383,3749440⟩,
  ⟨3462322,3749383⟩,
  ⟨3462260,3749326⟩,
  ⟨3462198,3749269⟩,
  ⟨3462136,3749213⟩,
  ⟨3462074,3749156⟩,
  ⟨3462013,3749099⟩,
  ⟨3461951,3749042⟩,
  ⟨3461889,3748986⟩,
  ⟨3461827,3748929⟩,
  ⟨3461766,3748872⟩,
  ⟨3461704,3748816⟩,
  ⟨3461642,3748759⟩,
  ⟨3461580,3748702⟩,
  ⟨3461519,3748646⟩,
  ⟨3461457,3748589⟩,
  ⟨3461395,3748532⟩,
  ⟨3461334,3748476⟩,
  ⟨3461272,3748419⟩,
  ⟨3461210,3748362⟩,
  ⟨3461148,3748306⟩,
  ⟨3461087,3748249⟩,
  ⟨3461025,3748192⟩,
  ⟨3460963,3748136⟩,
  ⟨3460902,3748079⟩
]

theorem screenA156000Block08832_08864 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08832 screenA156000Boundary08864 screenA156000Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8832 screenA156000Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08864_08896 : List CellEndpoint := [
  ⟨3460840,3748023⟩,
  ⟨3460778,3747966⟩,
  ⟨3460717,3747909⟩,
  ⟨3460655,3747853⟩,
  ⟨3460593,3747796⟩,
  ⟨3460532,3747740⟩,
  ⟨3460470,3747683⟩,
  ⟨3460408,3747627⟩,
  ⟨3460347,3747570⟩,
  ⟨3460285,3747513⟩,
  ⟨3460223,3747457⟩,
  ⟨3460162,3747400⟩,
  ⟨3460100,3747344⟩,
  ⟨3460039,3747287⟩,
  ⟨3459977,3747231⟩,
  ⟨3459915,3747174⟩,
  ⟨3459854,3747118⟩,
  ⟨3459792,3747061⟩,
  ⟨3459731,3747005⟩,
  ⟨3459669,3746948⟩,
  ⟨3459608,3746892⟩,
  ⟨3459546,3746835⟩,
  ⟨3459484,3746779⟩,
  ⟨3459423,3746722⟩,
  ⟨3459361,3746666⟩,
  ⟨3459300,3746609⟩,
  ⟨3459238,3746553⟩,
  ⟨3459177,3746496⟩,
  ⟨3459115,3746440⟩,
  ⟨3459054,3746383⟩,
  ⟨3458992,3746327⟩,
  ⟨3458931,3746271⟩
]

theorem screenA156000Block08864_08896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08864 screenA156000Boundary08896 screenA156000Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8864 screenA156000Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08896_08928 : List CellEndpoint := [
  ⟨3458869,3746214⟩,
  ⟨3458808,3746158⟩,
  ⟨3458746,3746101⟩,
  ⟨3458685,3746045⟩,
  ⟨3458623,3745988⟩,
  ⟨3458562,3745932⟩,
  ⟨3458500,3745876⟩,
  ⟨3458439,3745819⟩,
  ⟨3458377,3745763⟩,
  ⟨3458316,3745706⟩,
  ⟨3458254,3745650⟩,
  ⟨3458193,3745594⟩,
  ⟨3458132,3745537⟩,
  ⟨3458070,3745481⟩,
  ⟨3458009,3745425⟩,
  ⟨3457947,3745368⟩,
  ⟨3457886,3745312⟩,
  ⟨3457825,3745256⟩,
  ⟨3457763,3745199⟩,
  ⟨3457702,3745143⟩,
  ⟨3457640,3745087⟩,
  ⟨3457579,3745030⟩,
  ⟨3457518,3744974⟩,
  ⟨3457456,3744918⟩,
  ⟨3457395,3744861⟩,
  ⟨3457334,3744805⟩,
  ⟨3457272,3744749⟩,
  ⟨3457211,3744693⟩,
  ⟨3457150,3744636⟩,
  ⟨3457088,3744580⟩,
  ⟨3457027,3744524⟩,
  ⟨3456966,3744468⟩
]

theorem screenA156000Block08896_08928 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08896 screenA156000Boundary08928 screenA156000Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8896 screenA156000Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08928_08960 : List CellEndpoint := [
  ⟨3456904,3744411⟩,
  ⟨3456843,3744355⟩,
  ⟨3456782,3744299⟩,
  ⟨3456720,3744243⟩,
  ⟨3456659,3744186⟩,
  ⟨3456598,3744130⟩,
  ⟨3456536,3744074⟩,
  ⟨3456475,3744018⟩,
  ⟨3456414,3743961⟩,
  ⟨3456353,3743905⟩,
  ⟨3456291,3743849⟩,
  ⟨3456230,3743793⟩,
  ⟨3456169,3743737⟩,
  ⟨3456108,3743681⟩,
  ⟨3456046,3743624⟩,
  ⟨3455985,3743568⟩,
  ⟨3455924,3743512⟩,
  ⟨3455863,3743456⟩,
  ⟨3455802,3743400⟩,
  ⟨3455740,3743344⟩,
  ⟨3455679,3743287⟩,
  ⟨3455618,3743231⟩,
  ⟨3455557,3743175⟩,
  ⟨3455496,3743119⟩,
  ⟨3455434,3743063⟩,
  ⟨3455373,3743007⟩,
  ⟨3455312,3742951⟩,
  ⟨3455251,3742895⟩,
  ⟨3455190,3742838⟩,
  ⟨3455129,3742782⟩,
  ⟨3455067,3742726⟩,
  ⟨3455006,3742670⟩
]

theorem screenA156000Block08928_08960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08928 screenA156000Boundary08960 screenA156000Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8928 screenA156000Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08960_08992 : List CellEndpoint := [
  ⟨3454945,3742614⟩,
  ⟨3454884,3742558⟩,
  ⟨3454823,3742502⟩,
  ⟨3454762,3742446⟩,
  ⟨3454701,3742390⟩,
  ⟨3454640,3742334⟩,
  ⟨3454578,3742278⟩,
  ⟨3454517,3742222⟩,
  ⟨3454456,3742166⟩,
  ⟨3454395,3742110⟩,
  ⟨3454334,3742054⟩,
  ⟨3454273,3741998⟩,
  ⟨3454212,3741942⟩,
  ⟨3454151,3741886⟩,
  ⟨3454090,3741830⟩,
  ⟨3454029,3741774⟩,
  ⟨3453968,3741718⟩,
  ⟨3453906,3741662⟩,
  ⟨3453845,3741606⟩,
  ⟨3453784,3741550⟩,
  ⟨3453723,3741494⟩,
  ⟨3453662,3741438⟩,
  ⟨3453601,3741382⟩,
  ⟨3453540,3741326⟩,
  ⟨3453479,3741270⟩,
  ⟨3453418,3741214⟩,
  ⟨3453357,3741158⟩,
  ⟨3453296,3741102⟩,
  ⟨3453235,3741046⟩,
  ⟨3453174,3740990⟩,
  ⟨3453113,3740934⟩,
  ⟨3453052,3740879⟩
]

theorem screenA156000Block08960_08992 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08960 screenA156000Boundary08992 screenA156000Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8960 screenA156000Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08992_09024 : List CellEndpoint := [
  ⟨3452991,3740823⟩,
  ⟨3452930,3740767⟩,
  ⟨3452869,3740711⟩,
  ⟨3452808,3740655⟩,
  ⟨3452748,3740599⟩,
  ⟨3452687,3740543⟩,
  ⟨3452626,3740487⟩,
  ⟨3452565,3740432⟩,
  ⟨3452504,3740376⟩,
  ⟨3452443,3740320⟩,
  ⟨3452382,3740264⟩,
  ⟨3452321,3740208⟩,
  ⟨3452260,3740152⟩,
  ⟨3452199,3740096⟩,
  ⟨3452138,3740041⟩,
  ⟨3452077,3739985⟩,
  ⟨3452017,3739929⟩,
  ⟨3451956,3739873⟩,
  ⟨3451895,3739817⟩,
  ⟨3451834,3739762⟩,
  ⟨3451773,3739706⟩,
  ⟨3451712,3739650⟩,
  ⟨3451651,3739594⟩,
  ⟨3451591,3739539⟩,
  ⟨3451530,3739483⟩,
  ⟨3451469,3739427⟩,
  ⟨3451408,3739371⟩,
  ⟨3451347,3739315⟩,
  ⟨3451286,3739260⟩,
  ⟨3451226,3739204⟩,
  ⟨3451165,3739148⟩,
  ⟨3451104,3739093⟩
]

theorem screenA156000Block08992_09024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08992 screenA156000Boundary09024 screenA156000Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 8992 screenA156000Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09024_09056 : List CellEndpoint := [
  ⟨3451043,3739037⟩,
  ⟨3450982,3738981⟩,
  ⟨3450922,3738925⟩,
  ⟨3450861,3738870⟩,
  ⟨3450800,3738814⟩,
  ⟨3450739,3738758⟩,
  ⟨3450679,3738703⟩,
  ⟨3450618,3738647⟩,
  ⟨3450557,3738591⟩,
  ⟨3450496,3738536⟩,
  ⟨3450436,3738480⟩,
  ⟨3450375,3738424⟩,
  ⟨3450314,3738369⟩,
  ⟨3450253,3738313⟩,
  ⟨3450193,3738257⟩,
  ⟨3450132,3738202⟩,
  ⟨3450071,3738146⟩,
  ⟨3450011,3738090⟩,
  ⟨3449950,3738035⟩,
  ⟨3449889,3737979⟩,
  ⟨3449829,3737923⟩,
  ⟨3449768,3737868⟩,
  ⟨3449707,3737812⟩,
  ⟨3449647,3737757⟩,
  ⟨3449586,3737701⟩,
  ⟨3449525,3737645⟩,
  ⟨3449465,3737590⟩,
  ⟨3449404,3737534⟩,
  ⟨3449343,3737479⟩,
  ⟨3449283,3737423⟩,
  ⟨3449222,3737368⟩,
  ⟨3449162,3737312⟩
]

theorem screenA156000Block09024_09056 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09024 screenA156000Boundary09056 screenA156000Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9024 screenA156000Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09056_09088 : List CellEndpoint := [
  ⟨3449101,3737256⟩,
  ⟨3449040,3737201⟩,
  ⟨3448980,3737145⟩,
  ⟨3448919,3737090⟩,
  ⟨3448858,3737034⟩,
  ⟨3448798,3736979⟩,
  ⟨3448737,3736923⟩,
  ⟨3448677,3736868⟩,
  ⟨3448616,3736812⟩,
  ⟨3448556,3736757⟩,
  ⟨3448495,3736701⟩,
  ⟨3448434,3736646⟩,
  ⟨3448374,3736590⟩,
  ⟨3448313,3736535⟩,
  ⟨3448253,3736479⟩,
  ⟨3448192,3736424⟩,
  ⟨3448132,3736368⟩,
  ⟨3448071,3736313⟩,
  ⟨3448011,3736257⟩,
  ⟨3447950,3736202⟩,
  ⟨3447890,3736147⟩,
  ⟨3447829,3736091⟩,
  ⟨3447769,3736036⟩,
  ⟨3447708,3735980⟩,
  ⟨3447648,3735925⟩,
  ⟨3447587,3735869⟩,
  ⟨3447527,3735814⟩,
  ⟨3447466,3735759⟩,
  ⟨3447406,3735703⟩,
  ⟨3447345,3735648⟩,
  ⟨3447285,3735592⟩,
  ⟨3447224,3735537⟩
]

theorem screenA156000Block09056_09088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09056 screenA156000Boundary09088 screenA156000Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9056 screenA156000Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09088_09120 : List CellEndpoint := [
  ⟨3447164,3735482⟩,
  ⟨3447103,3735426⟩,
  ⟨3447043,3735371⟩,
  ⟨3446982,3735316⟩,
  ⟨3446922,3735260⟩,
  ⟨3446862,3735205⟩,
  ⟨3446801,3735150⟩,
  ⟨3446741,3735094⟩,
  ⟨3446680,3735039⟩,
  ⟨3446620,3734984⟩,
  ⟨3446560,3734928⟩,
  ⟨3446499,3734873⟩,
  ⟨3446439,3734818⟩,
  ⟨3446378,3734762⟩,
  ⟨3446318,3734707⟩,
  ⟨3446258,3734652⟩,
  ⟨3446197,3734596⟩,
  ⟨3446137,3734541⟩,
  ⟨3446077,3734486⟩,
  ⟨3446016,3734430⟩,
  ⟨3445956,3734375⟩,
  ⟨3445896,3734320⟩,
  ⟨3445835,3734265⟩,
  ⟨3445775,3734209⟩,
  ⟨3445715,3734154⟩,
  ⟨3445654,3734099⟩,
  ⟨3445594,3734044⟩,
  ⟨3445534,3733988⟩,
  ⟨3445473,3733933⟩,
  ⟨3445413,3733878⟩,
  ⟨3445353,3733823⟩,
  ⟨3445292,3733768⟩
]

theorem screenA156000Block09088_09120 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09088 screenA156000Boundary09120 screenA156000Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9088 screenA156000Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09120_09152 : List CellEndpoint := [
  ⟨3445232,3733712⟩,
  ⟨3445172,3733657⟩,
  ⟨3445112,3733602⟩,
  ⟨3445051,3733547⟩,
  ⟨3444991,3733492⟩,
  ⟨3444931,3733436⟩,
  ⟨3444871,3733381⟩,
  ⟨3444810,3733326⟩,
  ⟨3444750,3733271⟩,
  ⟨3444690,3733216⟩,
  ⟨3444630,3733161⟩,
  ⟨3444569,3733105⟩,
  ⟨3444509,3733050⟩,
  ⟨3444449,3732995⟩,
  ⟨3444389,3732940⟩,
  ⟨3444329,3732885⟩,
  ⟨3444268,3732830⟩,
  ⟨3444208,3732775⟩,
  ⟨3444148,3732720⟩,
  ⟨3444088,3732664⟩,
  ⟨3444028,3732609⟩,
  ⟨3443968,3732554⟩,
  ⟨3443907,3732499⟩,
  ⟨3443847,3732444⟩,
  ⟨3443787,3732389⟩,
  ⟨3443727,3732334⟩,
  ⟨3443667,3732279⟩,
  ⟨3443607,3732224⟩,
  ⟨3443547,3732169⟩,
  ⟨3443486,3732114⟩,
  ⟨3443426,3732059⟩,
  ⟨3443366,3732004⟩
]

theorem screenA156000Block09120_09152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09120 screenA156000Boundary09152 screenA156000Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9120 screenA156000Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09152_09184 : List CellEndpoint := [
  ⟨3443306,3731949⟩,
  ⟨3443246,3731893⟩,
  ⟨3443186,3731838⟩,
  ⟨3443126,3731783⟩,
  ⟨3443066,3731728⟩,
  ⟨3443006,3731673⟩,
  ⟨3442946,3731618⟩,
  ⟨3442885,3731563⟩,
  ⟨3442825,3731508⟩,
  ⟨3442765,3731453⟩,
  ⟨3442705,3731398⟩,
  ⟨3442645,3731343⟩,
  ⟨3442585,3731288⟩,
  ⟨3442525,3731234⟩,
  ⟨3442465,3731179⟩,
  ⟨3442405,3731124⟩,
  ⟨3442345,3731069⟩,
  ⟨3442285,3731014⟩,
  ⟨3442225,3730959⟩,
  ⟨3442165,3730904⟩,
  ⟨3442105,3730849⟩,
  ⟨3442045,3730794⟩,
  ⟨3441985,3730739⟩,
  ⟨3441925,3730684⟩,
  ⟨3441865,3730629⟩,
  ⟨3441805,3730574⟩,
  ⟨3441745,3730519⟩,
  ⟨3441685,3730464⟩,
  ⟨3441625,3730410⟩,
  ⟨3441565,3730355⟩,
  ⟨3441505,3730300⟩,
  ⟨3441445,3730245⟩
]

theorem screenA156000Block09152_09184 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09152 screenA156000Boundary09184 screenA156000Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9152 screenA156000Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows09184_09216 : List CellEndpoint := [
  ⟨3441385,3730190⟩,
  ⟨3441325,3730135⟩,
  ⟨3441265,3730080⟩,
  ⟨3441206,3730026⟩,
  ⟨3441146,3729971⟩,
  ⟨3441086,3729916⟩,
  ⟨3441026,3729861⟩,
  ⟨3440966,3729806⟩,
  ⟨3440906,3729751⟩,
  ⟨3440846,3729697⟩,
  ⟨3440786,3729642⟩,
  ⟨3440726,3729587⟩,
  ⟨3440666,3729532⟩,
  ⟨3440607,3729477⟩,
  ⟨3440547,3729422⟩,
  ⟨3440487,3729368⟩,
  ⟨3440427,3729313⟩,
  ⟨3440367,3729258⟩,
  ⟨3440307,3729203⟩,
  ⟨3440247,3729149⟩,
  ⟨3440188,3729094⟩,
  ⟨3440128,3729039⟩,
  ⟨3440068,3728984⟩,
  ⟨3440008,3728930⟩,
  ⟨3439948,3728875⟩,
  ⟨3439888,3728820⟩,
  ⟨3439829,3728765⟩,
  ⟨3439769,3728711⟩,
  ⟨3439709,3728656⟩,
  ⟨3439649,3728601⟩,
  ⟨3439590,3728546⟩,
  ⟨3439530,3728492⟩
]

theorem screenA156000Block09184_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09184 screenA156000Boundary09216 screenA156000Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 9184 screenA156000Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows08704_08768 : List CellEndpoint := screenA156000Rows08704_08736++screenA156000Rows08736_08768
theorem screenA156000Block08704_08768 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08704 screenA156000Boundary08768 screenA156000Rows08704_08768 :=
  screenA156000Block08704_08736.append screenA156000Block08736_08768

def screenA156000Rows08768_08832 : List CellEndpoint := screenA156000Rows08768_08800++screenA156000Rows08800_08832
theorem screenA156000Block08768_08832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08768 screenA156000Boundary08832 screenA156000Rows08768_08832 :=
  screenA156000Block08768_08800.append screenA156000Block08800_08832

def screenA156000Rows08704_08832 : List CellEndpoint := screenA156000Rows08704_08768++screenA156000Rows08768_08832
theorem screenA156000Block08704_08832 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08704 screenA156000Boundary08832 screenA156000Rows08704_08832 :=
  screenA156000Block08704_08768.append screenA156000Block08768_08832

def screenA156000Rows08832_08896 : List CellEndpoint := screenA156000Rows08832_08864++screenA156000Rows08864_08896
theorem screenA156000Block08832_08896 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08832 screenA156000Boundary08896 screenA156000Rows08832_08896 :=
  screenA156000Block08832_08864.append screenA156000Block08864_08896

def screenA156000Rows08896_08960 : List CellEndpoint := screenA156000Rows08896_08928++screenA156000Rows08928_08960
theorem screenA156000Block08896_08960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08896 screenA156000Boundary08960 screenA156000Rows08896_08960 :=
  screenA156000Block08896_08928.append screenA156000Block08928_08960

def screenA156000Rows08832_08960 : List CellEndpoint := screenA156000Rows08832_08896++screenA156000Rows08896_08960
theorem screenA156000Block08832_08960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08832 screenA156000Boundary08960 screenA156000Rows08832_08960 :=
  screenA156000Block08832_08896.append screenA156000Block08896_08960

def screenA156000Rows08704_08960 : List CellEndpoint := screenA156000Rows08704_08832++screenA156000Rows08832_08960
theorem screenA156000Block08704_08960 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08704 screenA156000Boundary08960 screenA156000Rows08704_08960 :=
  screenA156000Block08704_08832.append screenA156000Block08832_08960

def screenA156000Rows08960_09024 : List CellEndpoint := screenA156000Rows08960_08992++screenA156000Rows08992_09024
theorem screenA156000Block08960_09024 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08960 screenA156000Boundary09024 screenA156000Rows08960_09024 :=
  screenA156000Block08960_08992.append screenA156000Block08992_09024

def screenA156000Rows09024_09088 : List CellEndpoint := screenA156000Rows09024_09056++screenA156000Rows09056_09088
theorem screenA156000Block09024_09088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09024 screenA156000Boundary09088 screenA156000Rows09024_09088 :=
  screenA156000Block09024_09056.append screenA156000Block09056_09088

def screenA156000Rows08960_09088 : List CellEndpoint := screenA156000Rows08960_09024++screenA156000Rows09024_09088
theorem screenA156000Block08960_09088 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08960 screenA156000Boundary09088 screenA156000Rows08960_09088 :=
  screenA156000Block08960_09024.append screenA156000Block09024_09088

def screenA156000Rows09088_09152 : List CellEndpoint := screenA156000Rows09088_09120++screenA156000Rows09120_09152
theorem screenA156000Block09088_09152 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09088 screenA156000Boundary09152 screenA156000Rows09088_09152 :=
  screenA156000Block09088_09120.append screenA156000Block09120_09152

def screenA156000Rows09152_09216 : List CellEndpoint := screenA156000Rows09152_09184++screenA156000Rows09184_09216
theorem screenA156000Block09152_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09152 screenA156000Boundary09216 screenA156000Rows09152_09216 :=
  screenA156000Block09152_09184.append screenA156000Block09184_09216

def screenA156000Rows09088_09216 : List CellEndpoint := screenA156000Rows09088_09152++screenA156000Rows09152_09216
theorem screenA156000Block09088_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary09088 screenA156000Boundary09216 screenA156000Rows09088_09216 :=
  screenA156000Block09088_09152.append screenA156000Block09152_09216

def screenA156000Rows08960_09216 : List CellEndpoint := screenA156000Rows08960_09088++screenA156000Rows09088_09216
theorem screenA156000Block08960_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08960 screenA156000Boundary09216 screenA156000Rows08960_09216 :=
  screenA156000Block08960_09088.append screenA156000Block09088_09216

def screenA156000Rows08704_09216 : List CellEndpoint := screenA156000Rows08704_08960++screenA156000Rows08960_09216
theorem screenA156000Block08704_09216 : GridCertificateBlock screenA156000Parameters screenA156000Boundary08704 screenA156000Boundary09216 screenA156000Rows08704_09216 :=
  screenA156000Block08704_08960.append screenA156000Block08960_09216

end V8.RealModel.ScreenGrid
