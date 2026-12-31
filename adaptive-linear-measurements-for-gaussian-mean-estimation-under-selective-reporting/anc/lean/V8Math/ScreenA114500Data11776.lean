import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows11776_11808 : List CellEndpoint := [
  ⟨3205476,3514605⟩,
  ⟨3205425,3514560⟩,
  ⟨3205374,3514515⟩,
  ⟨3205324,3514470⟩,
  ⟨3205273,3514425⟩,
  ⟨3205222,3514380⟩,
  ⟨3205172,3514335⟩,
  ⟨3205121,3514290⟩,
  ⟨3205070,3514245⟩,
  ⟨3205020,3514199⟩,
  ⟨3204969,3514154⟩,
  ⟨3204919,3514109⟩,
  ⟨3204868,3514064⟩,
  ⟨3204817,3514019⟩,
  ⟨3204767,3513974⟩,
  ⟨3204716,3513929⟩,
  ⟨3204666,3513884⟩,
  ⟨3204615,3513839⟩,
  ⟨3204564,3513794⟩,
  ⟨3204514,3513749⟩,
  ⟨3204463,3513704⟩,
  ⟨3204413,3513659⟩,
  ⟨3204362,3513614⟩,
  ⟨3204312,3513569⟩,
  ⟨3204261,3513524⟩,
  ⟨3204210,3513479⟩,
  ⟨3204160,3513434⟩,
  ⟨3204109,3513389⟩,
  ⟨3204059,3513344⟩,
  ⟨3204008,3513299⟩,
  ⟨3203958,3513254⟩,
  ⟨3203907,3513209⟩
]

theorem screenA114500Block11776_11808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11776 screenA114500Boundary11808 screenA114500Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11776 screenA114500Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11808_11840 : List CellEndpoint := [
  ⟨3203857,3513164⟩,
  ⟨3203806,3513119⟩,
  ⟨3203755,3513074⟩,
  ⟨3203705,3513029⟩,
  ⟨3203654,3512984⟩,
  ⟨3203604,3512939⟩,
  ⟨3203553,3512894⟩,
  ⟨3203503,3512849⟩,
  ⟨3203452,3512804⟩,
  ⟨3203402,3512759⟩,
  ⟨3203351,3512714⟩,
  ⟨3203301,3512669⟩,
  ⟨3203250,3512624⟩,
  ⟨3203200,3512579⟩,
  ⟨3203149,3512534⟩,
  ⟨3203099,3512489⟩,
  ⟨3203048,3512444⟩,
  ⟨3202998,3512399⟩,
  ⟨3202947,3512354⟩,
  ⟨3202897,3512309⟩,
  ⟨3202846,3512264⟩,
  ⟨3202796,3512219⟩,
  ⟨3202745,3512174⟩,
  ⟨3202695,3512129⟩,
  ⟨3202645,3512084⟩,
  ⟨3202594,3512040⟩,
  ⟨3202544,3511995⟩,
  ⟨3202493,3511950⟩,
  ⟨3202443,3511905⟩,
  ⟨3202392,3511860⟩,
  ⟨3202342,3511815⟩,
  ⟨3202291,3511770⟩
]

theorem screenA114500Block11808_11840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11808 screenA114500Boundary11840 screenA114500Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11808 screenA114500Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11840_11872 : List CellEndpoint := [
  ⟨3202241,3511725⟩,
  ⟨3202190,3511680⟩,
  ⟨3202140,3511635⟩,
  ⟨3202090,3511591⟩,
  ⟨3202039,3511546⟩,
  ⟨3201989,3511501⟩,
  ⟨3201938,3511456⟩,
  ⟨3201888,3511411⟩,
  ⟨3201838,3511366⟩,
  ⟨3201787,3511321⟩,
  ⟨3201737,3511276⟩,
  ⟨3201686,3511232⟩,
  ⟨3201636,3511187⟩,
  ⟨3201586,3511142⟩,
  ⟨3201535,3511097⟩,
  ⟨3201485,3511052⟩,
  ⟨3201434,3511007⟩,
  ⟨3201384,3510962⟩,
  ⟨3201334,3510918⟩,
  ⟨3201283,3510873⟩,
  ⟨3201233,3510828⟩,
  ⟨3201182,3510783⟩,
  ⟨3201132,3510738⟩,
  ⟨3201082,3510693⟩,
  ⟨3201031,3510649⟩,
  ⟨3200981,3510604⟩,
  ⟨3200931,3510559⟩,
  ⟨3200880,3510514⟩,
  ⟨3200830,3510469⟩,
  ⟨3200780,3510425⟩,
  ⟨3200729,3510380⟩,
  ⟨3200679,3510335⟩
]

theorem screenA114500Block11840_11872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11840 screenA114500Boundary11872 screenA114500Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11840 screenA114500Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11872_11904 : List CellEndpoint := [
  ⟨3200629,3510290⟩,
  ⟨3200578,3510245⟩,
  ⟨3200528,3510201⟩,
  ⟨3200478,3510156⟩,
  ⟨3200427,3510111⟩,
  ⟨3200377,3510066⟩,
  ⟨3200327,3510022⟩,
  ⟨3200276,3509977⟩,
  ⟨3200226,3509932⟩,
  ⟨3200176,3509887⟩,
  ⟨3200125,3509842⟩,
  ⟨3200075,3509798⟩,
  ⟨3200025,3509753⟩,
  ⟨3199974,3509708⟩,
  ⟨3199924,3509663⟩,
  ⟨3199874,3509619⟩,
  ⟨3199824,3509574⟩,
  ⟨3199773,3509529⟩,
  ⟨3199723,3509484⟩,
  ⟨3199673,3509440⟩,
  ⟨3199622,3509395⟩,
  ⟨3199572,3509350⟩,
  ⟨3199522,3509306⟩,
  ⟨3199472,3509261⟩,
  ⟨3199421,3509216⟩,
  ⟨3199371,3509171⟩,
  ⟨3199321,3509127⟩,
  ⟨3199271,3509082⟩,
  ⟨3199220,3509037⟩,
  ⟨3199170,3508993⟩,
  ⟨3199120,3508948⟩,
  ⟨3199070,3508903⟩
]

theorem screenA114500Block11872_11904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11872 screenA114500Boundary11904 screenA114500Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11872 screenA114500Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11904_11936 : List CellEndpoint := [
  ⟨3199019,3508859⟩,
  ⟨3198969,3508814⟩,
  ⟨3198919,3508769⟩,
  ⟨3198869,3508725⟩,
  ⟨3198818,3508680⟩,
  ⟨3198768,3508635⟩,
  ⟨3198718,3508590⟩,
  ⟨3198668,3508546⟩,
  ⟨3198618,3508501⟩,
  ⟨3198567,3508457⟩,
  ⟨3198517,3508412⟩,
  ⟨3198467,3508367⟩,
  ⟨3198417,3508323⟩,
  ⟨3198367,3508278⟩,
  ⟨3198316,3508233⟩,
  ⟨3198266,3508189⟩,
  ⟨3198216,3508144⟩,
  ⟨3198166,3508099⟩,
  ⟨3198116,3508055⟩,
  ⟨3198066,3508010⟩,
  ⟨3198015,3507965⟩,
  ⟨3197965,3507921⟩,
  ⟨3197915,3507876⟩,
  ⟨3197865,3507832⟩,
  ⟨3197815,3507787⟩,
  ⟨3197765,3507742⟩,
  ⟨3197714,3507698⟩,
  ⟨3197664,3507653⟩,
  ⟨3197614,3507609⟩,
  ⟨3197564,3507564⟩,
  ⟨3197514,3507519⟩,
  ⟨3197464,3507475⟩
]

theorem screenA114500Block11904_11936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11904 screenA114500Boundary11936 screenA114500Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11904 screenA114500Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11936_11968 : List CellEndpoint := [
  ⟨3197414,3507430⟩,
  ⟨3197363,3507386⟩,
  ⟨3197313,3507341⟩,
  ⟨3197263,3507297⟩,
  ⟨3197213,3507252⟩,
  ⟨3197163,3507207⟩,
  ⟨3197113,3507163⟩,
  ⟨3197063,3507118⟩,
  ⟨3197013,3507074⟩,
  ⟨3196962,3507029⟩,
  ⟨3196912,3506985⟩,
  ⟨3196862,3506940⟩,
  ⟨3196812,3506895⟩,
  ⟨3196762,3506851⟩,
  ⟨3196712,3506806⟩,
  ⟨3196662,3506762⟩,
  ⟨3196612,3506717⟩,
  ⟨3196562,3506673⟩,
  ⟨3196512,3506628⟩,
  ⟨3196462,3506584⟩,
  ⟨3196411,3506539⟩,
  ⟨3196361,3506495⟩,
  ⟨3196311,3506450⟩,
  ⟨3196261,3506406⟩,
  ⟨3196211,3506361⟩,
  ⟨3196161,3506317⟩,
  ⟨3196111,3506272⟩,
  ⟨3196061,3506228⟩,
  ⟨3196011,3506183⟩,
  ⟨3195961,3506139⟩,
  ⟨3195911,3506094⟩,
  ⟨3195861,3506050⟩
]

theorem screenA114500Block11936_11968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11936 screenA114500Boundary11968 screenA114500Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11936 screenA114500Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11968_12000 : List CellEndpoint := [
  ⟨3195811,3506005⟩,
  ⟨3195761,3505961⟩,
  ⟨3195711,3505916⟩,
  ⟨3195661,3505872⟩,
  ⟨3195611,3505827⟩,
  ⟨3195561,3505783⟩,
  ⟨3195511,3505738⟩,
  ⟨3195461,3505694⟩,
  ⟨3195411,3505650⟩,
  ⟨3195361,3505605⟩,
  ⟨3195311,3505561⟩,
  ⟨3195261,3505516⟩,
  ⟨3195211,3505472⟩,
  ⟨3195161,3505427⟩,
  ⟨3195111,3505383⟩,
  ⟨3195061,3505338⟩,
  ⟨3195011,3505294⟩,
  ⟨3194961,3505250⟩,
  ⟨3194911,3505205⟩,
  ⟨3194861,3505161⟩,
  ⟨3194811,3505116⟩,
  ⟨3194761,3505072⟩,
  ⟨3194711,3505027⟩,
  ⟨3194661,3504983⟩,
  ⟨3194611,3504939⟩,
  ⟨3194561,3504894⟩,
  ⟨3194511,3504850⟩,
  ⟨3194461,3504805⟩,
  ⟨3194411,3504761⟩,
  ⟨3194361,3504717⟩,
  ⟨3194311,3504672⟩,
  ⟨3194261,3504628⟩
]

theorem screenA114500Block11968_12000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11968 screenA114500Boundary12000 screenA114500Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 11968 screenA114500Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12000_12032 : List CellEndpoint := [
  ⟨3194211,3504584⟩,
  ⟨3194161,3504539⟩,
  ⟨3194111,3504495⟩,
  ⟨3194062,3504450⟩,
  ⟨3194012,3504406⟩,
  ⟨3193962,3504362⟩,
  ⟨3193912,3504317⟩,
  ⟨3193862,3504273⟩,
  ⟨3193812,3504229⟩,
  ⟨3193762,3504184⟩,
  ⟨3193712,3504140⟩,
  ⟨3193662,3504096⟩,
  ⟨3193612,3504051⟩,
  ⟨3193562,3504007⟩,
  ⟨3193513,3503963⟩,
  ⟨3193463,3503918⟩,
  ⟨3193413,3503874⟩,
  ⟨3193363,3503830⟩,
  ⟨3193313,3503785⟩,
  ⟨3193263,3503741⟩,
  ⟨3193213,3503697⟩,
  ⟨3193163,3503652⟩,
  ⟨3193113,3503608⟩,
  ⟨3193064,3503564⟩,
  ⟨3193014,3503519⟩,
  ⟨3192964,3503475⟩,
  ⟨3192914,3503431⟩,
  ⟨3192864,3503387⟩,
  ⟨3192814,3503342⟩,
  ⟨3192765,3503298⟩,
  ⟨3192715,3503254⟩,
  ⟨3192665,3503209⟩
]

theorem screenA114500Block12000_12032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12000 screenA114500Boundary12032 screenA114500Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12000 screenA114500Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12032_12064 : List CellEndpoint := [
  ⟨3192615,3503165⟩,
  ⟨3192565,3503121⟩,
  ⟨3192515,3503077⟩,
  ⟨3192466,3503032⟩,
  ⟨3192416,3502988⟩,
  ⟨3192366,3502944⟩,
  ⟨3192316,3502900⟩,
  ⟨3192266,3502855⟩,
  ⟨3192216,3502811⟩,
  ⟨3192167,3502767⟩,
  ⟨3192117,3502723⟩,
  ⟨3192067,3502678⟩,
  ⟨3192017,3502634⟩,
  ⟨3191967,3502590⟩,
  ⟨3191918,3502546⟩,
  ⟨3191868,3502501⟩,
  ⟨3191818,3502457⟩,
  ⟨3191768,3502413⟩,
  ⟨3191718,3502369⟩,
  ⟨3191669,3502324⟩,
  ⟨3191619,3502280⟩,
  ⟨3191569,3502236⟩,
  ⟨3191519,3502192⟩,
  ⟨3191470,3502148⟩,
  ⟨3191420,3502103⟩,
  ⟨3191370,3502059⟩,
  ⟨3191320,3502015⟩,
  ⟨3191271,3501971⟩,
  ⟨3191221,3501927⟩,
  ⟨3191171,3501882⟩,
  ⟨3191121,3501838⟩,
  ⟨3191072,3501794⟩
]

theorem screenA114500Block12032_12064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12032 screenA114500Boundary12064 screenA114500Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12032 screenA114500Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12064_12096 : List CellEndpoint := [
  ⟨3191022,3501750⟩,
  ⟨3190972,3501706⟩,
  ⟨3190922,3501662⟩,
  ⟨3190873,3501617⟩,
  ⟨3190823,3501573⟩,
  ⟨3190773,3501529⟩,
  ⟨3190723,3501485⟩,
  ⟨3190674,3501441⟩,
  ⟨3190624,3501397⟩,
  ⟨3190574,3501353⟩,
  ⟨3190525,3501308⟩,
  ⟨3190475,3501264⟩,
  ⟨3190425,3501220⟩,
  ⟨3190376,3501176⟩,
  ⟨3190326,3501132⟩,
  ⟨3190276,3501088⟩,
  ⟨3190226,3501044⟩,
  ⟨3190177,3500999⟩,
  ⟨3190127,3500955⟩,
  ⟨3190077,3500911⟩,
  ⟨3190028,3500867⟩,
  ⟨3189978,3500823⟩,
  ⟨3189928,3500779⟩,
  ⟨3189879,3500735⟩,
  ⟨3189829,3500691⟩,
  ⟨3189779,3500647⟩,
  ⟨3189730,3500603⟩,
  ⟨3189680,3500558⟩,
  ⟨3189630,3500514⟩,
  ⟨3189581,3500470⟩,
  ⟨3189531,3500426⟩,
  ⟨3189481,3500382⟩
]

theorem screenA114500Block12064_12096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12064 screenA114500Boundary12096 screenA114500Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12064 screenA114500Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12096_12128 : List CellEndpoint := [
  ⟨3189432,3500338⟩,
  ⟨3189382,3500294⟩,
  ⟨3189333,3500250⟩,
  ⟨3189283,3500206⟩,
  ⟨3189233,3500162⟩,
  ⟨3189184,3500118⟩,
  ⟨3189134,3500074⟩,
  ⟨3189084,3500030⟩,
  ⟨3189035,3499986⟩,
  ⟨3188985,3499942⟩,
  ⟨3188936,3499897⟩,
  ⟨3188886,3499853⟩,
  ⟨3188836,3499809⟩,
  ⟨3188787,3499765⟩,
  ⟨3188737,3499721⟩,
  ⟨3188687,3499677⟩,
  ⟨3188638,3499633⟩,
  ⟨3188588,3499589⟩,
  ⟨3188539,3499545⟩,
  ⟨3188489,3499501⟩,
  ⟨3188440,3499457⟩,
  ⟨3188390,3499413⟩,
  ⟨3188340,3499369⟩,
  ⟨3188291,3499325⟩,
  ⟨3188241,3499281⟩,
  ⟨3188192,3499237⟩,
  ⟨3188142,3499193⟩,
  ⟨3188093,3499149⟩,
  ⟨3188043,3499105⟩,
  ⟨3187993,3499061⟩,
  ⟨3187944,3499017⟩,
  ⟨3187894,3498973⟩
]

theorem screenA114500Block12096_12128 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12096 screenA114500Boundary12128 screenA114500Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12096 screenA114500Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12128_12160 : List CellEndpoint := [
  ⟨3187845,3498929⟩,
  ⟨3187795,3498885⟩,
  ⟨3187746,3498841⟩,
  ⟨3187696,3498797⟩,
  ⟨3187647,3498754⟩,
  ⟨3187597,3498710⟩,
  ⟨3187548,3498666⟩,
  ⟨3187498,3498622⟩,
  ⟨3187449,3498578⟩,
  ⟨3187399,3498534⟩,
  ⟨3187350,3498490⟩,
  ⟨3187300,3498446⟩,
  ⟨3187251,3498402⟩,
  ⟨3187201,3498358⟩,
  ⟨3187152,3498314⟩,
  ⟨3187102,3498270⟩,
  ⟨3187053,3498226⟩,
  ⟨3187003,3498182⟩,
  ⟨3186954,3498138⟩,
  ⟨3186904,3498094⟩,
  ⟨3186855,3498051⟩,
  ⟨3186805,3498007⟩,
  ⟨3186756,3497963⟩,
  ⟨3186706,3497919⟩,
  ⟨3186657,3497875⟩,
  ⟨3186607,3497831⟩,
  ⟨3186558,3497787⟩,
  ⟨3186508,3497743⟩,
  ⟨3186459,3497699⟩,
  ⟨3186409,3497656⟩,
  ⟨3186360,3497612⟩,
  ⟨3186311,3497568⟩
]

theorem screenA114500Block12128_12160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12128 screenA114500Boundary12160 screenA114500Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12128 screenA114500Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12160_12192 : List CellEndpoint := [
  ⟨3186261,3497524⟩,
  ⟨3186212,3497480⟩,
  ⟨3186162,3497436⟩,
  ⟨3186113,3497392⟩,
  ⟨3186063,3497348⟩,
  ⟨3186014,3497305⟩,
  ⟨3185965,3497261⟩,
  ⟨3185915,3497217⟩,
  ⟨3185866,3497173⟩,
  ⟨3185816,3497129⟩,
  ⟨3185767,3497085⟩,
  ⟨3185717,3497042⟩,
  ⟨3185668,3496998⟩,
  ⟨3185619,3496954⟩,
  ⟨3185569,3496910⟩,
  ⟨3185520,3496866⟩,
  ⟨3185470,3496822⟩,
  ⟨3185421,3496779⟩,
  ⟨3185372,3496735⟩,
  ⟨3185322,3496691⟩,
  ⟨3185273,3496647⟩,
  ⟨3185224,3496603⟩,
  ⟨3185174,3496560⟩,
  ⟨3185125,3496516⟩,
  ⟨3185075,3496472⟩,
  ⟨3185026,3496428⟩,
  ⟨3184977,3496384⟩,
  ⟨3184927,3496341⟩,
  ⟨3184878,3496297⟩,
  ⟨3184829,3496253⟩,
  ⟨3184779,3496209⟩,
  ⟨3184730,3496165⟩
]

theorem screenA114500Block12160_12192 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12160 screenA114500Boundary12192 screenA114500Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12160 screenA114500Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12192_12224 : List CellEndpoint := [
  ⟨3184681,3496122⟩,
  ⟨3184631,3496078⟩,
  ⟨3184582,3496034⟩,
  ⟨3184532,3495990⟩,
  ⟨3184483,3495947⟩,
  ⟨3184434,3495903⟩,
  ⟨3184384,3495859⟩,
  ⟨3184335,3495815⟩,
  ⟨3184286,3495772⟩,
  ⟨3184236,3495728⟩,
  ⟨3184187,3495684⟩,
  ⟨3184138,3495640⟩,
  ⟨3184089,3495597⟩,
  ⟨3184039,3495553⟩,
  ⟨3183990,3495509⟩,
  ⟨3183941,3495465⟩,
  ⟨3183891,3495422⟩,
  ⟨3183842,3495378⟩,
  ⟨3183793,3495334⟩,
  ⟨3183743,3495291⟩,
  ⟨3183694,3495247⟩,
  ⟨3183645,3495203⟩,
  ⟨3183596,3495159⟩,
  ⟨3183546,3495116⟩,
  ⟨3183497,3495072⟩,
  ⟨3183448,3495028⟩,
  ⟨3183398,3494985⟩,
  ⟨3183349,3494941⟩,
  ⟨3183300,3494897⟩,
  ⟨3183251,3494854⟩,
  ⟨3183201,3494810⟩,
  ⟨3183152,3494766⟩
]

theorem screenA114500Block12192_12224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12192 screenA114500Boundary12224 screenA114500Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12192 screenA114500Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12224_12256 : List CellEndpoint := [
  ⟨3183103,3494723⟩,
  ⟨3183054,3494679⟩,
  ⟨3183004,3494635⟩,
  ⟨3182955,3494592⟩,
  ⟨3182906,3494548⟩,
  ⟨3182857,3494504⟩,
  ⟨3182807,3494461⟩,
  ⟨3182758,3494417⟩,
  ⟨3182709,3494373⟩,
  ⟨3182660,3494330⟩,
  ⟨3182610,3494286⟩,
  ⟨3182561,3494242⟩,
  ⟨3182512,3494199⟩,
  ⟨3182463,3494155⟩,
  ⟨3182413,3494111⟩,
  ⟨3182364,3494068⟩,
  ⟨3182315,3494024⟩,
  ⟨3182266,3493981⟩,
  ⟨3182217,3493937⟩,
  ⟨3182167,3493893⟩,
  ⟨3182118,3493850⟩,
  ⟨3182069,3493806⟩,
  ⟨3182020,3493763⟩,
  ⟨3181971,3493719⟩,
  ⟨3181921,3493675⟩,
  ⟨3181872,3493632⟩,
  ⟨3181823,3493588⟩,
  ⟨3181774,3493545⟩,
  ⟨3181725,3493501⟩,
  ⟨3181676,3493457⟩,
  ⟨3181626,3493414⟩,
  ⟨3181577,3493370⟩
]

theorem screenA114500Block12224_12256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12224 screenA114500Boundary12256 screenA114500Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12224 screenA114500Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12256_12288 : List CellEndpoint := [
  ⟨3181528,3493327⟩,
  ⟨3181479,3493283⟩,
  ⟨3181430,3493239⟩,
  ⟨3181381,3493196⟩,
  ⟨3181332,3493152⟩,
  ⟨3181282,3493109⟩,
  ⟨3181233,3493065⟩,
  ⟨3181184,3493022⟩,
  ⟨3181135,3492978⟩,
  ⟨3181086,3492935⟩,
  ⟨3181037,3492891⟩,
  ⟨3180988,3492848⟩,
  ⟨3180938,3492804⟩,
  ⟨3180889,3492760⟩,
  ⟨3180840,3492717⟩,
  ⟨3180791,3492673⟩,
  ⟨3180742,3492630⟩,
  ⟨3180693,3492586⟩,
  ⟨3180644,3492543⟩,
  ⟨3180595,3492499⟩,
  ⟨3180546,3492456⟩,
  ⟨3180496,3492412⟩,
  ⟨3180447,3492369⟩,
  ⟨3180398,3492325⟩,
  ⟨3180349,3492282⟩,
  ⟨3180300,3492238⟩,
  ⟨3180251,3492195⟩,
  ⟨3180202,3492151⟩,
  ⟨3180153,3492108⟩,
  ⟨3180104,3492064⟩,
  ⟨3180055,3492021⟩,
  ⟨3180006,3491977⟩
]

theorem screenA114500Block12256_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12256 screenA114500Boundary12288 screenA114500Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12256 screenA114500Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows11776_11840 : List CellEndpoint := screenA114500Rows11776_11808++screenA114500Rows11808_11840
theorem screenA114500Block11776_11840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11776 screenA114500Boundary11840 screenA114500Rows11776_11840 :=
  screenA114500Block11776_11808.append screenA114500Block11808_11840

def screenA114500Rows11840_11904 : List CellEndpoint := screenA114500Rows11840_11872++screenA114500Rows11872_11904
theorem screenA114500Block11840_11904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11840 screenA114500Boundary11904 screenA114500Rows11840_11904 :=
  screenA114500Block11840_11872.append screenA114500Block11872_11904

def screenA114500Rows11776_11904 : List CellEndpoint := screenA114500Rows11776_11840++screenA114500Rows11840_11904
theorem screenA114500Block11776_11904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11776 screenA114500Boundary11904 screenA114500Rows11776_11904 :=
  screenA114500Block11776_11840.append screenA114500Block11840_11904

def screenA114500Rows11904_11968 : List CellEndpoint := screenA114500Rows11904_11936++screenA114500Rows11936_11968
theorem screenA114500Block11904_11968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11904 screenA114500Boundary11968 screenA114500Rows11904_11968 :=
  screenA114500Block11904_11936.append screenA114500Block11936_11968

def screenA114500Rows11968_12032 : List CellEndpoint := screenA114500Rows11968_12000++screenA114500Rows12000_12032
theorem screenA114500Block11968_12032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11968 screenA114500Boundary12032 screenA114500Rows11968_12032 :=
  screenA114500Block11968_12000.append screenA114500Block12000_12032

def screenA114500Rows11904_12032 : List CellEndpoint := screenA114500Rows11904_11968++screenA114500Rows11968_12032
theorem screenA114500Block11904_12032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11904 screenA114500Boundary12032 screenA114500Rows11904_12032 :=
  screenA114500Block11904_11968.append screenA114500Block11968_12032

def screenA114500Rows11776_12032 : List CellEndpoint := screenA114500Rows11776_11904++screenA114500Rows11904_12032
theorem screenA114500Block11776_12032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11776 screenA114500Boundary12032 screenA114500Rows11776_12032 :=
  screenA114500Block11776_11904.append screenA114500Block11904_12032

def screenA114500Rows12032_12096 : List CellEndpoint := screenA114500Rows12032_12064++screenA114500Rows12064_12096
theorem screenA114500Block12032_12096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12032 screenA114500Boundary12096 screenA114500Rows12032_12096 :=
  screenA114500Block12032_12064.append screenA114500Block12064_12096

def screenA114500Rows12096_12160 : List CellEndpoint := screenA114500Rows12096_12128++screenA114500Rows12128_12160
theorem screenA114500Block12096_12160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12096 screenA114500Boundary12160 screenA114500Rows12096_12160 :=
  screenA114500Block12096_12128.append screenA114500Block12128_12160

def screenA114500Rows12032_12160 : List CellEndpoint := screenA114500Rows12032_12096++screenA114500Rows12096_12160
theorem screenA114500Block12032_12160 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12032 screenA114500Boundary12160 screenA114500Rows12032_12160 :=
  screenA114500Block12032_12096.append screenA114500Block12096_12160

def screenA114500Rows12160_12224 : List CellEndpoint := screenA114500Rows12160_12192++screenA114500Rows12192_12224
theorem screenA114500Block12160_12224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12160 screenA114500Boundary12224 screenA114500Rows12160_12224 :=
  screenA114500Block12160_12192.append screenA114500Block12192_12224

def screenA114500Rows12224_12288 : List CellEndpoint := screenA114500Rows12224_12256++screenA114500Rows12256_12288
theorem screenA114500Block12224_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12224 screenA114500Boundary12288 screenA114500Rows12224_12288 :=
  screenA114500Block12224_12256.append screenA114500Block12256_12288

def screenA114500Rows12160_12288 : List CellEndpoint := screenA114500Rows12160_12224++screenA114500Rows12224_12288
theorem screenA114500Block12160_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12160 screenA114500Boundary12288 screenA114500Rows12160_12288 :=
  screenA114500Block12160_12224.append screenA114500Block12224_12288

def screenA114500Rows12032_12288 : List CellEndpoint := screenA114500Rows12032_12160++screenA114500Rows12160_12288
theorem screenA114500Block12032_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12032 screenA114500Boundary12288 screenA114500Rows12032_12288 :=
  screenA114500Block12032_12160.append screenA114500Block12160_12288

def screenA114500Rows11776_12288 : List CellEndpoint := screenA114500Rows11776_12032++screenA114500Rows12032_12288
theorem screenA114500Block11776_12288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary11776 screenA114500Boundary12288 screenA114500Rows11776_12288 :=
  screenA114500Block11776_12032.append screenA114500Block12032_12288

end V8.RealModel.ScreenGrid
