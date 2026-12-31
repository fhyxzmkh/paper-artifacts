import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows11264_11296 : List CellEndpoint := [
  ⟨3194635,3504963⟩,
  ⟨3194582,3504916⟩,
  ⟨3194529,3504869⟩,
  ⟨3194476,3504822⟩,
  ⟨3194423,3504774⟩,
  ⟨3194370,3504727⟩,
  ⟨3194316,3504680⟩,
  ⟨3194263,3504633⟩,
  ⟨3194210,3504585⟩,
  ⟨3194157,3504538⟩,
  ⟨3194104,3504491⟩,
  ⟨3194051,3504444⟩,
  ⟨3193997,3504396⟩,
  ⟨3193944,3504349⟩,
  ⟨3193891,3504302⟩,
  ⟨3193838,3504255⟩,
  ⟨3193785,3504207⟩,
  ⟨3193732,3504160⟩,
  ⟨3193679,3504113⟩,
  ⟨3193626,3504066⟩,
  ⟨3193572,3504019⟩,
  ⟨3193519,3503971⟩,
  ⟨3193466,3503924⟩,
  ⟨3193413,3503877⟩,
  ⟨3193360,3503830⟩,
  ⟨3193307,3503783⟩,
  ⟨3193254,3503736⟩,
  ⟨3193201,3503688⟩,
  ⟨3193148,3503641⟩,
  ⟨3193094,3503594⟩,
  ⟨3193041,3503547⟩,
  ⟨3192988,3503500⟩
]

theorem screenA101300Block11264_11296 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11264 screenA101300Boundary11296 screenA101300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11264 screenA101300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11296_11328 : List CellEndpoint := [
  ⟨3192935,3503453⟩,
  ⟨3192882,3503405⟩,
  ⟨3192829,3503358⟩,
  ⟨3192776,3503311⟩,
  ⟨3192723,3503264⟩,
  ⟨3192670,3503217⟩,
  ⟨3192617,3503170⟩,
  ⟨3192564,3503123⟩,
  ⟨3192511,3503075⟩,
  ⟨3192458,3503028⟩,
  ⟨3192405,3502981⟩,
  ⟨3192352,3502934⟩,
  ⟨3192299,3502887⟩,
  ⟨3192246,3502840⟩,
  ⟨3192193,3502793⟩,
  ⟨3192140,3502746⟩,
  ⟨3192087,3502698⟩,
  ⟨3192034,3502651⟩,
  ⟨3191980,3502604⟩,
  ⟨3191927,3502557⟩,
  ⟨3191874,3502510⟩,
  ⟨3191821,3502463⟩,
  ⟨3191768,3502416⟩,
  ⟨3191715,3502369⟩,
  ⟨3191663,3502322⟩,
  ⟨3191610,3502275⟩,
  ⟨3191557,3502228⟩,
  ⟨3191504,3502181⟩,
  ⟨3191451,3502134⟩,
  ⟨3191398,3502087⟩,
  ⟨3191345,3502039⟩,
  ⟨3191292,3501992⟩
]

theorem screenA101300Block11296_11328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11296 screenA101300Boundary11328 screenA101300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11296 screenA101300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11328_11360 : List CellEndpoint := [
  ⟨3191239,3501945⟩,
  ⟨3191186,3501898⟩,
  ⟨3191133,3501851⟩,
  ⟨3191080,3501804⟩,
  ⟨3191027,3501757⟩,
  ⟨3190974,3501710⟩,
  ⟨3190921,3501663⟩,
  ⟨3190868,3501616⟩,
  ⟨3190815,3501569⟩,
  ⟨3190762,3501522⟩,
  ⟨3190709,3501475⟩,
  ⟨3190656,3501428⟩,
  ⟨3190603,3501381⟩,
  ⟨3190550,3501334⟩,
  ⟨3190498,3501287⟩,
  ⟨3190445,3501240⟩,
  ⟨3190392,3501193⟩,
  ⟨3190339,3501146⟩,
  ⟨3190286,3501099⟩,
  ⟨3190233,3501052⟩,
  ⟨3190180,3501005⟩,
  ⟨3190127,3500958⟩,
  ⟨3190074,3500911⟩,
  ⟨3190021,3500864⟩,
  ⟨3189968,3500817⟩,
  ⟨3189916,3500770⟩,
  ⟨3189863,3500724⟩,
  ⟨3189810,3500677⟩,
  ⟨3189757,3500630⟩,
  ⟨3189704,3500583⟩,
  ⟨3189651,3500536⟩,
  ⟨3189598,3500489⟩
]

theorem screenA101300Block11328_11360 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11328 screenA101300Boundary11360 screenA101300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11328 screenA101300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11360_11392 : List CellEndpoint := [
  ⟨3189546,3500442⟩,
  ⟨3189493,3500395⟩,
  ⟨3189440,3500348⟩,
  ⟨3189387,3500301⟩,
  ⟨3189334,3500254⟩,
  ⟨3189281,3500207⟩,
  ⟨3189229,3500160⟩,
  ⟨3189176,3500114⟩,
  ⟨3189123,3500067⟩,
  ⟨3189070,3500020⟩,
  ⟨3189017,3499973⟩,
  ⟨3188964,3499926⟩,
  ⟨3188912,3499879⟩,
  ⟨3188859,3499832⟩,
  ⟨3188806,3499785⟩,
  ⟨3188753,3499738⟩,
  ⟨3188700,3499692⟩,
  ⟨3188648,3499645⟩,
  ⟨3188595,3499598⟩,
  ⟨3188542,3499551⟩,
  ⟨3188489,3499504⟩,
  ⟨3188436,3499457⟩,
  ⟨3188384,3499410⟩,
  ⟨3188331,3499364⟩,
  ⟨3188278,3499317⟩,
  ⟨3188225,3499270⟩,
  ⟨3188173,3499223⟩,
  ⟨3188120,3499176⟩,
  ⟨3188067,3499129⟩,
  ⟨3188014,3499083⟩,
  ⟨3187961,3499036⟩,
  ⟨3187909,3498989⟩
]

theorem screenA101300Block11360_11392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11360 screenA101300Boundary11392 screenA101300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11360 screenA101300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11392_11424 : List CellEndpoint := [
  ⟨3187856,3498942⟩,
  ⟨3187803,3498895⟩,
  ⟨3187751,3498849⟩,
  ⟨3187698,3498802⟩,
  ⟨3187645,3498755⟩,
  ⟨3187592,3498708⟩,
  ⟨3187540,3498661⟩,
  ⟨3187487,3498615⟩,
  ⟨3187434,3498568⟩,
  ⟨3187381,3498521⟩,
  ⟨3187329,3498474⟩,
  ⟨3187276,3498427⟩,
  ⟨3187223,3498381⟩,
  ⟨3187171,3498334⟩,
  ⟨3187118,3498287⟩,
  ⟨3187065,3498240⟩,
  ⟨3187013,3498194⟩,
  ⟨3186960,3498147⟩,
  ⟨3186907,3498100⟩,
  ⟨3186855,3498053⟩,
  ⟨3186802,3498007⟩,
  ⟨3186749,3497960⟩,
  ⟨3186697,3497913⟩,
  ⟨3186644,3497866⟩,
  ⟨3186591,3497820⟩,
  ⟨3186539,3497773⟩,
  ⟨3186486,3497726⟩,
  ⟨3186433,3497679⟩,
  ⟨3186381,3497633⟩,
  ⟨3186328,3497586⟩,
  ⟨3186275,3497539⟩,
  ⟨3186223,3497493⟩
]

theorem screenA101300Block11392_11424 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11392 screenA101300Boundary11424 screenA101300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11392 screenA101300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11424_11456 : List CellEndpoint := [
  ⟨3186170,3497446⟩,
  ⟨3186117,3497399⟩,
  ⟨3186065,3497353⟩,
  ⟨3186012,3497306⟩,
  ⟨3185960,3497259⟩,
  ⟨3185907,3497213⟩,
  ⟨3185854,3497166⟩,
  ⟨3185802,3497119⟩,
  ⟨3185749,3497072⟩,
  ⟨3185697,3497026⟩,
  ⟨3185644,3496979⟩,
  ⟨3185591,3496932⟩,
  ⟨3185539,3496886⟩,
  ⟨3185486,3496839⟩,
  ⟨3185434,3496793⟩,
  ⟨3185381,3496746⟩,
  ⟨3185328,3496699⟩,
  ⟨3185276,3496653⟩,
  ⟨3185223,3496606⟩,
  ⟨3185171,3496559⟩,
  ⟨3185118,3496513⟩,
  ⟨3185066,3496466⟩,
  ⟨3185013,3496419⟩,
  ⟨3184961,3496373⟩,
  ⟨3184908,3496326⟩,
  ⟨3184855,3496280⟩,
  ⟨3184803,3496233⟩,
  ⟨3184750,3496186⟩,
  ⟨3184698,3496140⟩,
  ⟨3184645,3496093⟩,
  ⟨3184593,3496047⟩,
  ⟨3184540,3496000⟩
]

theorem screenA101300Block11424_11456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11424 screenA101300Boundary11456 screenA101300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11424 screenA101300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11456_11488 : List CellEndpoint := [
  ⟨3184488,3495953⟩,
  ⟨3184435,3495907⟩,
  ⟨3184383,3495860⟩,
  ⟨3184330,3495814⟩,
  ⟨3184278,3495767⟩,
  ⟨3184225,3495721⟩,
  ⟨3184173,3495674⟩,
  ⟨3184120,3495627⟩,
  ⟨3184068,3495581⟩,
  ⟨3184015,3495534⟩,
  ⟨3183963,3495488⟩,
  ⟨3183910,3495441⟩,
  ⟨3183858,3495395⟩,
  ⟨3183805,3495348⟩,
  ⟨3183753,3495302⟩,
  ⟨3183700,3495255⟩,
  ⟨3183648,3495209⟩,
  ⟨3183595,3495162⟩,
  ⟨3183543,3495115⟩,
  ⟨3183490,3495069⟩,
  ⟨3183438,3495022⟩,
  ⟨3183385,3494976⟩,
  ⟨3183333,3494929⟩,
  ⟨3183280,3494883⟩,
  ⟨3183228,3494836⟩,
  ⟨3183176,3494790⟩,
  ⟨3183123,3494743⟩,
  ⟨3183071,3494697⟩,
  ⟨3183018,3494650⟩,
  ⟨3182966,3494604⟩,
  ⟨3182913,3494557⟩,
  ⟨3182861,3494511⟩
]

theorem screenA101300Block11456_11488 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11456 screenA101300Boundary11488 screenA101300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11456 screenA101300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11488_11520 : List CellEndpoint := [
  ⟨3182809,3494465⟩,
  ⟨3182756,3494418⟩,
  ⟨3182704,3494372⟩,
  ⟨3182651,3494325⟩,
  ⟨3182599,3494279⟩,
  ⟨3182546,3494232⟩,
  ⟨3182494,3494186⟩,
  ⟨3182442,3494139⟩,
  ⟨3182389,3494093⟩,
  ⟨3182337,3494046⟩,
  ⟨3182285,3494000⟩,
  ⟨3182232,3493954⟩,
  ⟨3182180,3493907⟩,
  ⟨3182127,3493861⟩,
  ⟨3182075,3493814⟩,
  ⟨3182023,3493768⟩,
  ⟨3181970,3493721⟩,
  ⟨3181918,3493675⟩,
  ⟨3181866,3493629⟩,
  ⟨3181813,3493582⟩,
  ⟨3181761,3493536⟩,
  ⟨3181709,3493489⟩,
  ⟨3181656,3493443⟩,
  ⟨3181604,3493397⟩,
  ⟨3181551,3493350⟩,
  ⟨3181499,3493304⟩,
  ⟨3181447,3493257⟩,
  ⟨3181394,3493211⟩,
  ⟨3181342,3493165⟩,
  ⟨3181290,3493118⟩,
  ⟨3181238,3493072⟩,
  ⟨3181185,3493026⟩
]

theorem screenA101300Block11488_11520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11488 screenA101300Boundary11520 screenA101300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11488 screenA101300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11520_11552 : List CellEndpoint := [
  ⟨3181133,3492979⟩,
  ⟨3181081,3492933⟩,
  ⟨3181028,3492886⟩,
  ⟨3180976,3492840⟩,
  ⟨3180924,3492794⟩,
  ⟨3180871,3492747⟩,
  ⟨3180819,3492701⟩,
  ⟨3180767,3492655⟩,
  ⟨3180715,3492608⟩,
  ⟨3180662,3492562⟩,
  ⟨3180610,3492516⟩,
  ⟨3180558,3492469⟩,
  ⟨3180506,3492423⟩,
  ⟨3180453,3492377⟩,
  ⟨3180401,3492330⟩,
  ⟨3180349,3492284⟩,
  ⟨3180296,3492238⟩,
  ⟨3180244,3492192⟩,
  ⟨3180192,3492145⟩,
  ⟨3180140,3492099⟩,
  ⟨3180087,3492053⟩,
  ⟨3180035,3492006⟩,
  ⟨3179983,3491960⟩,
  ⟨3179931,3491914⟩,
  ⟨3179879,3491868⟩,
  ⟨3179826,3491821⟩,
  ⟨3179774,3491775⟩,
  ⟨3179722,3491729⟩,
  ⟨3179670,3491682⟩,
  ⟨3179618,3491636⟩,
  ⟨3179565,3491590⟩,
  ⟨3179513,3491544⟩
]

theorem screenA101300Block11520_11552 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11520 screenA101300Boundary11552 screenA101300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11520 screenA101300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11552_11584 : List CellEndpoint := [
  ⟨3179461,3491497⟩,
  ⟨3179409,3491451⟩,
  ⟨3179357,3491405⟩,
  ⟨3179304,3491359⟩,
  ⟨3179252,3491312⟩,
  ⟨3179200,3491266⟩,
  ⟨3179148,3491220⟩,
  ⟨3179096,3491174⟩,
  ⟨3179043,3491128⟩,
  ⟨3178991,3491081⟩,
  ⟨3178939,3491035⟩,
  ⟨3178887,3490989⟩,
  ⟨3178835,3490943⟩,
  ⟨3178783,3490896⟩,
  ⟨3178731,3490850⟩,
  ⟨3178678,3490804⟩,
  ⟨3178626,3490758⟩,
  ⟨3178574,3490712⟩,
  ⟨3178522,3490665⟩,
  ⟨3178470,3490619⟩,
  ⟨3178418,3490573⟩,
  ⟨3178366,3490527⟩,
  ⟨3178313,3490481⟩,
  ⟨3178261,3490435⟩,
  ⟨3178209,3490388⟩,
  ⟨3178157,3490342⟩,
  ⟨3178105,3490296⟩,
  ⟨3178053,3490250⟩,
  ⟨3178001,3490204⟩,
  ⟨3177949,3490158⟩,
  ⟨3177897,3490111⟩,
  ⟨3177844,3490065⟩
]

theorem screenA101300Block11552_11584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11552 screenA101300Boundary11584 screenA101300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11552 screenA101300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11584_11616 : List CellEndpoint := [
  ⟨3177792,3490019⟩,
  ⟨3177740,3489973⟩,
  ⟨3177688,3489927⟩,
  ⟨3177636,3489881⟩,
  ⟨3177584,3489835⟩,
  ⟨3177532,3489789⟩,
  ⟨3177480,3489742⟩,
  ⟨3177428,3489696⟩,
  ⟨3177376,3489650⟩,
  ⟨3177324,3489604⟩,
  ⟨3177272,3489558⟩,
  ⟨3177219,3489512⟩,
  ⟨3177167,3489466⟩,
  ⟨3177115,3489420⟩,
  ⟨3177063,3489374⟩,
  ⟨3177011,3489327⟩,
  ⟨3176959,3489281⟩,
  ⟨3176907,3489235⟩,
  ⟨3176855,3489189⟩,
  ⟨3176803,3489143⟩,
  ⟨3176751,3489097⟩,
  ⟨3176699,3489051⟩,
  ⟨3176647,3489005⟩,
  ⟨3176595,3488959⟩,
  ⟨3176543,3488913⟩,
  ⟨3176491,3488867⟩,
  ⟨3176439,3488821⟩,
  ⟨3176387,3488775⟩,
  ⟨3176335,3488729⟩,
  ⟨3176283,3488683⟩,
  ⟨3176231,3488637⟩,
  ⟨3176179,3488591⟩
]

theorem screenA101300Block11584_11616 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11584 screenA101300Boundary11616 screenA101300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11584 screenA101300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11616_11648 : List CellEndpoint := [
  ⟨3176127,3488544⟩,
  ⟨3176075,3488498⟩,
  ⟨3176023,3488452⟩,
  ⟨3175971,3488406⟩,
  ⟨3175919,3488360⟩,
  ⟨3175867,3488314⟩,
  ⟨3175815,3488268⟩,
  ⟨3175763,3488222⟩,
  ⟨3175711,3488176⟩,
  ⟨3175659,3488130⟩,
  ⟨3175607,3488084⟩,
  ⟨3175555,3488038⟩,
  ⟨3175503,3487992⟩,
  ⟨3175451,3487946⟩,
  ⟨3175399,3487900⟩,
  ⟨3175348,3487854⟩,
  ⟨3175296,3487808⟩,
  ⟨3175244,3487762⟩,
  ⟨3175192,3487717⟩,
  ⟨3175140,3487671⟩,
  ⟨3175088,3487625⟩,
  ⟨3175036,3487579⟩,
  ⟨3174984,3487533⟩,
  ⟨3174932,3487487⟩,
  ⟨3174880,3487441⟩,
  ⟨3174828,3487395⟩,
  ⟨3174776,3487349⟩,
  ⟨3174725,3487303⟩,
  ⟨3174673,3487257⟩,
  ⟨3174621,3487211⟩,
  ⟨3174569,3487165⟩,
  ⟨3174517,3487119⟩
]

theorem screenA101300Block11616_11648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11616 screenA101300Boundary11648 screenA101300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11616 screenA101300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11648_11680 : List CellEndpoint := [
  ⟨3174465,3487073⟩,
  ⟨3174413,3487027⟩,
  ⟨3174361,3486981⟩,
  ⟨3174309,3486936⟩,
  ⟨3174258,3486890⟩,
  ⟨3174206,3486844⟩,
  ⟨3174154,3486798⟩,
  ⟨3174102,3486752⟩,
  ⟨3174050,3486706⟩,
  ⟨3173998,3486660⟩,
  ⟨3173946,3486614⟩,
  ⟨3173895,3486568⟩,
  ⟨3173843,3486523⟩,
  ⟨3173791,3486477⟩,
  ⟨3173739,3486431⟩,
  ⟨3173687,3486385⟩,
  ⟨3173635,3486339⟩,
  ⟨3173584,3486293⟩,
  ⟨3173532,3486247⟩,
  ⟨3173480,3486201⟩,
  ⟨3173428,3486156⟩,
  ⟨3173376,3486110⟩,
  ⟨3173325,3486064⟩,
  ⟨3173273,3486018⟩,
  ⟨3173221,3485972⟩,
  ⟨3173169,3485926⟩,
  ⟨3173117,3485881⟩,
  ⟨3173066,3485835⟩,
  ⟨3173014,3485789⟩,
  ⟨3172962,3485743⟩,
  ⟨3172910,3485697⟩,
  ⟨3172858,3485651⟩
]

theorem screenA101300Block11648_11680 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11648 screenA101300Boundary11680 screenA101300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11648 screenA101300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11680_11712 : List CellEndpoint := [
  ⟨3172807,3485606⟩,
  ⟨3172755,3485560⟩,
  ⟨3172703,3485514⟩,
  ⟨3172651,3485468⟩,
  ⟨3172600,3485422⟩,
  ⟨3172548,3485377⟩,
  ⟨3172496,3485331⟩,
  ⟨3172444,3485285⟩,
  ⟨3172393,3485239⟩,
  ⟨3172341,3485193⟩,
  ⟨3172289,3485148⟩,
  ⟨3172237,3485102⟩,
  ⟨3172186,3485056⟩,
  ⟨3172134,3485010⟩,
  ⟨3172082,3484965⟩,
  ⟨3172030,3484919⟩,
  ⟨3171979,3484873⟩,
  ⟨3171927,3484827⟩,
  ⟨3171875,3484782⟩,
  ⟨3171824,3484736⟩,
  ⟨3171772,3484690⟩,
  ⟨3171720,3484644⟩,
  ⟨3171668,3484599⟩,
  ⟨3171617,3484553⟩,
  ⟨3171565,3484507⟩,
  ⟨3171513,3484461⟩,
  ⟨3171462,3484416⟩,
  ⟨3171410,3484370⟩,
  ⟨3171358,3484324⟩,
  ⟨3171307,3484279⟩,
  ⟨3171255,3484233⟩,
  ⟨3171203,3484187⟩
]

theorem screenA101300Block11680_11712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11680 screenA101300Boundary11712 screenA101300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11680 screenA101300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11712_11744 : List CellEndpoint := [
  ⟨3171151,3484141⟩,
  ⟨3171100,3484096⟩,
  ⟨3171048,3484050⟩,
  ⟨3170996,3484004⟩,
  ⟨3170945,3483959⟩,
  ⟨3170893,3483913⟩,
  ⟨3170841,3483867⟩,
  ⟨3170790,3483822⟩,
  ⟨3170738,3483776⟩,
  ⟨3170687,3483730⟩,
  ⟨3170635,3483685⟩,
  ⟨3170583,3483639⟩,
  ⟨3170532,3483593⟩,
  ⟨3170480,3483548⟩,
  ⟨3170428,3483502⟩,
  ⟨3170377,3483456⟩,
  ⟨3170325,3483411⟩,
  ⟨3170274,3483365⟩,
  ⟨3170222,3483319⟩,
  ⟨3170170,3483274⟩,
  ⟨3170119,3483228⟩,
  ⟨3170067,3483182⟩,
  ⟨3170015,3483137⟩,
  ⟨3169964,3483091⟩,
  ⟨3169912,3483046⟩,
  ⟨3169861,3483000⟩,
  ⟨3169809,3482954⟩,
  ⟨3169757,3482909⟩,
  ⟨3169706,3482863⟩,
  ⟨3169654,3482817⟩,
  ⟨3169603,3482772⟩,
  ⟨3169551,3482726⟩
]

theorem screenA101300Block11712_11744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11712 screenA101300Boundary11744 screenA101300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11712 screenA101300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11744_11776 : List CellEndpoint := [
  ⟨3169500,3482681⟩,
  ⟨3169448,3482635⟩,
  ⟨3169396,3482589⟩,
  ⟨3169345,3482544⟩,
  ⟨3169293,3482498⟩,
  ⟨3169242,3482453⟩,
  ⟨3169190,3482407⟩,
  ⟨3169139,3482362⟩,
  ⟨3169087,3482316⟩,
  ⟨3169036,3482270⟩,
  ⟨3168984,3482225⟩,
  ⟨3168933,3482179⟩,
  ⟨3168881,3482134⟩,
  ⟨3168830,3482088⟩,
  ⟨3168778,3482043⟩,
  ⟨3168726,3481997⟩,
  ⟨3168675,3481952⟩,
  ⟨3168623,3481906⟩,
  ⟨3168572,3481860⟩,
  ⟨3168520,3481815⟩,
  ⟨3168469,3481769⟩,
  ⟨3168417,3481724⟩,
  ⟨3168366,3481678⟩,
  ⟨3168314,3481633⟩,
  ⟨3168263,3481587⟩,
  ⟨3168212,3481542⟩,
  ⟨3168160,3481496⟩,
  ⟨3168109,3481451⟩,
  ⟨3168057,3481405⟩,
  ⟨3168006,3481360⟩,
  ⟨3167954,3481314⟩,
  ⟨3167903,3481269⟩
]

theorem screenA101300Block11744_11776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11744 screenA101300Boundary11776 screenA101300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 11744 screenA101300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows11264_11328 : List CellEndpoint := screenA101300Rows11264_11296++screenA101300Rows11296_11328
theorem screenA101300Block11264_11328 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11264 screenA101300Boundary11328 screenA101300Rows11264_11328 :=
  screenA101300Block11264_11296.append screenA101300Block11296_11328

def screenA101300Rows11328_11392 : List CellEndpoint := screenA101300Rows11328_11360++screenA101300Rows11360_11392
theorem screenA101300Block11328_11392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11328 screenA101300Boundary11392 screenA101300Rows11328_11392 :=
  screenA101300Block11328_11360.append screenA101300Block11360_11392

def screenA101300Rows11264_11392 : List CellEndpoint := screenA101300Rows11264_11328++screenA101300Rows11328_11392
theorem screenA101300Block11264_11392 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11264 screenA101300Boundary11392 screenA101300Rows11264_11392 :=
  screenA101300Block11264_11328.append screenA101300Block11328_11392

def screenA101300Rows11392_11456 : List CellEndpoint := screenA101300Rows11392_11424++screenA101300Rows11424_11456
theorem screenA101300Block11392_11456 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11392 screenA101300Boundary11456 screenA101300Rows11392_11456 :=
  screenA101300Block11392_11424.append screenA101300Block11424_11456

def screenA101300Rows11456_11520 : List CellEndpoint := screenA101300Rows11456_11488++screenA101300Rows11488_11520
theorem screenA101300Block11456_11520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11456 screenA101300Boundary11520 screenA101300Rows11456_11520 :=
  screenA101300Block11456_11488.append screenA101300Block11488_11520

def screenA101300Rows11392_11520 : List CellEndpoint := screenA101300Rows11392_11456++screenA101300Rows11456_11520
theorem screenA101300Block11392_11520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11392 screenA101300Boundary11520 screenA101300Rows11392_11520 :=
  screenA101300Block11392_11456.append screenA101300Block11456_11520

def screenA101300Rows11264_11520 : List CellEndpoint := screenA101300Rows11264_11392++screenA101300Rows11392_11520
theorem screenA101300Block11264_11520 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11264 screenA101300Boundary11520 screenA101300Rows11264_11520 :=
  screenA101300Block11264_11392.append screenA101300Block11392_11520

def screenA101300Rows11520_11584 : List CellEndpoint := screenA101300Rows11520_11552++screenA101300Rows11552_11584
theorem screenA101300Block11520_11584 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11520 screenA101300Boundary11584 screenA101300Rows11520_11584 :=
  screenA101300Block11520_11552.append screenA101300Block11552_11584

def screenA101300Rows11584_11648 : List CellEndpoint := screenA101300Rows11584_11616++screenA101300Rows11616_11648
theorem screenA101300Block11584_11648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11584 screenA101300Boundary11648 screenA101300Rows11584_11648 :=
  screenA101300Block11584_11616.append screenA101300Block11616_11648

def screenA101300Rows11520_11648 : List CellEndpoint := screenA101300Rows11520_11584++screenA101300Rows11584_11648
theorem screenA101300Block11520_11648 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11520 screenA101300Boundary11648 screenA101300Rows11520_11648 :=
  screenA101300Block11520_11584.append screenA101300Block11584_11648

def screenA101300Rows11648_11712 : List CellEndpoint := screenA101300Rows11648_11680++screenA101300Rows11680_11712
theorem screenA101300Block11648_11712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11648 screenA101300Boundary11712 screenA101300Rows11648_11712 :=
  screenA101300Block11648_11680.append screenA101300Block11680_11712

def screenA101300Rows11712_11776 : List CellEndpoint := screenA101300Rows11712_11744++screenA101300Rows11744_11776
theorem screenA101300Block11712_11776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11712 screenA101300Boundary11776 screenA101300Rows11712_11776 :=
  screenA101300Block11712_11744.append screenA101300Block11744_11776

def screenA101300Rows11648_11776 : List CellEndpoint := screenA101300Rows11648_11712++screenA101300Rows11712_11776
theorem screenA101300Block11648_11776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11648 screenA101300Boundary11776 screenA101300Rows11648_11776 :=
  screenA101300Block11648_11712.append screenA101300Block11712_11776

def screenA101300Rows11520_11776 : List CellEndpoint := screenA101300Rows11520_11648++screenA101300Rows11648_11776
theorem screenA101300Block11520_11776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11520 screenA101300Boundary11776 screenA101300Rows11520_11776 :=
  screenA101300Block11520_11648.append screenA101300Block11648_11776

def screenA101300Rows11264_11776 : List CellEndpoint := screenA101300Rows11264_11520++screenA101300Rows11520_11776
theorem screenA101300Block11264_11776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary11264 screenA101300Boundary11776 screenA101300Rows11264_11776 :=
  screenA101300Block11264_11520.append screenA101300Block11520_11776

end V8.RealModel.ScreenGrid
