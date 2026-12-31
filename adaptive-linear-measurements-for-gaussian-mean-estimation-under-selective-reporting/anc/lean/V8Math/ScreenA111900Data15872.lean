import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows15872_15904 : List CellEndpoint := [
  ⟨3012397,3346177⟩,
  ⟨3012356,3346142⟩,
  ⟨3012315,3346108⟩,
  ⟨3012274,3346073⟩,
  ⟨3012234,3346038⟩,
  ⟨3012193,3346003⟩,
  ⟨3012152,3345968⟩,
  ⟨3012111,3345933⟩,
  ⟨3012070,3345898⟩,
  ⟨3012029,3345863⟩,
  ⟨3011988,3345828⟩,
  ⟨3011947,3345793⟩,
  ⟨3011906,3345758⟩,
  ⟨3011865,3345723⟩,
  ⟨3011824,3345688⟩,
  ⟨3011783,3345654⟩,
  ⟨3011742,3345619⟩,
  ⟨3011701,3345584⟩,
  ⟨3011660,3345549⟩,
  ⟨3011619,3345514⟩,
  ⟨3011578,3345479⟩,
  ⟨3011538,3345444⟩,
  ⟨3011497,3345409⟩,
  ⟨3011456,3345374⟩,
  ⟨3011415,3345339⟩,
  ⟨3011374,3345305⟩,
  ⟨3011333,3345270⟩,
  ⟨3011292,3345235⟩,
  ⟨3011251,3345200⟩,
  ⟨3011210,3345165⟩,
  ⟨3011169,3345130⟩,
  ⟨3011128,3345095⟩
]

theorem screenA111900Block15872_15904 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15872 screenA111900Boundary15904 screenA111900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15872 screenA111900Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15904_15936 : List CellEndpoint := [
  ⟨3011087,3345060⟩,
  ⟨3011046,3345025⟩,
  ⟨3011006,3344991⟩,
  ⟨3010965,3344956⟩,
  ⟨3010924,3344921⟩,
  ⟨3010883,3344886⟩,
  ⟨3010842,3344851⟩,
  ⟨3010801,3344816⟩,
  ⟨3010760,3344781⟩,
  ⟨3010719,3344747⟩,
  ⟨3010678,3344712⟩,
  ⟨3010637,3344677⟩,
  ⟨3010597,3344642⟩,
  ⟨3010556,3344607⟩,
  ⟨3010515,3344572⟩,
  ⟨3010474,3344537⟩,
  ⟨3010433,3344503⟩,
  ⟨3010392,3344468⟩,
  ⟨3010351,3344433⟩,
  ⟨3010310,3344398⟩,
  ⟨3010269,3344363⟩,
  ⟨3010229,3344328⟩,
  ⟨3010188,3344294⟩,
  ⟨3010147,3344259⟩,
  ⟨3010106,3344224⟩,
  ⟨3010065,3344189⟩,
  ⟨3010024,3344154⟩,
  ⟨3009983,3344119⟩,
  ⟨3009942,3344085⟩,
  ⟨3009902,3344050⟩,
  ⟨3009861,3344015⟩,
  ⟨3009820,3343980⟩
]

theorem screenA111900Block15904_15936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15904 screenA111900Boundary15936 screenA111900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15904 screenA111900Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15936_15968 : List CellEndpoint := [
  ⟨3009779,3343945⟩,
  ⟨3009738,3343910⟩,
  ⟨3009697,3343876⟩,
  ⟨3009656,3343841⟩,
  ⟨3009616,3343806⟩,
  ⟨3009575,3343771⟩,
  ⟨3009534,3343736⟩,
  ⟨3009493,3343702⟩,
  ⟨3009452,3343667⟩,
  ⟨3009411,3343632⟩,
  ⟨3009371,3343597⟩,
  ⟨3009330,3343562⟩,
  ⟨3009289,3343528⟩,
  ⟨3009248,3343493⟩,
  ⟨3009207,3343458⟩,
  ⟨3009166,3343423⟩,
  ⟨3009126,3343388⟩,
  ⟨3009085,3343354⟩,
  ⟨3009044,3343319⟩,
  ⟨3009003,3343284⟩,
  ⟨3008962,3343249⟩,
  ⟨3008921,3343214⟩,
  ⟨3008881,3343180⟩,
  ⟨3008840,3343145⟩,
  ⟨3008799,3343110⟩,
  ⟨3008758,3343075⟩,
  ⟨3008717,3343041⟩,
  ⟨3008677,3343006⟩,
  ⟨3008636,3342971⟩,
  ⟨3008595,3342936⟩,
  ⟨3008554,3342902⟩,
  ⟨3008513,3342867⟩
]

theorem screenA111900Block15936_15968 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15936 screenA111900Boundary15968 screenA111900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15936 screenA111900Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15968_16000 : List CellEndpoint := [
  ⟨3008473,3342832⟩,
  ⟨3008432,3342797⟩,
  ⟨3008391,3342762⟩,
  ⟨3008350,3342728⟩,
  ⟨3008309,3342693⟩,
  ⟨3008269,3342658⟩,
  ⟨3008228,3342623⟩,
  ⟨3008187,3342589⟩,
  ⟨3008146,3342554⟩,
  ⟨3008105,3342519⟩,
  ⟨3008065,3342485⟩,
  ⟨3008024,3342450⟩,
  ⟨3007983,3342415⟩,
  ⟨3007942,3342380⟩,
  ⟨3007902,3342346⟩,
  ⟨3007861,3342311⟩,
  ⟨3007820,3342276⟩,
  ⟨3007779,3342241⟩,
  ⟨3007738,3342207⟩,
  ⟨3007698,3342172⟩,
  ⟨3007657,3342137⟩,
  ⟨3007616,3342102⟩,
  ⟨3007575,3342068⟩,
  ⟨3007535,3342033⟩,
  ⟨3007494,3341998⟩,
  ⟨3007453,3341964⟩,
  ⟨3007412,3341929⟩,
  ⟨3007372,3341894⟩,
  ⟨3007331,3341860⟩,
  ⟨3007290,3341825⟩,
  ⟨3007249,3341790⟩,
  ⟨3007209,3341755⟩
]

theorem screenA111900Block15968_16000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15968 screenA111900Boundary16000 screenA111900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 15968 screenA111900Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16000_16032 : List CellEndpoint := [
  ⟨3007168,3341721⟩,
  ⟨3007127,3341686⟩,
  ⟨3007086,3341651⟩,
  ⟨3007046,3341617⟩,
  ⟨3007005,3341582⟩,
  ⟨3006964,3341547⟩,
  ⟨3006924,3341513⟩,
  ⟨3006883,3341478⟩,
  ⟨3006842,3341443⟩,
  ⟨3006801,3341408⟩,
  ⟨3006761,3341374⟩,
  ⟨3006720,3341339⟩,
  ⟨3006679,3341304⟩,
  ⟨3006638,3341270⟩,
  ⟨3006598,3341235⟩,
  ⟨3006557,3341200⟩,
  ⟨3006516,3341166⟩,
  ⟨3006476,3341131⟩,
  ⟨3006435,3341096⟩,
  ⟨3006394,3341062⟩,
  ⟨3006354,3341027⟩,
  ⟨3006313,3340992⟩,
  ⟨3006272,3340958⟩,
  ⟨3006231,3340923⟩,
  ⟨3006191,3340888⟩,
  ⟨3006150,3340854⟩,
  ⟨3006109,3340819⟩,
  ⟨3006069,3340785⟩,
  ⟨3006028,3340750⟩,
  ⟨3005987,3340715⟩,
  ⟨3005947,3340681⟩,
  ⟨3005906,3340646⟩
]

theorem screenA111900Block16000_16032 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16000 screenA111900Boundary16032 screenA111900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16000 screenA111900Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16032_16064 : List CellEndpoint := [
  ⟨3005865,3340611⟩,
  ⟨3005825,3340577⟩,
  ⟨3005784,3340542⟩,
  ⟨3005743,3340507⟩,
  ⟨3005703,3340473⟩,
  ⟨3005662,3340438⟩,
  ⟨3005621,3340403⟩,
  ⟨3005580,3340369⟩,
  ⟨3005540,3340334⟩,
  ⟨3005499,3340300⟩,
  ⟨3005458,3340265⟩,
  ⟨3005418,3340230⟩,
  ⟨3005377,3340196⟩,
  ⟨3005336,3340161⟩,
  ⟨3005296,3340127⟩,
  ⟨3005255,3340092⟩,
  ⟨3005214,3340057⟩,
  ⟨3005174,3340023⟩,
  ⟨3005133,3339988⟩,
  ⟨3005093,3339953⟩,
  ⟨3005052,3339919⟩,
  ⟨3005011,3339884⟩,
  ⟨3004971,3339850⟩,
  ⟨3004930,3339815⟩,
  ⟨3004889,3339780⟩,
  ⟨3004849,3339746⟩,
  ⟨3004808,3339711⟩,
  ⟨3004767,3339677⟩,
  ⟨3004727,3339642⟩,
  ⟨3004686,3339608⟩,
  ⟨3004645,3339573⟩,
  ⟨3004605,3339538⟩
]

theorem screenA111900Block16032_16064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16032 screenA111900Boundary16064 screenA111900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16032 screenA111900Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16064_16096 : List CellEndpoint := [
  ⟨3004564,3339504⟩,
  ⟨3004524,3339469⟩,
  ⟨3004483,3339435⟩,
  ⟨3004442,3339400⟩,
  ⟨3004402,3339365⟩,
  ⟨3004361,3339331⟩,
  ⟨3004320,3339296⟩,
  ⟨3004280,3339262⟩,
  ⟨3004239,3339227⟩,
  ⟨3004199,3339193⟩,
  ⟨3004158,3339158⟩,
  ⟨3004117,3339123⟩,
  ⟨3004077,3339089⟩,
  ⟨3004036,3339054⟩,
  ⟨3003995,3339020⟩,
  ⟨3003955,3338985⟩,
  ⟨3003914,3338951⟩,
  ⟨3003874,3338916⟩,
  ⟨3003833,3338882⟩,
  ⟨3003792,3338847⟩,
  ⟨3003752,3338813⟩,
  ⟨3003711,3338778⟩,
  ⟨3003671,3338743⟩,
  ⟨3003630,3338709⟩,
  ⟨3003589,3338674⟩,
  ⟨3003549,3338640⟩,
  ⟨3003508,3338605⟩,
  ⟨3003468,3338571⟩,
  ⟨3003427,3338536⟩,
  ⟨3003387,3338502⟩,
  ⟨3003346,3338467⟩,
  ⟨3003305,3338433⟩
]

theorem screenA111900Block16064_16096 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16064 screenA111900Boundary16096 screenA111900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16064 screenA111900Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16096_16128 : List CellEndpoint := [
  ⟨3003265,3338398⟩,
  ⟨3003224,3338364⟩,
  ⟨3003184,3338329⟩,
  ⟨3003143,3338295⟩,
  ⟨3003103,3338260⟩,
  ⟨3003062,3338226⟩,
  ⟨3003021,3338191⟩,
  ⟨3002981,3338157⟩,
  ⟨3002940,3338122⟩,
  ⟨3002900,3338087⟩,
  ⟨3002859,3338053⟩,
  ⟨3002819,3338018⟩,
  ⟨3002778,3337984⟩,
  ⟨3002738,3337949⟩,
  ⟨3002697,3337915⟩,
  ⟨3002656,3337880⟩,
  ⟨3002616,3337846⟩,
  ⟨3002575,3337812⟩,
  ⟨3002535,3337777⟩,
  ⟨3002494,3337743⟩,
  ⟨3002454,3337708⟩,
  ⟨3002413,3337674⟩,
  ⟨3002373,3337639⟩,
  ⟨3002332,3337605⟩,
  ⟨3002292,3337570⟩,
  ⟨3002251,3337536⟩,
  ⟨3002211,3337501⟩,
  ⟨3002170,3337467⟩,
  ⟨3002129,3337432⟩,
  ⟨3002089,3337398⟩,
  ⟨3002048,3337363⟩,
  ⟨3002008,3337329⟩
]

theorem screenA111900Block16096_16128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16096 screenA111900Boundary16128 screenA111900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16096 screenA111900Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16128_16160 : List CellEndpoint := [
  ⟨3001967,3337294⟩,
  ⟨3001927,3337260⟩,
  ⟨3001886,3337225⟩,
  ⟨3001846,3337191⟩,
  ⟨3001805,3337157⟩,
  ⟨3001765,3337122⟩,
  ⟨3001724,3337088⟩,
  ⟨3001684,3337053⟩,
  ⟨3001643,3337019⟩,
  ⟨3001603,3336984⟩,
  ⟨3001562,3336950⟩,
  ⟨3001522,3336915⟩,
  ⟨3001481,3336881⟩,
  ⟨3001441,3336846⟩,
  ⟨3001400,3336812⟩,
  ⟨3001360,3336778⟩,
  ⟨3001319,3336743⟩,
  ⟨3001279,3336709⟩,
  ⟨3001238,3336674⟩,
  ⟨3001198,3336640⟩,
  ⟨3001157,3336605⟩,
  ⟨3001117,3336571⟩,
  ⟨3001076,3336537⟩,
  ⟨3001036,3336502⟩,
  ⟨3000995,3336468⟩,
  ⟨3000955,3336433⟩,
  ⟨3000915,3336399⟩,
  ⟨3000874,3336365⟩,
  ⟨3000834,3336330⟩,
  ⟨3000793,3336296⟩,
  ⟨3000753,3336261⟩,
  ⟨3000712,3336227⟩
]

theorem screenA111900Block16128_16160 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16128 screenA111900Boundary16160 screenA111900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16128 screenA111900Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16160_16192 : List CellEndpoint := [
  ⟨3000672,3336192⟩,
  ⟨3000631,3336158⟩,
  ⟨3000591,3336124⟩,
  ⟨3000550,3336089⟩,
  ⟨3000510,3336055⟩,
  ⟨3000469,3336020⟩,
  ⟨3000429,3335986⟩,
  ⟨3000388,3335952⟩,
  ⟨3000348,3335917⟩,
  ⟨3000308,3335883⟩,
  ⟨3000267,3335849⟩,
  ⟨3000227,3335814⟩,
  ⟨3000186,3335780⟩,
  ⟨3000146,3335745⟩,
  ⟨3000105,3335711⟩,
  ⟨3000065,3335677⟩,
  ⟨3000025,3335642⟩,
  ⟨2999984,3335608⟩,
  ⟨2999944,3335573⟩,
  ⟨2999903,3335539⟩,
  ⟨2999863,3335505⟩,
  ⟨2999822,3335470⟩,
  ⟨2999782,3335436⟩,
  ⟨2999742,3335402⟩,
  ⟨2999701,3335367⟩,
  ⟨2999661,3335333⟩,
  ⟨2999620,3335299⟩,
  ⟨2999580,3335264⟩,
  ⟨2999539,3335230⟩,
  ⟨2999499,3335195⟩,
  ⟨2999459,3335161⟩,
  ⟨2999418,3335127⟩
]

theorem screenA111900Block16160_16192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16160 screenA111900Boundary16192 screenA111900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16160 screenA111900Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16192_16224 : List CellEndpoint := [
  ⟨2999378,3335092⟩,
  ⟨2999337,3335058⟩,
  ⟨2999297,3335024⟩,
  ⟨2999257,3334989⟩,
  ⟨2999216,3334955⟩,
  ⟨2999176,3334921⟩,
  ⟨2999135,3334886⟩,
  ⟨2999095,3334852⟩,
  ⟨2999055,3334818⟩,
  ⟨2999014,3334783⟩,
  ⟨2998974,3334749⟩,
  ⟨2998933,3334715⟩,
  ⟨2998893,3334680⟩,
  ⟨2998853,3334646⟩,
  ⟨2998812,3334612⟩,
  ⟨2998772,3334577⟩,
  ⟨2998732,3334543⟩,
  ⟨2998691,3334509⟩,
  ⟨2998651,3334474⟩,
  ⟨2998610,3334440⟩,
  ⟨2998570,3334406⟩,
  ⟨2998530,3334372⟩,
  ⟨2998489,3334337⟩,
  ⟨2998449,3334303⟩,
  ⟨2998409,3334269⟩,
  ⟨2998368,3334234⟩,
  ⟨2998328,3334200⟩,
  ⟨2998287,3334166⟩,
  ⟨2998247,3334131⟩,
  ⟨2998207,3334097⟩,
  ⟨2998166,3334063⟩,
  ⟨2998126,3334029⟩
]

theorem screenA111900Block16192_16224 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16192 screenA111900Boundary16224 screenA111900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16192 screenA111900Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16224_16256 : List CellEndpoint := [
  ⟨2998086,3333994⟩,
  ⟨2998045,3333960⟩,
  ⟨2998005,3333926⟩,
  ⟨2997965,3333891⟩,
  ⟨2997924,3333857⟩,
  ⟨2997884,3333823⟩,
  ⟨2997844,3333789⟩,
  ⟨2997803,3333754⟩,
  ⟨2997763,3333720⟩,
  ⟨2997723,3333686⟩,
  ⟨2997682,3333651⟩,
  ⟨2997642,3333617⟩,
  ⟨2997602,3333583⟩,
  ⟨2997561,3333549⟩,
  ⟨2997521,3333514⟩,
  ⟨2997481,3333480⟩,
  ⟨2997440,3333446⟩,
  ⟨2997400,3333412⟩,
  ⟨2997360,3333377⟩,
  ⟨2997319,3333343⟩,
  ⟨2997279,3333309⟩,
  ⟨2997239,3333275⟩,
  ⟨2997198,3333240⟩,
  ⟨2997158,3333206⟩,
  ⟨2997118,3333172⟩,
  ⟨2997077,3333138⟩,
  ⟨2997037,3333103⟩,
  ⟨2996997,3333069⟩,
  ⟨2996956,3333035⟩,
  ⟨2996916,3333001⟩,
  ⟨2996876,3332966⟩,
  ⟨2996836,3332932⟩
]

theorem screenA111900Block16224_16256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16224 screenA111900Boundary16256 screenA111900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16224 screenA111900Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16256_16288 : List CellEndpoint := [
  ⟨2996795,3332898⟩,
  ⟨2996755,3332864⟩,
  ⟨2996715,3332830⟩,
  ⟨2996674,3332795⟩,
  ⟨2996634,3332761⟩,
  ⟨2996594,3332727⟩,
  ⟨2996553,3332693⟩,
  ⟨2996513,3332658⟩,
  ⟨2996473,3332624⟩,
  ⟨2996433,3332590⟩,
  ⟨2996392,3332556⟩,
  ⟨2996352,3332522⟩,
  ⟨2996312,3332487⟩,
  ⟨2996271,3332453⟩,
  ⟨2996231,3332419⟩,
  ⟨2996191,3332385⟩,
  ⟨2996151,3332350⟩,
  ⟨2996110,3332316⟩,
  ⟨2996070,3332282⟩,
  ⟨2996030,3332248⟩,
  ⟨2995990,3332214⟩,
  ⟨2995949,3332180⟩,
  ⟨2995909,3332145⟩,
  ⟨2995869,3332111⟩,
  ⟨2995829,3332077⟩,
  ⟨2995788,3332043⟩,
  ⟨2995748,3332009⟩,
  ⟨2995708,3331974⟩,
  ⟨2995667,3331940⟩,
  ⟨2995627,3331906⟩,
  ⟨2995587,3331872⟩,
  ⟨2995547,3331838⟩
]

theorem screenA111900Block16256_16288 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16256 screenA111900Boundary16288 screenA111900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16256 screenA111900Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16288_16320 : List CellEndpoint := [
  ⟨2995506,3331803⟩,
  ⟨2995466,3331769⟩,
  ⟨2995426,3331735⟩,
  ⟨2995386,3331701⟩,
  ⟨2995346,3331667⟩,
  ⟨2995305,3331633⟩,
  ⟨2995265,3331598⟩,
  ⟨2995225,3331564⟩,
  ⟨2995185,3331530⟩,
  ⟨2995144,3331496⟩,
  ⟨2995104,3331462⟩,
  ⟨2995064,3331428⟩,
  ⟨2995024,3331394⟩,
  ⟨2994983,3331359⟩,
  ⟨2994943,3331325⟩,
  ⟨2994903,3331291⟩,
  ⟨2994863,3331257⟩,
  ⟨2994823,3331223⟩,
  ⟨2994782,3331189⟩,
  ⟨2994742,3331155⟩,
  ⟨2994702,3331120⟩,
  ⟨2994662,3331086⟩,
  ⟨2994622,3331052⟩,
  ⟨2994581,3331018⟩,
  ⟨2994541,3330984⟩,
  ⟨2994501,3330950⟩,
  ⟨2994461,3330916⟩,
  ⟨2994420,3330881⟩,
  ⟨2994380,3330847⟩,
  ⟨2994340,3330813⟩,
  ⟨2994300,3330779⟩,
  ⟨2994260,3330745⟩
]

theorem screenA111900Block16288_16320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16288 screenA111900Boundary16320 screenA111900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16288 screenA111900Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16320_16352 : List CellEndpoint := [
  ⟨2994220,3330711⟩,
  ⟨2994179,3330677⟩,
  ⟨2994139,3330643⟩,
  ⟨2994099,3330609⟩,
  ⟨2994059,3330574⟩,
  ⟨2994019,3330540⟩,
  ⟨2993978,3330506⟩,
  ⟨2993938,3330472⟩,
  ⟨2993898,3330438⟩,
  ⟨2993858,3330404⟩,
  ⟨2993818,3330370⟩,
  ⟨2993778,3330336⟩,
  ⟨2993737,3330302⟩,
  ⟨2993697,3330267⟩,
  ⟨2993657,3330233⟩,
  ⟨2993617,3330199⟩,
  ⟨2993577,3330165⟩,
  ⟨2993537,3330131⟩,
  ⟨2993496,3330097⟩,
  ⟨2993456,3330063⟩,
  ⟨2993416,3330029⟩,
  ⟨2993376,3329995⟩,
  ⟨2993336,3329961⟩,
  ⟨2993296,3329927⟩,
  ⟨2993256,3329893⟩,
  ⟨2993215,3329858⟩,
  ⟨2993175,3329824⟩,
  ⟨2993135,3329790⟩,
  ⟨2993095,3329756⟩,
  ⟨2993055,3329722⟩,
  ⟨2993015,3329688⟩,
  ⟨2992975,3329654⟩
]

theorem screenA111900Block16320_16352 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16320 screenA111900Boundary16352 screenA111900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16320 screenA111900Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows16352_16384 : List CellEndpoint := [
  ⟨2992934,3329620⟩,
  ⟨2992894,3329586⟩,
  ⟨2992854,3329552⟩,
  ⟨2992814,3329518⟩,
  ⟨2992774,3329484⟩,
  ⟨2992734,3329450⟩,
  ⟨2992694,3329416⟩,
  ⟨2992654,3329382⟩,
  ⟨2992613,3329348⟩,
  ⟨2992573,3329314⟩,
  ⟨2992533,3329280⟩,
  ⟨2992493,3329245⟩,
  ⟨2992453,3329211⟩,
  ⟨2992413,3329177⟩,
  ⟨2992373,3329143⟩,
  ⟨2992333,3329109⟩,
  ⟨2992293,3329075⟩,
  ⟨2992252,3329041⟩,
  ⟨2992212,3329007⟩,
  ⟨2992172,3328973⟩,
  ⟨2992132,3328939⟩,
  ⟨2992092,3328905⟩,
  ⟨2992052,3328871⟩,
  ⟨2992012,3328837⟩,
  ⟨2991972,3328803⟩,
  ⟨2991932,3328769⟩,
  ⟨2991892,3328735⟩,
  ⟨2991851,3328701⟩,
  ⟨2991811,3328667⟩,
  ⟨2991771,3328633⟩,
  ⟨2991731,3328599⟩,
  ⟨2991691,3328565⟩
]

theorem screenA111900Block16352_16384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16352 screenA111900Boundary16384 screenA111900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 16352 screenA111900Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows15872_15936 : List CellEndpoint := screenA111900Rows15872_15904++screenA111900Rows15904_15936
theorem screenA111900Block15872_15936 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15872 screenA111900Boundary15936 screenA111900Rows15872_15936 :=
  screenA111900Block15872_15904.append screenA111900Block15904_15936

def screenA111900Rows15936_16000 : List CellEndpoint := screenA111900Rows15936_15968++screenA111900Rows15968_16000
theorem screenA111900Block15936_16000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15936 screenA111900Boundary16000 screenA111900Rows15936_16000 :=
  screenA111900Block15936_15968.append screenA111900Block15968_16000

def screenA111900Rows15872_16000 : List CellEndpoint := screenA111900Rows15872_15936++screenA111900Rows15936_16000
theorem screenA111900Block15872_16000 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15872 screenA111900Boundary16000 screenA111900Rows15872_16000 :=
  screenA111900Block15872_15936.append screenA111900Block15936_16000

def screenA111900Rows16000_16064 : List CellEndpoint := screenA111900Rows16000_16032++screenA111900Rows16032_16064
theorem screenA111900Block16000_16064 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16000 screenA111900Boundary16064 screenA111900Rows16000_16064 :=
  screenA111900Block16000_16032.append screenA111900Block16032_16064

def screenA111900Rows16064_16128 : List CellEndpoint := screenA111900Rows16064_16096++screenA111900Rows16096_16128
theorem screenA111900Block16064_16128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16064 screenA111900Boundary16128 screenA111900Rows16064_16128 :=
  screenA111900Block16064_16096.append screenA111900Block16096_16128

def screenA111900Rows16000_16128 : List CellEndpoint := screenA111900Rows16000_16064++screenA111900Rows16064_16128
theorem screenA111900Block16000_16128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16000 screenA111900Boundary16128 screenA111900Rows16000_16128 :=
  screenA111900Block16000_16064.append screenA111900Block16064_16128

def screenA111900Rows15872_16128 : List CellEndpoint := screenA111900Rows15872_16000++screenA111900Rows16000_16128
theorem screenA111900Block15872_16128 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15872 screenA111900Boundary16128 screenA111900Rows15872_16128 :=
  screenA111900Block15872_16000.append screenA111900Block16000_16128

def screenA111900Rows16128_16192 : List CellEndpoint := screenA111900Rows16128_16160++screenA111900Rows16160_16192
theorem screenA111900Block16128_16192 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16128 screenA111900Boundary16192 screenA111900Rows16128_16192 :=
  screenA111900Block16128_16160.append screenA111900Block16160_16192

def screenA111900Rows16192_16256 : List CellEndpoint := screenA111900Rows16192_16224++screenA111900Rows16224_16256
theorem screenA111900Block16192_16256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16192 screenA111900Boundary16256 screenA111900Rows16192_16256 :=
  screenA111900Block16192_16224.append screenA111900Block16224_16256

def screenA111900Rows16128_16256 : List CellEndpoint := screenA111900Rows16128_16192++screenA111900Rows16192_16256
theorem screenA111900Block16128_16256 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16128 screenA111900Boundary16256 screenA111900Rows16128_16256 :=
  screenA111900Block16128_16192.append screenA111900Block16192_16256

def screenA111900Rows16256_16320 : List CellEndpoint := screenA111900Rows16256_16288++screenA111900Rows16288_16320
theorem screenA111900Block16256_16320 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16256 screenA111900Boundary16320 screenA111900Rows16256_16320 :=
  screenA111900Block16256_16288.append screenA111900Block16288_16320

def screenA111900Rows16320_16384 : List CellEndpoint := screenA111900Rows16320_16352++screenA111900Rows16352_16384
theorem screenA111900Block16320_16384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16320 screenA111900Boundary16384 screenA111900Rows16320_16384 :=
  screenA111900Block16320_16352.append screenA111900Block16352_16384

def screenA111900Rows16256_16384 : List CellEndpoint := screenA111900Rows16256_16320++screenA111900Rows16320_16384
theorem screenA111900Block16256_16384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16256 screenA111900Boundary16384 screenA111900Rows16256_16384 :=
  screenA111900Block16256_16320.append screenA111900Block16320_16384

def screenA111900Rows16128_16384 : List CellEndpoint := screenA111900Rows16128_16256++screenA111900Rows16256_16384
theorem screenA111900Block16128_16384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary16128 screenA111900Boundary16384 screenA111900Rows16128_16384 :=
  screenA111900Block16128_16256.append screenA111900Block16256_16384

def screenA111900Rows15872_16384 : List CellEndpoint := screenA111900Rows15872_16128++screenA111900Rows16128_16384
theorem screenA111900Block15872_16384 : GridCertificateBlock screenA111900Parameters screenA111900Boundary15872 screenA111900Boundary16384 screenA111900Rows15872_16384 :=
  screenA111900Block15872_16128.append screenA111900Block16128_16384

end V8.RealModel.ScreenGrid
