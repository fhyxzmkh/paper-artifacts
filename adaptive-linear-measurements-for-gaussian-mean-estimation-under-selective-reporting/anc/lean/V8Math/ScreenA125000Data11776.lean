import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows11776_11808 : List CellEndpoint := [
  ⟨3233481,3541247⟩,
  ⟨3233431,3541202⟩,
  ⟨3233380,3541157⟩,
  ⟨3233330,3541112⟩,
  ⟨3233279,3541067⟩,
  ⟨3233229,3541023⟩,
  ⟨3233178,3540978⟩,
  ⟨3233128,3540933⟩,
  ⟨3233078,3540888⟩,
  ⟨3233027,3540843⟩,
  ⟨3232977,3540799⟩,
  ⟨3232926,3540754⟩,
  ⟨3232876,3540709⟩,
  ⟨3232826,3540664⟩,
  ⟨3232775,3540620⟩,
  ⟨3232725,3540575⟩,
  ⟨3232675,3540530⟩,
  ⟨3232624,3540485⟩,
  ⟨3232574,3540441⟩,
  ⟨3232523,3540396⟩,
  ⟨3232473,3540351⟩,
  ⟨3232423,3540306⟩,
  ⟨3232372,3540262⟩,
  ⟨3232322,3540217⟩,
  ⟨3232272,3540172⟩,
  ⟨3232221,3540127⟩,
  ⟨3232171,3540083⟩,
  ⟨3232121,3540038⟩,
  ⟨3232070,3539993⟩,
  ⟨3232020,3539948⟩,
  ⟨3231970,3539904⟩,
  ⟨3231919,3539859⟩
]

theorem screenA125000Block11776_11808 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11776 screenA125000Boundary11808 screenA125000Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11776 screenA125000Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11808_11840 : List CellEndpoint := [
  ⟨3231869,3539814⟩,
  ⟨3231819,3539770⟩,
  ⟨3231768,3539725⟩,
  ⟨3231718,3539680⟩,
  ⟨3231668,3539636⟩,
  ⟨3231617,3539591⟩,
  ⟨3231567,3539546⟩,
  ⟨3231517,3539502⟩,
  ⟨3231467,3539457⟩,
  ⟨3231416,3539412⟩,
  ⟨3231366,3539367⟩,
  ⟨3231316,3539323⟩,
  ⟨3231265,3539278⟩,
  ⟨3231215,3539233⟩,
  ⟨3231165,3539189⟩,
  ⟨3231115,3539144⟩,
  ⟨3231064,3539100⟩,
  ⟨3231014,3539055⟩,
  ⟨3230964,3539010⟩,
  ⟨3230913,3538966⟩,
  ⟨3230863,3538921⟩,
  ⟨3230813,3538876⟩,
  ⟨3230763,3538832⟩,
  ⟨3230712,3538787⟩,
  ⟨3230662,3538742⟩,
  ⟨3230612,3538698⟩,
  ⟨3230562,3538653⟩,
  ⟨3230512,3538609⟩,
  ⟨3230461,3538564⟩,
  ⟨3230411,3538519⟩,
  ⟨3230361,3538475⟩,
  ⟨3230311,3538430⟩
]

theorem screenA125000Block11808_11840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11808 screenA125000Boundary11840 screenA125000Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11808 screenA125000Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11840_11872 : List CellEndpoint := [
  ⟨3230260,3538386⟩,
  ⟨3230210,3538341⟩,
  ⟨3230160,3538296⟩,
  ⟨3230110,3538252⟩,
  ⟨3230060,3538207⟩,
  ⟨3230009,3538163⟩,
  ⟨3229959,3538118⟩,
  ⟨3229909,3538073⟩,
  ⟨3229859,3538029⟩,
  ⟨3229809,3537984⟩,
  ⟨3229758,3537940⟩,
  ⟨3229708,3537895⟩,
  ⟨3229658,3537851⟩,
  ⟨3229608,3537806⟩,
  ⟨3229558,3537761⟩,
  ⟨3229508,3537717⟩,
  ⟨3229457,3537672⟩,
  ⟨3229407,3537628⟩,
  ⟨3229357,3537583⟩,
  ⟨3229307,3537539⟩,
  ⟨3229257,3537494⟩,
  ⟨3229207,3537450⟩,
  ⟨3229156,3537405⟩,
  ⟨3229106,3537361⟩,
  ⟨3229056,3537316⟩,
  ⟨3229006,3537272⟩,
  ⟨3228956,3537227⟩,
  ⟨3228906,3537183⟩,
  ⟨3228856,3537138⟩,
  ⟨3228806,3537094⟩,
  ⟨3228755,3537049⟩,
  ⟨3228705,3537005⟩
]

theorem screenA125000Block11840_11872 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11840 screenA125000Boundary11872 screenA125000Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11840 screenA125000Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11872_11904 : List CellEndpoint := [
  ⟨3228655,3536960⟩,
  ⟨3228605,3536916⟩,
  ⟨3228555,3536871⟩,
  ⟨3228505,3536827⟩,
  ⟨3228455,3536782⟩,
  ⟨3228405,3536738⟩,
  ⟨3228355,3536693⟩,
  ⟨3228304,3536649⟩,
  ⟨3228254,3536604⟩,
  ⟨3228204,3536560⟩,
  ⟨3228154,3536515⟩,
  ⟨3228104,3536471⟩,
  ⟨3228054,3536426⟩,
  ⟨3228004,3536382⟩,
  ⟨3227954,3536337⟩,
  ⟨3227904,3536293⟩,
  ⟨3227854,3536249⟩,
  ⟨3227804,3536204⟩,
  ⟨3227754,3536160⟩,
  ⟨3227703,3536115⟩,
  ⟨3227653,3536071⟩,
  ⟨3227603,3536026⟩,
  ⟨3227553,3535982⟩,
  ⟨3227503,3535938⟩,
  ⟨3227453,3535893⟩,
  ⟨3227403,3535849⟩,
  ⟨3227353,3535804⟩,
  ⟨3227303,3535760⟩,
  ⟨3227253,3535716⟩,
  ⟨3227203,3535671⟩,
  ⟨3227153,3535627⟩,
  ⟨3227103,3535582⟩
]

theorem screenA125000Block11872_11904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11872 screenA125000Boundary11904 screenA125000Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11872 screenA125000Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11904_11936 : List CellEndpoint := [
  ⟨3227053,3535538⟩,
  ⟨3227003,3535494⟩,
  ⟨3226953,3535449⟩,
  ⟨3226903,3535405⟩,
  ⟨3226853,3535360⟩,
  ⟨3226803,3535316⟩,
  ⟨3226753,3535272⟩,
  ⟨3226703,3535227⟩,
  ⟨3226653,3535183⟩,
  ⟨3226603,3535139⟩,
  ⟨3226553,3535094⟩,
  ⟨3226503,3535050⟩,
  ⟨3226453,3535006⟩,
  ⟨3226403,3534961⟩,
  ⟨3226353,3534917⟩,
  ⟨3226303,3534872⟩,
  ⟨3226253,3534828⟩,
  ⟨3226203,3534784⟩,
  ⟨3226153,3534739⟩,
  ⟨3226103,3534695⟩,
  ⟨3226053,3534651⟩,
  ⟨3226003,3534606⟩,
  ⟨3225953,3534562⟩,
  ⟨3225903,3534518⟩,
  ⟨3225853,3534474⟩,
  ⟨3225803,3534429⟩,
  ⟨3225754,3534385⟩,
  ⟨3225704,3534341⟩,
  ⟨3225654,3534296⟩,
  ⟨3225604,3534252⟩,
  ⟨3225554,3534208⟩,
  ⟨3225504,3534163⟩
]

theorem screenA125000Block11904_11936 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11904 screenA125000Boundary11936 screenA125000Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11904 screenA125000Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11936_11968 : List CellEndpoint := [
  ⟨3225454,3534119⟩,
  ⟨3225404,3534075⟩,
  ⟨3225354,3534031⟩,
  ⟨3225304,3533986⟩,
  ⟨3225254,3533942⟩,
  ⟨3225204,3533898⟩,
  ⟨3225155,3533853⟩,
  ⟨3225105,3533809⟩,
  ⟨3225055,3533765⟩,
  ⟨3225005,3533721⟩,
  ⟨3224955,3533676⟩,
  ⟨3224905,3533632⟩,
  ⟨3224855,3533588⟩,
  ⟨3224805,3533544⟩,
  ⟨3224755,3533499⟩,
  ⟨3224706,3533455⟩,
  ⟨3224656,3533411⟩,
  ⟨3224606,3533367⟩,
  ⟨3224556,3533323⟩,
  ⟨3224506,3533278⟩,
  ⟨3224456,3533234⟩,
  ⟨3224406,3533190⟩,
  ⟨3224357,3533146⟩,
  ⟨3224307,3533101⟩,
  ⟨3224257,3533057⟩,
  ⟨3224207,3533013⟩,
  ⟨3224157,3532969⟩,
  ⟨3224107,3532925⟩,
  ⟨3224058,3532880⟩,
  ⟨3224008,3532836⟩,
  ⟨3223958,3532792⟩,
  ⟨3223908,3532748⟩
]

theorem screenA125000Block11936_11968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11936 screenA125000Boundary11968 screenA125000Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11936 screenA125000Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11968_12000 : List CellEndpoint := [
  ⟨3223858,3532704⟩,
  ⟨3223808,3532659⟩,
  ⟨3223759,3532615⟩,
  ⟨3223709,3532571⟩,
  ⟨3223659,3532527⟩,
  ⟨3223609,3532483⟩,
  ⟨3223559,3532439⟩,
  ⟨3223510,3532394⟩,
  ⟨3223460,3532350⟩,
  ⟨3223410,3532306⟩,
  ⟨3223360,3532262⟩,
  ⟨3223310,3532218⟩,
  ⟨3223261,3532174⟩,
  ⟨3223211,3532130⟩,
  ⟨3223161,3532085⟩,
  ⟨3223111,3532041⟩,
  ⟨3223062,3531997⟩,
  ⟨3223012,3531953⟩,
  ⟨3222962,3531909⟩,
  ⟨3222912,3531865⟩,
  ⟨3222863,3531821⟩,
  ⟨3222813,3531776⟩,
  ⟨3222763,3531732⟩,
  ⟨3222713,3531688⟩,
  ⟨3222664,3531644⟩,
  ⟨3222614,3531600⟩,
  ⟨3222564,3531556⟩,
  ⟨3222514,3531512⟩,
  ⟨3222465,3531468⟩,
  ⟨3222415,3531424⟩,
  ⟨3222365,3531380⟩,
  ⟨3222315,3531335⟩
]

theorem screenA125000Block11968_12000 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11968 screenA125000Boundary12000 screenA125000Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11968 screenA125000Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12000_12032 : List CellEndpoint := [
  ⟨3222266,3531291⟩,
  ⟨3222216,3531247⟩,
  ⟨3222166,3531203⟩,
  ⟨3222117,3531159⟩,
  ⟨3222067,3531115⟩,
  ⟨3222017,3531071⟩,
  ⟨3221968,3531027⟩,
  ⟨3221918,3530983⟩,
  ⟨3221868,3530939⟩,
  ⟨3221818,3530895⟩,
  ⟨3221769,3530851⟩,
  ⟨3221719,3530807⟩,
  ⟨3221669,3530763⟩,
  ⟨3221620,3530719⟩,
  ⟨3221570,3530675⟩,
  ⟨3221520,3530631⟩,
  ⟨3221471,3530587⟩,
  ⟨3221421,3530542⟩,
  ⟨3221371,3530498⟩,
  ⟨3221322,3530454⟩,
  ⟨3221272,3530410⟩,
  ⟨3221222,3530366⟩,
  ⟨3221173,3530322⟩,
  ⟨3221123,3530278⟩,
  ⟨3221073,3530234⟩,
  ⟨3221024,3530190⟩,
  ⟨3220974,3530146⟩,
  ⟨3220924,3530102⟩,
  ⟨3220875,3530058⟩,
  ⟨3220825,3530014⟩,
  ⟨3220776,3529970⟩,
  ⟨3220726,3529926⟩
]

theorem screenA125000Block12000_12032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12000 screenA125000Boundary12032 screenA125000Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12000 screenA125000Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12032_12064 : List CellEndpoint := [
  ⟨3220676,3529882⟩,
  ⟨3220627,3529838⟩,
  ⟨3220577,3529794⟩,
  ⟨3220527,3529751⟩,
  ⟨3220478,3529707⟩,
  ⟨3220428,3529663⟩,
  ⟨3220379,3529619⟩,
  ⟨3220329,3529575⟩,
  ⟨3220279,3529531⟩,
  ⟨3220230,3529487⟩,
  ⟨3220180,3529443⟩,
  ⟨3220131,3529399⟩,
  ⟨3220081,3529355⟩,
  ⟨3220031,3529311⟩,
  ⟨3219982,3529267⟩,
  ⟨3219932,3529223⟩,
  ⟨3219883,3529179⟩,
  ⟨3219833,3529135⟩,
  ⟨3219784,3529091⟩,
  ⟨3219734,3529047⟩,
  ⟨3219685,3529003⟩,
  ⟨3219635,3528960⟩,
  ⟨3219585,3528916⟩,
  ⟨3219536,3528872⟩,
  ⟨3219486,3528828⟩,
  ⟨3219437,3528784⟩,
  ⟨3219387,3528740⟩,
  ⟨3219338,3528696⟩,
  ⟨3219288,3528652⟩,
  ⟨3219239,3528608⟩,
  ⟨3219189,3528564⟩,
  ⟨3219140,3528521⟩
]

theorem screenA125000Block12032_12064 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12032 screenA125000Boundary12064 screenA125000Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12032 screenA125000Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12064_12096 : List CellEndpoint := [
  ⟨3219090,3528477⟩,
  ⟨3219041,3528433⟩,
  ⟨3218991,3528389⟩,
  ⟨3218941,3528345⟩,
  ⟨3218892,3528301⟩,
  ⟨3218842,3528257⟩,
  ⟨3218793,3528214⟩,
  ⟨3218743,3528170⟩,
  ⟨3218694,3528126⟩,
  ⟨3218644,3528082⟩,
  ⟨3218595,3528038⟩,
  ⟨3218545,3527994⟩,
  ⟨3218496,3527950⟩,
  ⟨3218447,3527907⟩,
  ⟨3218397,3527863⟩,
  ⟨3218348,3527819⟩,
  ⟨3218298,3527775⟩,
  ⟨3218249,3527731⟩,
  ⟨3218199,3527687⟩,
  ⟨3218150,3527644⟩,
  ⟨3218100,3527600⟩,
  ⟨3218051,3527556⟩,
  ⟨3218001,3527512⟩,
  ⟨3217952,3527468⟩,
  ⟨3217902,3527425⟩,
  ⟨3217853,3527381⟩,
  ⟨3217804,3527337⟩,
  ⟨3217754,3527293⟩,
  ⟨3217705,3527249⟩,
  ⟨3217655,3527206⟩,
  ⟨3217606,3527162⟩,
  ⟨3217556,3527118⟩
]

theorem screenA125000Block12064_12096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12064 screenA125000Boundary12096 screenA125000Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12064 screenA125000Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12096_12128 : List CellEndpoint := [
  ⟨3217507,3527074⟩,
  ⟨3217458,3527030⟩,
  ⟨3217408,3526987⟩,
  ⟨3217359,3526943⟩,
  ⟨3217309,3526899⟩,
  ⟨3217260,3526855⟩,
  ⟨3217211,3526812⟩,
  ⟨3217161,3526768⟩,
  ⟨3217112,3526724⟩,
  ⟨3217062,3526680⟩,
  ⟨3217013,3526637⟩,
  ⟨3216964,3526593⟩,
  ⟨3216914,3526549⟩,
  ⟨3216865,3526505⟩,
  ⟨3216815,3526462⟩,
  ⟨3216766,3526418⟩,
  ⟨3216717,3526374⟩,
  ⟨3216667,3526330⟩,
  ⟨3216618,3526287⟩,
  ⟨3216569,3526243⟩,
  ⟨3216519,3526199⟩,
  ⟨3216470,3526156⟩,
  ⟨3216420,3526112⟩,
  ⟨3216371,3526068⟩,
  ⟨3216322,3526024⟩,
  ⟨3216272,3525981⟩,
  ⟨3216223,3525937⟩,
  ⟨3216174,3525893⟩,
  ⟨3216124,3525850⟩,
  ⟨3216075,3525806⟩,
  ⟨3216026,3525762⟩,
  ⟨3215976,3525719⟩
]

theorem screenA125000Block12096_12128 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12096 screenA125000Boundary12128 screenA125000Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12096 screenA125000Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12128_12160 : List CellEndpoint := [
  ⟨3215927,3525675⟩,
  ⟨3215878,3525631⟩,
  ⟨3215828,3525588⟩,
  ⟨3215779,3525544⟩,
  ⟨3215730,3525500⟩,
  ⟨3215680,3525457⟩,
  ⟨3215631,3525413⟩,
  ⟨3215582,3525369⟩,
  ⟨3215532,3525326⟩,
  ⟨3215483,3525282⟩,
  ⟨3215434,3525238⟩,
  ⟨3215385,3525195⟩,
  ⟨3215335,3525151⟩,
  ⟨3215286,3525107⟩,
  ⟨3215237,3525064⟩,
  ⟨3215187,3525020⟩,
  ⟨3215138,3524977⟩,
  ⟨3215089,3524933⟩,
  ⟨3215040,3524889⟩,
  ⟨3214990,3524846⟩,
  ⟨3214941,3524802⟩,
  ⟨3214892,3524758⟩,
  ⟨3214842,3524715⟩,
  ⟨3214793,3524671⟩,
  ⟨3214744,3524628⟩,
  ⟨3214695,3524584⟩,
  ⟨3214645,3524540⟩,
  ⟨3214596,3524497⟩,
  ⟨3214547,3524453⟩,
  ⟨3214498,3524410⟩,
  ⟨3214448,3524366⟩,
  ⟨3214399,3524322⟩
]

theorem screenA125000Block12128_12160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12128 screenA125000Boundary12160 screenA125000Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12128 screenA125000Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12160_12192 : List CellEndpoint := [
  ⟨3214350,3524279⟩,
  ⟨3214301,3524235⟩,
  ⟨3214252,3524192⟩,
  ⟨3214202,3524148⟩,
  ⟨3214153,3524105⟩,
  ⟨3214104,3524061⟩,
  ⟨3214055,3524017⟩,
  ⟨3214005,3523974⟩,
  ⟨3213956,3523930⟩,
  ⟨3213907,3523887⟩,
  ⟨3213858,3523843⟩,
  ⟨3213809,3523800⟩,
  ⟨3213759,3523756⟩,
  ⟨3213710,3523713⟩,
  ⟨3213661,3523669⟩,
  ⟨3213612,3523626⟩,
  ⟨3213563,3523582⟩,
  ⟨3213513,3523539⟩,
  ⟨3213464,3523495⟩,
  ⟨3213415,3523451⟩,
  ⟨3213366,3523408⟩,
  ⟨3213317,3523364⟩,
  ⟨3213268,3523321⟩,
  ⟨3213218,3523277⟩,
  ⟨3213169,3523234⟩,
  ⟨3213120,3523190⟩,
  ⟨3213071,3523147⟩,
  ⟨3213022,3523103⟩,
  ⟨3212973,3523060⟩,
  ⟨3212924,3523016⟩,
  ⟨3212874,3522973⟩,
  ⟨3212825,3522929⟩
]

theorem screenA125000Block12160_12192 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12160 screenA125000Boundary12192 screenA125000Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12160 screenA125000Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12192_12224 : List CellEndpoint := [
  ⟨3212776,3522886⟩,
  ⟨3212727,3522843⟩,
  ⟨3212678,3522799⟩,
  ⟨3212629,3522756⟩,
  ⟨3212580,3522712⟩,
  ⟨3212531,3522669⟩,
  ⟨3212481,3522625⟩,
  ⟨3212432,3522582⟩,
  ⟨3212383,3522538⟩,
  ⟨3212334,3522495⟩,
  ⟨3212285,3522451⟩,
  ⟨3212236,3522408⟩,
  ⟨3212187,3522364⟩,
  ⟨3212138,3522321⟩,
  ⟨3212089,3522278⟩,
  ⟨3212040,3522234⟩,
  ⟨3211990,3522191⟩,
  ⟨3211941,3522147⟩,
  ⟨3211892,3522104⟩,
  ⟨3211843,3522060⟩,
  ⟨3211794,3522017⟩,
  ⟨3211745,3521974⟩,
  ⟨3211696,3521930⟩,
  ⟨3211647,3521887⟩,
  ⟨3211598,3521843⟩,
  ⟨3211549,3521800⟩,
  ⟨3211500,3521757⟩,
  ⟨3211451,3521713⟩,
  ⟨3211402,3521670⟩,
  ⟨3211353,3521626⟩,
  ⟨3211304,3521583⟩,
  ⟨3211255,3521540⟩
]

theorem screenA125000Block12192_12224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12192 screenA125000Boundary12224 screenA125000Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12192 screenA125000Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12224_12256 : List CellEndpoint := [
  ⟨3211205,3521496⟩,
  ⟨3211156,3521453⟩,
  ⟨3211107,3521410⟩,
  ⟨3211058,3521366⟩,
  ⟨3211009,3521323⟩,
  ⟨3210960,3521279⟩,
  ⟨3210911,3521236⟩,
  ⟨3210862,3521193⟩,
  ⟨3210813,3521149⟩,
  ⟨3210764,3521106⟩,
  ⟨3210715,3521063⟩,
  ⟨3210666,3521019⟩,
  ⟨3210617,3520976⟩,
  ⟨3210568,3520933⟩,
  ⟨3210519,3520889⟩,
  ⟨3210470,3520846⟩,
  ⟨3210421,3520803⟩,
  ⟨3210372,3520759⟩,
  ⟨3210323,3520716⟩,
  ⟨3210274,3520673⟩,
  ⟨3210225,3520629⟩,
  ⟨3210176,3520586⟩,
  ⟨3210127,3520543⟩,
  ⟨3210078,3520499⟩,
  ⟨3210029,3520456⟩,
  ⟨3209980,3520413⟩,
  ⟨3209931,3520369⟩,
  ⟨3209883,3520326⟩,
  ⟨3209834,3520283⟩,
  ⟨3209785,3520240⟩,
  ⟨3209736,3520196⟩,
  ⟨3209687,3520153⟩
]

theorem screenA125000Block12224_12256 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12224 screenA125000Boundary12256 screenA125000Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12224 screenA125000Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows12256_12288 : List CellEndpoint := [
  ⟨3209638,3520110⟩,
  ⟨3209589,3520066⟩,
  ⟨3209540,3520023⟩,
  ⟨3209491,3519980⟩,
  ⟨3209442,3519937⟩,
  ⟨3209393,3519893⟩,
  ⟨3209344,3519850⟩,
  ⟨3209295,3519807⟩,
  ⟨3209246,3519764⟩,
  ⟨3209197,3519720⟩,
  ⟨3209149,3519677⟩,
  ⟨3209100,3519634⟩,
  ⟨3209051,3519591⟩,
  ⟨3209002,3519547⟩,
  ⟨3208953,3519504⟩,
  ⟨3208904,3519461⟩,
  ⟨3208855,3519418⟩,
  ⟨3208806,3519374⟩,
  ⟨3208757,3519331⟩,
  ⟨3208708,3519288⟩,
  ⟨3208659,3519245⟩,
  ⟨3208611,3519201⟩,
  ⟨3208562,3519158⟩,
  ⟨3208513,3519115⟩,
  ⟨3208464,3519072⟩,
  ⟨3208415,3519029⟩,
  ⟨3208366,3518985⟩,
  ⟨3208317,3518942⟩,
  ⟨3208268,3518899⟩,
  ⟨3208220,3518856⟩,
  ⟨3208171,3518813⟩,
  ⟨3208122,3518769⟩
]

theorem screenA125000Block12256_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12256 screenA125000Boundary12288 screenA125000Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 12256 screenA125000Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11776_11840 : List CellEndpoint := screenA125000Rows11776_11808++screenA125000Rows11808_11840
theorem screenA125000Block11776_11840 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11776 screenA125000Boundary11840 screenA125000Rows11776_11840 :=
  screenA125000Block11776_11808.append screenA125000Block11808_11840

def screenA125000Rows11840_11904 : List CellEndpoint := screenA125000Rows11840_11872++screenA125000Rows11872_11904
theorem screenA125000Block11840_11904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11840 screenA125000Boundary11904 screenA125000Rows11840_11904 :=
  screenA125000Block11840_11872.append screenA125000Block11872_11904

def screenA125000Rows11776_11904 : List CellEndpoint := screenA125000Rows11776_11840++screenA125000Rows11840_11904
theorem screenA125000Block11776_11904 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11776 screenA125000Boundary11904 screenA125000Rows11776_11904 :=
  screenA125000Block11776_11840.append screenA125000Block11840_11904

def screenA125000Rows11904_11968 : List CellEndpoint := screenA125000Rows11904_11936++screenA125000Rows11936_11968
theorem screenA125000Block11904_11968 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11904 screenA125000Boundary11968 screenA125000Rows11904_11968 :=
  screenA125000Block11904_11936.append screenA125000Block11936_11968

def screenA125000Rows11968_12032 : List CellEndpoint := screenA125000Rows11968_12000++screenA125000Rows12000_12032
theorem screenA125000Block11968_12032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11968 screenA125000Boundary12032 screenA125000Rows11968_12032 :=
  screenA125000Block11968_12000.append screenA125000Block12000_12032

def screenA125000Rows11904_12032 : List CellEndpoint := screenA125000Rows11904_11968++screenA125000Rows11968_12032
theorem screenA125000Block11904_12032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11904 screenA125000Boundary12032 screenA125000Rows11904_12032 :=
  screenA125000Block11904_11968.append screenA125000Block11968_12032

def screenA125000Rows11776_12032 : List CellEndpoint := screenA125000Rows11776_11904++screenA125000Rows11904_12032
theorem screenA125000Block11776_12032 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11776 screenA125000Boundary12032 screenA125000Rows11776_12032 :=
  screenA125000Block11776_11904.append screenA125000Block11904_12032

def screenA125000Rows12032_12096 : List CellEndpoint := screenA125000Rows12032_12064++screenA125000Rows12064_12096
theorem screenA125000Block12032_12096 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12032 screenA125000Boundary12096 screenA125000Rows12032_12096 :=
  screenA125000Block12032_12064.append screenA125000Block12064_12096

def screenA125000Rows12096_12160 : List CellEndpoint := screenA125000Rows12096_12128++screenA125000Rows12128_12160
theorem screenA125000Block12096_12160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12096 screenA125000Boundary12160 screenA125000Rows12096_12160 :=
  screenA125000Block12096_12128.append screenA125000Block12128_12160

def screenA125000Rows12032_12160 : List CellEndpoint := screenA125000Rows12032_12096++screenA125000Rows12096_12160
theorem screenA125000Block12032_12160 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12032 screenA125000Boundary12160 screenA125000Rows12032_12160 :=
  screenA125000Block12032_12096.append screenA125000Block12096_12160

def screenA125000Rows12160_12224 : List CellEndpoint := screenA125000Rows12160_12192++screenA125000Rows12192_12224
theorem screenA125000Block12160_12224 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12160 screenA125000Boundary12224 screenA125000Rows12160_12224 :=
  screenA125000Block12160_12192.append screenA125000Block12192_12224

def screenA125000Rows12224_12288 : List CellEndpoint := screenA125000Rows12224_12256++screenA125000Rows12256_12288
theorem screenA125000Block12224_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12224 screenA125000Boundary12288 screenA125000Rows12224_12288 :=
  screenA125000Block12224_12256.append screenA125000Block12256_12288

def screenA125000Rows12160_12288 : List CellEndpoint := screenA125000Rows12160_12224++screenA125000Rows12224_12288
theorem screenA125000Block12160_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12160 screenA125000Boundary12288 screenA125000Rows12160_12288 :=
  screenA125000Block12160_12224.append screenA125000Block12224_12288

def screenA125000Rows12032_12288 : List CellEndpoint := screenA125000Rows12032_12160++screenA125000Rows12160_12288
theorem screenA125000Block12032_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary12032 screenA125000Boundary12288 screenA125000Rows12032_12288 :=
  screenA125000Block12032_12160.append screenA125000Block12160_12288

def screenA125000Rows11776_12288 : List CellEndpoint := screenA125000Rows11776_12032++screenA125000Rows12032_12288
theorem screenA125000Block11776_12288 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11776 screenA125000Boundary12288 screenA125000Rows11776_12288 :=
  screenA125000Block11776_12032.append screenA125000Block12032_12288

end V8.RealModel.ScreenGrid
