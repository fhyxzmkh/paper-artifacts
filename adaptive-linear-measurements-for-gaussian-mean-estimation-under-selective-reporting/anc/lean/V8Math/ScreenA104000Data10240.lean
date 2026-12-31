import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows10240_10272 : List CellEndpoint := [
  ⟨3258752,3562307⟩,
  ⟨3258695,3562256⟩,
  ⟨3258638,3562204⟩,
  ⟨3258581,3562153⟩,
  ⟨3258524,3562102⟩,
  ⟨3258467,3562051⟩,
  ⟨3258410,3561999⟩,
  ⟨3258353,3561948⟩,
  ⟨3258296,3561897⟩,
  ⟨3258239,3561846⟩,
  ⟨3258182,3561794⟩,
  ⟨3258125,3561743⟩,
  ⟨3258068,3561692⟩,
  ⟨3258012,3561641⟩,
  ⟨3257955,3561590⟩,
  ⟨3257898,3561538⟩,
  ⟨3257841,3561487⟩,
  ⟨3257784,3561436⟩,
  ⟨3257727,3561385⟩,
  ⟨3257670,3561334⟩,
  ⟨3257613,3561283⟩,
  ⟨3257556,3561231⟩,
  ⟨3257499,3561180⟩,
  ⟨3257443,3561129⟩,
  ⟨3257386,3561078⟩,
  ⟨3257329,3561027⟩,
  ⟨3257272,3560976⟩,
  ⟨3257215,3560924⟩,
  ⟨3257158,3560873⟩,
  ⟨3257101,3560822⟩,
  ⟨3257045,3560771⟩,
  ⟨3256988,3560720⟩
]

theorem screenA104000Block10240_10272 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary10272 screenA104000Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10240 screenA104000Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10272_10304 : List CellEndpoint := [
  ⟨3256931,3560669⟩,
  ⟨3256874,3560618⟩,
  ⟨3256817,3560567⟩,
  ⟨3256760,3560515⟩,
  ⟨3256704,3560464⟩,
  ⟨3256647,3560413⟩,
  ⟨3256590,3560362⟩,
  ⟨3256533,3560311⟩,
  ⟨3256476,3560260⟩,
  ⟨3256420,3560209⟩,
  ⟨3256363,3560158⟩,
  ⟨3256306,3560107⟩,
  ⟨3256249,3560056⟩,
  ⟨3256192,3560005⟩,
  ⟨3256136,3559953⟩,
  ⟨3256079,3559902⟩,
  ⟨3256022,3559851⟩,
  ⟨3255965,3559800⟩,
  ⟨3255909,3559749⟩,
  ⟨3255852,3559698⟩,
  ⟨3255795,3559647⟩,
  ⟨3255738,3559596⟩,
  ⟨3255682,3559545⟩,
  ⟨3255625,3559494⟩,
  ⟨3255568,3559443⟩,
  ⟨3255511,3559392⟩,
  ⟨3255455,3559341⟩,
  ⟨3255398,3559290⟩,
  ⟨3255341,3559239⟩,
  ⟨3255285,3559188⟩,
  ⟨3255228,3559137⟩,
  ⟨3255171,3559086⟩
]

theorem screenA104000Block10272_10304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10272 screenA104000Boundary10304 screenA104000Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10272 screenA104000Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10304_10336 : List CellEndpoint := [
  ⟨3255114,3559035⟩,
  ⟨3255058,3558984⟩,
  ⟨3255001,3558933⟩,
  ⟨3254944,3558882⟩,
  ⟨3254888,3558831⟩,
  ⟨3254831,3558780⟩,
  ⟨3254774,3558729⟩,
  ⟨3254718,3558678⟩,
  ⟨3254661,3558627⟩,
  ⟨3254604,3558576⟩,
  ⟨3254548,3558525⟩,
  ⟨3254491,3558474⟩,
  ⟨3254434,3558424⟩,
  ⟨3254378,3558373⟩,
  ⟨3254321,3558322⟩,
  ⟨3254265,3558271⟩,
  ⟨3254208,3558220⟩,
  ⟨3254151,3558169⟩,
  ⟨3254095,3558118⟩,
  ⟨3254038,3558067⟩,
  ⟨3253981,3558016⟩,
  ⟨3253925,3557965⟩,
  ⟨3253868,3557914⟩,
  ⟨3253812,3557864⟩,
  ⟨3253755,3557813⟩,
  ⟨3253698,3557762⟩,
  ⟨3253642,3557711⟩,
  ⟨3253585,3557660⟩,
  ⟨3253529,3557609⟩,
  ⟨3253472,3557558⟩,
  ⟨3253416,3557507⟩,
  ⟨3253359,3557457⟩
]

theorem screenA104000Block10304_10336 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10304 screenA104000Boundary10336 screenA104000Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10304 screenA104000Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10336_10368 : List CellEndpoint := [
  ⟨3253302,3557406⟩,
  ⟨3253246,3557355⟩,
  ⟨3253189,3557304⟩,
  ⟨3253133,3557253⟩,
  ⟨3253076,3557202⟩,
  ⟨3253020,3557152⟩,
  ⟨3252963,3557101⟩,
  ⟨3252907,3557050⟩,
  ⟨3252850,3556999⟩,
  ⟨3252793,3556948⟩,
  ⟨3252737,3556898⟩,
  ⟨3252680,3556847⟩,
  ⟨3252624,3556796⟩,
  ⟨3252567,3556745⟩,
  ⟨3252511,3556694⟩,
  ⟨3252454,3556644⟩,
  ⟨3252398,3556593⟩,
  ⟨3252341,3556542⟩,
  ⟨3252285,3556491⟩,
  ⟨3252228,3556440⟩,
  ⟨3252172,3556390⟩,
  ⟨3252115,3556339⟩,
  ⟨3252059,3556288⟩,
  ⟨3252002,3556237⟩,
  ⟨3251946,3556187⟩,
  ⟨3251890,3556136⟩,
  ⟨3251833,3556085⟩,
  ⟨3251777,3556034⟩,
  ⟨3251720,3555984⟩,
  ⟨3251664,3555933⟩,
  ⟨3251607,3555882⟩,
  ⟨3251551,3555832⟩
]

theorem screenA104000Block10336_10368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10336 screenA104000Boundary10368 screenA104000Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10336 screenA104000Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10368_10400 : List CellEndpoint := [
  ⟨3251494,3555781⟩,
  ⟨3251438,3555730⟩,
  ⟨3251382,3555679⟩,
  ⟨3251325,3555629⟩,
  ⟨3251269,3555578⟩,
  ⟨3251212,3555527⟩,
  ⟨3251156,3555477⟩,
  ⟨3251099,3555426⟩,
  ⟨3251043,3555375⟩,
  ⟨3250987,3555325⟩,
  ⟨3250930,3555274⟩,
  ⟨3250874,3555223⟩,
  ⟨3250817,3555173⟩,
  ⟨3250761,3555122⟩,
  ⟨3250705,3555071⟩,
  ⟨3250648,3555021⟩,
  ⟨3250592,3554970⟩,
  ⟨3250536,3554919⟩,
  ⟨3250479,3554869⟩,
  ⟨3250423,3554818⟩,
  ⟨3250367,3554768⟩,
  ⟨3250310,3554717⟩,
  ⟨3250254,3554666⟩,
  ⟨3250197,3554616⟩,
  ⟨3250141,3554565⟩,
  ⟨3250085,3554514⟩,
  ⟨3250028,3554464⟩,
  ⟨3249972,3554413⟩,
  ⟨3249916,3554363⟩,
  ⟨3249860,3554312⟩,
  ⟨3249803,3554262⟩,
  ⟨3249747,3554211⟩
]

theorem screenA104000Block10368_10400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10368 screenA104000Boundary10400 screenA104000Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10368 screenA104000Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10400_10432 : List CellEndpoint := [
  ⟨3249691,3554160⟩,
  ⟨3249634,3554110⟩,
  ⟨3249578,3554059⟩,
  ⟨3249522,3554009⟩,
  ⟨3249465,3553958⟩,
  ⟨3249409,3553908⟩,
  ⟨3249353,3553857⟩,
  ⟨3249297,3553806⟩,
  ⟨3249240,3553756⟩,
  ⟨3249184,3553705⟩,
  ⟨3249128,3553655⟩,
  ⟨3249072,3553604⟩,
  ⟨3249015,3553554⟩,
  ⟨3248959,3553503⟩,
  ⟨3248903,3553453⟩,
  ⟨3248847,3553402⟩,
  ⟨3248790,3553352⟩,
  ⟨3248734,3553301⟩,
  ⟨3248678,3553251⟩,
  ⟨3248622,3553200⟩,
  ⟨3248565,3553150⟩,
  ⟨3248509,3553099⟩,
  ⟨3248453,3553049⟩,
  ⟨3248397,3552998⟩,
  ⟨3248341,3552948⟩,
  ⟨3248284,3552897⟩,
  ⟨3248228,3552847⟩,
  ⟨3248172,3552796⟩,
  ⟨3248116,3552746⟩,
  ⟨3248060,3552695⟩,
  ⟨3248004,3552645⟩,
  ⟨3247947,3552595⟩
]

theorem screenA104000Block10400_10432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10400 screenA104000Boundary10432 screenA104000Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10400 screenA104000Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10432_10464 : List CellEndpoint := [
  ⟨3247891,3552544⟩,
  ⟨3247835,3552494⟩,
  ⟨3247779,3552443⟩,
  ⟨3247723,3552393⟩,
  ⟨3247667,3552342⟩,
  ⟨3247610,3552292⟩,
  ⟨3247554,3552242⟩,
  ⟨3247498,3552191⟩,
  ⟨3247442,3552141⟩,
  ⟨3247386,3552090⟩,
  ⟨3247330,3552040⟩,
  ⟨3247274,3551990⟩,
  ⟨3247218,3551939⟩,
  ⟨3247161,3551889⟩,
  ⟨3247105,3551838⟩,
  ⟨3247049,3551788⟩,
  ⟨3246993,3551738⟩,
  ⟨3246937,3551687⟩,
  ⟨3246881,3551637⟩,
  ⟨3246825,3551587⟩,
  ⟨3246769,3551536⟩,
  ⟨3246713,3551486⟩,
  ⟨3246657,3551436⟩,
  ⟨3246601,3551385⟩,
  ⟨3246544,3551335⟩,
  ⟨3246488,3551284⟩,
  ⟨3246432,3551234⟩,
  ⟨3246376,3551184⟩,
  ⟨3246320,3551133⟩,
  ⟨3246264,3551083⟩,
  ⟨3246208,3551033⟩,
  ⟨3246152,3550983⟩
]

theorem screenA104000Block10432_10464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10432 screenA104000Boundary10464 screenA104000Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10432 screenA104000Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10464_10496 : List CellEndpoint := [
  ⟨3246096,3550932⟩,
  ⟨3246040,3550882⟩,
  ⟨3245984,3550832⟩,
  ⟨3245928,3550781⟩,
  ⟨3245872,3550731⟩,
  ⟨3245816,3550681⟩,
  ⟨3245760,3550630⟩,
  ⟨3245704,3550580⟩,
  ⟨3245648,3550530⟩,
  ⟨3245592,3550480⟩,
  ⟨3245536,3550429⟩,
  ⟨3245480,3550379⟩,
  ⟨3245424,3550329⟩,
  ⟨3245368,3550279⟩,
  ⟨3245312,3550228⟩,
  ⟨3245256,3550178⟩,
  ⟨3245200,3550128⟩,
  ⟨3245144,3550078⟩,
  ⟨3245088,3550027⟩,
  ⟨3245032,3549977⟩,
  ⟨3244976,3549927⟩,
  ⟨3244920,3549877⟩,
  ⟨3244864,3549827⟩,
  ⟨3244808,3549776⟩,
  ⟨3244752,3549726⟩,
  ⟨3244696,3549676⟩,
  ⟨3244640,3549626⟩,
  ⟨3244584,3549576⟩,
  ⟨3244528,3549525⟩,
  ⟨3244472,3549475⟩,
  ⟨3244417,3549425⟩,
  ⟨3244361,3549375⟩
]

theorem screenA104000Block10464_10496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10464 screenA104000Boundary10496 screenA104000Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10464 screenA104000Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10496_10528 : List CellEndpoint := [
  ⟨3244305,3549325⟩,
  ⟨3244249,3549274⟩,
  ⟨3244193,3549224⟩,
  ⟨3244137,3549174⟩,
  ⟨3244081,3549124⟩,
  ⟨3244025,3549074⟩,
  ⟨3243969,3549024⟩,
  ⟨3243913,3548974⟩,
  ⟨3243858,3548923⟩,
  ⟨3243802,3548873⟩,
  ⟨3243746,3548823⟩,
  ⟨3243690,3548773⟩,
  ⟨3243634,3548723⟩,
  ⟨3243578,3548673⟩,
  ⟨3243522,3548623⟩,
  ⟨3243467,3548573⟩,
  ⟨3243411,3548522⟩,
  ⟨3243355,3548472⟩,
  ⟨3243299,3548422⟩,
  ⟨3243243,3548372⟩,
  ⟨3243187,3548322⟩,
  ⟨3243132,3548272⟩,
  ⟨3243076,3548222⟩,
  ⟨3243020,3548172⟩,
  ⟨3242964,3548122⟩,
  ⟨3242908,3548072⟩,
  ⟨3242853,3548022⟩,
  ⟨3242797,3547971⟩,
  ⟨3242741,3547921⟩,
  ⟨3242685,3547871⟩,
  ⟨3242629,3547821⟩,
  ⟨3242574,3547771⟩
]

theorem screenA104000Block10496_10528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10496 screenA104000Boundary10528 screenA104000Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10496 screenA104000Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10528_10560 : List CellEndpoint := [
  ⟨3242518,3547721⟩,
  ⟨3242462,3547671⟩,
  ⟨3242406,3547621⟩,
  ⟨3242351,3547571⟩,
  ⟨3242295,3547521⟩,
  ⟨3242239,3547471⟩,
  ⟨3242183,3547421⟩,
  ⟨3242128,3547371⟩,
  ⟨3242072,3547321⟩,
  ⟨3242016,3547271⟩,
  ⟨3241960,3547221⟩,
  ⟨3241905,3547171⟩,
  ⟨3241849,3547121⟩,
  ⟨3241793,3547071⟩,
  ⟨3241737,3547021⟩,
  ⟨3241682,3546971⟩,
  ⟨3241626,3546921⟩,
  ⟨3241570,3546871⟩,
  ⟨3241515,3546821⟩,
  ⟨3241459,3546771⟩,
  ⟨3241403,3546721⟩,
  ⟨3241347,3546671⟩,
  ⟨3241292,3546621⟩,
  ⟨3241236,3546571⟩,
  ⟨3241180,3546521⟩,
  ⟨3241125,3546472⟩,
  ⟨3241069,3546422⟩,
  ⟨3241013,3546372⟩,
  ⟨3240958,3546322⟩,
  ⟨3240902,3546272⟩,
  ⟨3240846,3546222⟩,
  ⟨3240791,3546172⟩
]

theorem screenA104000Block10528_10560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10528 screenA104000Boundary10560 screenA104000Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10528 screenA104000Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10560_10592 : List CellEndpoint := [
  ⟨3240735,3546122⟩,
  ⟨3240679,3546072⟩,
  ⟨3240624,3546022⟩,
  ⟨3240568,3545972⟩,
  ⟨3240513,3545923⟩,
  ⟨3240457,3545873⟩,
  ⟨3240401,3545823⟩,
  ⟨3240346,3545773⟩,
  ⟨3240290,3545723⟩,
  ⟨3240234,3545673⟩,
  ⟨3240179,3545623⟩,
  ⟨3240123,3545573⟩,
  ⟨3240068,3545524⟩,
  ⟨3240012,3545474⟩,
  ⟨3239956,3545424⟩,
  ⟨3239901,3545374⟩,
  ⟨3239845,3545324⟩,
  ⟨3239790,3545274⟩,
  ⟨3239734,3545224⟩,
  ⟨3239678,3545175⟩,
  ⟨3239623,3545125⟩,
  ⟨3239567,3545075⟩,
  ⟨3239512,3545025⟩,
  ⟨3239456,3544975⟩,
  ⟨3239401,3544926⟩,
  ⟨3239345,3544876⟩,
  ⟨3239289,3544826⟩,
  ⟨3239234,3544776⟩,
  ⟨3239178,3544726⟩,
  ⟨3239123,3544677⟩,
  ⟨3239067,3544627⟩,
  ⟨3239012,3544577⟩
]

theorem screenA104000Block10560_10592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10560 screenA104000Boundary10592 screenA104000Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10560 screenA104000Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10592_10624 : List CellEndpoint := [
  ⟨3238956,3544527⟩,
  ⟨3238901,3544477⟩,
  ⟨3238845,3544428⟩,
  ⟨3238790,3544378⟩,
  ⟨3238734,3544328⟩,
  ⟨3238679,3544278⟩,
  ⟨3238623,3544229⟩,
  ⟨3238568,3544179⟩,
  ⟨3238512,3544129⟩,
  ⟨3238457,3544079⟩,
  ⟨3238401,3544030⟩,
  ⟨3238346,3543980⟩,
  ⟨3238290,3543930⟩,
  ⟨3238235,3543880⟩,
  ⟨3238179,3543831⟩,
  ⟨3238124,3543781⟩,
  ⟨3238068,3543731⟩,
  ⟨3238013,3543682⟩,
  ⟨3237957,3543632⟩,
  ⟨3237902,3543582⟩,
  ⟨3237847,3543532⟩,
  ⟨3237791,3543483⟩,
  ⟨3237736,3543433⟩,
  ⟨3237680,3543383⟩,
  ⟨3237625,3543334⟩,
  ⟨3237569,3543284⟩,
  ⟨3237514,3543234⟩,
  ⟨3237459,3543185⟩,
  ⟨3237403,3543135⟩,
  ⟨3237348,3543085⟩,
  ⟨3237292,3543036⟩,
  ⟨3237237,3542986⟩
]

theorem screenA104000Block10592_10624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10592 screenA104000Boundary10624 screenA104000Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10592 screenA104000Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10624_10656 : List CellEndpoint := [
  ⟨3237182,3542936⟩,
  ⟨3237126,3542887⟩,
  ⟨3237071,3542837⟩,
  ⟨3237015,3542787⟩,
  ⟨3236960,3542738⟩,
  ⟨3236905,3542688⟩,
  ⟨3236849,3542639⟩,
  ⟨3236794,3542589⟩,
  ⟨3236739,3542539⟩,
  ⟨3236683,3542490⟩,
  ⟨3236628,3542440⟩,
  ⟨3236572,3542391⟩,
  ⟨3236517,3542341⟩,
  ⟨3236462,3542291⟩,
  ⟨3236406,3542242⟩,
  ⟨3236351,3542192⟩,
  ⟨3236296,3542143⟩,
  ⟨3236240,3542093⟩,
  ⟨3236185,3542043⟩,
  ⟨3236130,3541994⟩,
  ⟨3236074,3541944⟩,
  ⟨3236019,3541895⟩,
  ⟨3235964,3541845⟩,
  ⟨3235909,3541796⟩,
  ⟨3235853,3541746⟩,
  ⟨3235798,3541697⟩,
  ⟨3235743,3541647⟩,
  ⟨3235687,3541597⟩,
  ⟨3235632,3541548⟩,
  ⟨3235577,3541498⟩,
  ⟨3235521,3541449⟩,
  ⟨3235466,3541399⟩
]

theorem screenA104000Block10624_10656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10624 screenA104000Boundary10656 screenA104000Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10624 screenA104000Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10656_10688 : List CellEndpoint := [
  ⟨3235411,3541350⟩,
  ⟨3235356,3541300⟩,
  ⟨3235300,3541251⟩,
  ⟨3235245,3541201⟩,
  ⟨3235190,3541152⟩,
  ⟨3235135,3541102⟩,
  ⟨3235079,3541053⟩,
  ⟨3235024,3541003⟩,
  ⟨3234969,3540954⟩,
  ⟨3234914,3540904⟩,
  ⟨3234858,3540855⟩,
  ⟨3234803,3540805⟩,
  ⟨3234748,3540756⟩,
  ⟨3234693,3540706⟩,
  ⟨3234638,3540657⟩,
  ⟨3234582,3540608⟩,
  ⟨3234527,3540558⟩,
  ⟨3234472,3540509⟩,
  ⟨3234417,3540459⟩,
  ⟨3234361,3540410⟩,
  ⟨3234306,3540360⟩,
  ⟨3234251,3540311⟩,
  ⟨3234196,3540261⟩,
  ⟨3234141,3540212⟩,
  ⟨3234086,3540163⟩,
  ⟨3234030,3540113⟩,
  ⟨3233975,3540064⟩,
  ⟨3233920,3540014⟩,
  ⟨3233865,3539965⟩,
  ⟨3233810,3539916⟩,
  ⟨3233755,3539866⟩,
  ⟨3233699,3539817⟩
]

theorem screenA104000Block10656_10688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10656 screenA104000Boundary10688 screenA104000Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10656 screenA104000Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10688_10720 : List CellEndpoint := [
  ⟨3233644,3539767⟩,
  ⟨3233589,3539718⟩,
  ⟨3233534,3539669⟩,
  ⟨3233479,3539619⟩,
  ⟨3233424,3539570⟩,
  ⟨3233369,3539520⟩,
  ⟨3233313,3539471⟩,
  ⟨3233258,3539422⟩,
  ⟨3233203,3539372⟩,
  ⟨3233148,3539323⟩,
  ⟨3233093,3539274⟩,
  ⟨3233038,3539224⟩,
  ⟨3232983,3539175⟩,
  ⟨3232928,3539126⟩,
  ⟨3232873,3539076⟩,
  ⟨3232818,3539027⟩,
  ⟨3232763,3538978⟩,
  ⟨3232707,3538928⟩,
  ⟨3232652,3538879⟩,
  ⟨3232597,3538830⟩,
  ⟨3232542,3538780⟩,
  ⟨3232487,3538731⟩,
  ⟨3232432,3538682⟩,
  ⟨3232377,3538632⟩,
  ⟨3232322,3538583⟩,
  ⟨3232267,3538534⟩,
  ⟨3232212,3538485⟩,
  ⟨3232157,3538435⟩,
  ⟨3232102,3538386⟩,
  ⟨3232047,3538337⟩,
  ⟨3231992,3538288⟩,
  ⟨3231937,3538238⟩
]

theorem screenA104000Block10688_10720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10688 screenA104000Boundary10720 screenA104000Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10688 screenA104000Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10720_10752 : List CellEndpoint := [
  ⟨3231882,3538189⟩,
  ⟨3231827,3538140⟩,
  ⟨3231772,3538090⟩,
  ⟨3231717,3538041⟩,
  ⟨3231662,3537992⟩,
  ⟨3231607,3537943⟩,
  ⟨3231552,3537894⟩,
  ⟨3231497,3537844⟩,
  ⟨3231442,3537795⟩,
  ⟨3231387,3537746⟩,
  ⟨3231332,3537697⟩,
  ⟨3231277,3537647⟩,
  ⟨3231222,3537598⟩,
  ⟨3231167,3537549⟩,
  ⟨3231112,3537500⟩,
  ⟨3231057,3537451⟩,
  ⟨3231002,3537401⟩,
  ⟨3230947,3537352⟩,
  ⟨3230892,3537303⟩,
  ⟨3230837,3537254⟩,
  ⟨3230782,3537205⟩,
  ⟨3230727,3537155⟩,
  ⟨3230672,3537106⟩,
  ⟨3230617,3537057⟩,
  ⟨3230562,3537008⟩,
  ⟨3230507,3536959⟩,
  ⟨3230453,3536910⟩,
  ⟨3230398,3536860⟩,
  ⟨3230343,3536811⟩,
  ⟨3230288,3536762⟩,
  ⟨3230233,3536713⟩,
  ⟨3230178,3536664⟩
]

theorem screenA104000Block10720_10752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10720 screenA104000Boundary10752 screenA104000Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 10720 screenA104000Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows10240_10304 : List CellEndpoint := screenA104000Rows10240_10272++screenA104000Rows10272_10304
theorem screenA104000Block10240_10304 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary10304 screenA104000Rows10240_10304 :=
  screenA104000Block10240_10272.append screenA104000Block10272_10304

def screenA104000Rows10304_10368 : List CellEndpoint := screenA104000Rows10304_10336++screenA104000Rows10336_10368
theorem screenA104000Block10304_10368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10304 screenA104000Boundary10368 screenA104000Rows10304_10368 :=
  screenA104000Block10304_10336.append screenA104000Block10336_10368

def screenA104000Rows10240_10368 : List CellEndpoint := screenA104000Rows10240_10304++screenA104000Rows10304_10368
theorem screenA104000Block10240_10368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary10368 screenA104000Rows10240_10368 :=
  screenA104000Block10240_10304.append screenA104000Block10304_10368

def screenA104000Rows10368_10432 : List CellEndpoint := screenA104000Rows10368_10400++screenA104000Rows10400_10432
theorem screenA104000Block10368_10432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10368 screenA104000Boundary10432 screenA104000Rows10368_10432 :=
  screenA104000Block10368_10400.append screenA104000Block10400_10432

def screenA104000Rows10432_10496 : List CellEndpoint := screenA104000Rows10432_10464++screenA104000Rows10464_10496
theorem screenA104000Block10432_10496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10432 screenA104000Boundary10496 screenA104000Rows10432_10496 :=
  screenA104000Block10432_10464.append screenA104000Block10464_10496

def screenA104000Rows10368_10496 : List CellEndpoint := screenA104000Rows10368_10432++screenA104000Rows10432_10496
theorem screenA104000Block10368_10496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10368 screenA104000Boundary10496 screenA104000Rows10368_10496 :=
  screenA104000Block10368_10432.append screenA104000Block10432_10496

def screenA104000Rows10240_10496 : List CellEndpoint := screenA104000Rows10240_10368++screenA104000Rows10368_10496
theorem screenA104000Block10240_10496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary10496 screenA104000Rows10240_10496 :=
  screenA104000Block10240_10368.append screenA104000Block10368_10496

def screenA104000Rows10496_10560 : List CellEndpoint := screenA104000Rows10496_10528++screenA104000Rows10528_10560
theorem screenA104000Block10496_10560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10496 screenA104000Boundary10560 screenA104000Rows10496_10560 :=
  screenA104000Block10496_10528.append screenA104000Block10528_10560

def screenA104000Rows10560_10624 : List CellEndpoint := screenA104000Rows10560_10592++screenA104000Rows10592_10624
theorem screenA104000Block10560_10624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10560 screenA104000Boundary10624 screenA104000Rows10560_10624 :=
  screenA104000Block10560_10592.append screenA104000Block10592_10624

def screenA104000Rows10496_10624 : List CellEndpoint := screenA104000Rows10496_10560++screenA104000Rows10560_10624
theorem screenA104000Block10496_10624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10496 screenA104000Boundary10624 screenA104000Rows10496_10624 :=
  screenA104000Block10496_10560.append screenA104000Block10560_10624

def screenA104000Rows10624_10688 : List CellEndpoint := screenA104000Rows10624_10656++screenA104000Rows10656_10688
theorem screenA104000Block10624_10688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10624 screenA104000Boundary10688 screenA104000Rows10624_10688 :=
  screenA104000Block10624_10656.append screenA104000Block10656_10688

def screenA104000Rows10688_10752 : List CellEndpoint := screenA104000Rows10688_10720++screenA104000Rows10720_10752
theorem screenA104000Block10688_10752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10688 screenA104000Boundary10752 screenA104000Rows10688_10752 :=
  screenA104000Block10688_10720.append screenA104000Block10720_10752

def screenA104000Rows10624_10752 : List CellEndpoint := screenA104000Rows10624_10688++screenA104000Rows10688_10752
theorem screenA104000Block10624_10752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10624 screenA104000Boundary10752 screenA104000Rows10624_10752 :=
  screenA104000Block10624_10688.append screenA104000Block10688_10752

def screenA104000Rows10496_10752 : List CellEndpoint := screenA104000Rows10496_10624++screenA104000Rows10624_10752
theorem screenA104000Block10496_10752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10496 screenA104000Boundary10752 screenA104000Rows10496_10752 :=
  screenA104000Block10496_10624.append screenA104000Block10624_10752

def screenA104000Rows10240_10752 : List CellEndpoint := screenA104000Rows10240_10496++screenA104000Rows10496_10752
theorem screenA104000Block10240_10752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary10240 screenA104000Boundary10752 screenA104000Rows10240_10752 :=
  screenA104000Block10240_10496.append screenA104000Block10496_10752

end V8.RealModel.ScreenGrid
