import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows11776_11808 : List CellEndpoint := [
  ⟨3245822,3552226⟩,
  ⟨3245772,3552181⟩,
  ⟨3245722,3552137⟩,
  ⟨3245671,3552092⟩,
  ⟨3245621,3552047⟩,
  ⟨3245571,3552003⟩,
  ⟨3245521,3551958⟩,
  ⟨3245471,3551913⟩,
  ⟨3245421,3551869⟩,
  ⟨3245371,3551824⟩,
  ⟨3245320,3551779⟩,
  ⟨3245270,3551735⟩,
  ⟨3245220,3551690⟩,
  ⟨3245170,3551645⟩,
  ⟨3245120,3551601⟩,
  ⟨3245070,3551556⟩,
  ⟨3245020,3551511⟩,
  ⟨3244970,3551467⟩,
  ⟨3244919,3551422⟩,
  ⟨3244869,3551378⟩,
  ⟨3244819,3551333⟩,
  ⟨3244769,3551288⟩,
  ⟨3244719,3551244⟩,
  ⟨3244669,3551199⟩,
  ⟨3244619,3551155⟩,
  ⟨3244569,3551110⟩,
  ⟨3244519,3551065⟩,
  ⟨3244469,3551021⟩,
  ⟨3244419,3550976⟩,
  ⟨3244369,3550932⟩,
  ⟨3244318,3550887⟩,
  ⟨3244268,3550842⟩
]

theorem screenA130300Block11776_11808 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11776 screenA130300Boundary11808 screenA130300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11776 screenA130300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11808_11840 : List CellEndpoint := [
  ⟨3244218,3550798⟩,
  ⟨3244168,3550753⟩,
  ⟨3244118,3550709⟩,
  ⟨3244068,3550664⟩,
  ⟨3244018,3550619⟩,
  ⟨3243968,3550575⟩,
  ⟨3243918,3550530⟩,
  ⟨3243868,3550486⟩,
  ⟨3243818,3550441⟩,
  ⟨3243768,3550397⟩,
  ⟨3243718,3550352⟩,
  ⟨3243668,3550308⟩,
  ⟨3243618,3550263⟩,
  ⟨3243568,3550219⟩,
  ⟨3243518,3550174⟩,
  ⟨3243468,3550129⟩,
  ⟨3243418,3550085⟩,
  ⟨3243368,3550040⟩,
  ⟨3243318,3549996⟩,
  ⟨3243268,3549951⟩,
  ⟨3243218,3549907⟩,
  ⟨3243168,3549862⟩,
  ⟨3243118,3549818⟩,
  ⟨3243068,3549773⟩,
  ⟨3243018,3549729⟩,
  ⟨3242968,3549684⟩,
  ⟨3242918,3549640⟩,
  ⟨3242868,3549595⟩,
  ⟨3242818,3549551⟩,
  ⟨3242768,3549506⟩,
  ⟨3242718,3549462⟩,
  ⟨3242668,3549417⟩
]

theorem screenA130300Block11808_11840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11808 screenA130300Boundary11840 screenA130300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11808 screenA130300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11840_11872 : List CellEndpoint := [
  ⟨3242618,3549373⟩,
  ⟨3242568,3549328⟩,
  ⟨3242518,3549284⟩,
  ⟨3242468,3549239⟩,
  ⟨3242418,3549195⟩,
  ⟨3242368,3549151⟩,
  ⟨3242318,3549106⟩,
  ⟨3242268,3549062⟩,
  ⟨3242219,3549017⟩,
  ⟨3242169,3548973⟩,
  ⟨3242119,3548928⟩,
  ⟨3242069,3548884⟩,
  ⟨3242019,3548839⟩,
  ⟨3241969,3548795⟩,
  ⟨3241919,3548751⟩,
  ⟨3241869,3548706⟩,
  ⟨3241819,3548662⟩,
  ⟨3241769,3548617⟩,
  ⟨3241719,3548573⟩,
  ⟨3241670,3548528⟩,
  ⟨3241620,3548484⟩,
  ⟨3241570,3548440⟩,
  ⟨3241520,3548395⟩,
  ⟨3241470,3548351⟩,
  ⟨3241420,3548306⟩,
  ⟨3241370,3548262⟩,
  ⟨3241320,3548218⟩,
  ⟨3241270,3548173⟩,
  ⟨3241221,3548129⟩,
  ⟨3241171,3548084⟩,
  ⟨3241121,3548040⟩,
  ⟨3241071,3547996⟩
]

theorem screenA130300Block11840_11872 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11840 screenA130300Boundary11872 screenA130300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11840 screenA130300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11872_11904 : List CellEndpoint := [
  ⟨3241021,3547951⟩,
  ⟨3240971,3547907⟩,
  ⟨3240921,3547863⟩,
  ⟨3240872,3547818⟩,
  ⟨3240822,3547774⟩,
  ⟨3240772,3547729⟩,
  ⟨3240722,3547685⟩,
  ⟨3240672,3547641⟩,
  ⟨3240622,3547596⟩,
  ⟨3240573,3547552⟩,
  ⟨3240523,3547508⟩,
  ⟨3240473,3547463⟩,
  ⟨3240423,3547419⟩,
  ⟨3240373,3547375⟩,
  ⟨3240323,3547330⟩,
  ⟨3240274,3547286⟩,
  ⟨3240224,3547242⟩,
  ⟨3240174,3547197⟩,
  ⟨3240124,3547153⟩,
  ⟨3240074,3547109⟩,
  ⟨3240025,3547065⟩,
  ⟨3239975,3547020⟩,
  ⟨3239925,3546976⟩,
  ⟨3239875,3546932⟩,
  ⟨3239825,3546887⟩,
  ⟨3239776,3546843⟩,
  ⟨3239726,3546799⟩,
  ⟨3239676,3546754⟩,
  ⟨3239626,3546710⟩,
  ⟨3239577,3546666⟩,
  ⟨3239527,3546622⟩,
  ⟨3239477,3546577⟩
]

theorem screenA130300Block11872_11904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11872 screenA130300Boundary11904 screenA130300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11872 screenA130300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11904_11936 : List CellEndpoint := [
  ⟨3239427,3546533⟩,
  ⟨3239378,3546489⟩,
  ⟨3239328,3546445⟩,
  ⟨3239278,3546400⟩,
  ⟨3239228,3546356⟩,
  ⟨3239179,3546312⟩,
  ⟨3239129,3546268⟩,
  ⟨3239079,3546223⟩,
  ⟨3239029,3546179⟩,
  ⟨3238980,3546135⟩,
  ⟨3238930,3546091⟩,
  ⟨3238880,3546046⟩,
  ⟨3238830,3546002⟩,
  ⟨3238781,3545958⟩,
  ⟨3238731,3545914⟩,
  ⟨3238681,3545869⟩,
  ⟨3238632,3545825⟩,
  ⟨3238582,3545781⟩,
  ⟨3238532,3545737⟩,
  ⟨3238482,3545693⟩,
  ⟨3238433,3545648⟩,
  ⟨3238383,3545604⟩,
  ⟨3238333,3545560⟩,
  ⟨3238284,3545516⟩,
  ⟨3238234,3545472⟩,
  ⟨3238184,3545427⟩,
  ⟨3238135,3545383⟩,
  ⟨3238085,3545339⟩,
  ⟨3238035,3545295⟩,
  ⟨3237986,3545251⟩,
  ⟨3237936,3545206⟩,
  ⟨3237886,3545162⟩
]

theorem screenA130300Block11904_11936 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11904 screenA130300Boundary11936 screenA130300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11904 screenA130300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11936_11968 : List CellEndpoint := [
  ⟨3237837,3545118⟩,
  ⟨3237787,3545074⟩,
  ⟨3237737,3545030⟩,
  ⟨3237688,3544986⟩,
  ⟨3237638,3544942⟩,
  ⟨3237588,3544897⟩,
  ⟨3237539,3544853⟩,
  ⟨3237489,3544809⟩,
  ⟨3237440,3544765⟩,
  ⟨3237390,3544721⟩,
  ⟨3237340,3544677⟩,
  ⟨3237291,3544633⟩,
  ⟨3237241,3544588⟩,
  ⟨3237191,3544544⟩,
  ⟨3237142,3544500⟩,
  ⟨3237092,3544456⟩,
  ⟨3237043,3544412⟩,
  ⟨3236993,3544368⟩,
  ⟨3236943,3544324⟩,
  ⟨3236894,3544280⟩,
  ⟨3236844,3544235⟩,
  ⟨3236795,3544191⟩,
  ⟨3236745,3544147⟩,
  ⟨3236696,3544103⟩,
  ⟨3236646,3544059⟩,
  ⟨3236596,3544015⟩,
  ⟨3236547,3543971⟩,
  ⟨3236497,3543927⟩,
  ⟨3236448,3543883⟩,
  ⟨3236398,3543839⟩,
  ⟨3236349,3543795⟩,
  ⟨3236299,3543751⟩
]

theorem screenA130300Block11936_11968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11936 screenA130300Boundary11968 screenA130300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11936 screenA130300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11968_12000 : List CellEndpoint := [
  ⟨3236249,3543707⟩,
  ⟨3236200,3543662⟩,
  ⟨3236150,3543618⟩,
  ⟨3236101,3543574⟩,
  ⟨3236051,3543530⟩,
  ⟨3236002,3543486⟩,
  ⟨3235952,3543442⟩,
  ⟨3235903,3543398⟩,
  ⟨3235853,3543354⟩,
  ⟨3235804,3543310⟩,
  ⟨3235754,3543266⟩,
  ⟨3235705,3543222⟩,
  ⟨3235655,3543178⟩,
  ⟨3235606,3543134⟩,
  ⟨3235556,3543090⟩,
  ⟨3235506,3543046⟩,
  ⟨3235457,3543002⟩,
  ⟨3235407,3542958⟩,
  ⟨3235358,3542914⟩,
  ⟨3235309,3542870⟩,
  ⟨3235259,3542826⟩,
  ⟨3235210,3542782⟩,
  ⟨3235160,3542738⟩,
  ⟨3235111,3542694⟩,
  ⟨3235061,3542650⟩,
  ⟨3235012,3542606⟩,
  ⟨3234962,3542562⟩,
  ⟨3234913,3542518⟩,
  ⟨3234863,3542474⟩,
  ⟨3234814,3542430⟩,
  ⟨3234764,3542386⟩,
  ⟨3234715,3542342⟩
]

theorem screenA130300Block11968_12000 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11968 screenA130300Boundary12000 screenA130300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 11968 screenA130300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12000_12032 : List CellEndpoint := [
  ⟨3234665,3542298⟩,
  ⟨3234616,3542254⟩,
  ⟨3234566,3542210⟩,
  ⟨3234517,3542166⟩,
  ⟨3234468,3542122⟩,
  ⟨3234418,3542078⟩,
  ⟨3234369,3542034⟩,
  ⟨3234319,3541991⟩,
  ⟨3234270,3541947⟩,
  ⟨3234220,3541903⟩,
  ⟨3234171,3541859⟩,
  ⟨3234121,3541815⟩,
  ⟨3234072,3541771⟩,
  ⟨3234023,3541727⟩,
  ⟨3233973,3541683⟩,
  ⟨3233924,3541639⟩,
  ⟨3233874,3541595⟩,
  ⟨3233825,3541551⟩,
  ⟨3233776,3541507⟩,
  ⟨3233726,3541463⟩,
  ⟨3233677,3541420⟩,
  ⟨3233627,3541376⟩,
  ⟨3233578,3541332⟩,
  ⟨3233529,3541288⟩,
  ⟨3233479,3541244⟩,
  ⟨3233430,3541200⟩,
  ⟨3233380,3541156⟩,
  ⟨3233331,3541112⟩,
  ⟨3233282,3541069⟩,
  ⟨3233232,3541025⟩,
  ⟨3233183,3540981⟩,
  ⟨3233134,3540937⟩
]

theorem screenA130300Block12000_12032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12000 screenA130300Boundary12032 screenA130300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12000 screenA130300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12032_12064 : List CellEndpoint := [
  ⟨3233084,3540893⟩,
  ⟨3233035,3540849⟩,
  ⟨3232985,3540805⟩,
  ⟨3232936,3540761⟩,
  ⟨3232887,3540718⟩,
  ⟨3232837,3540674⟩,
  ⟨3232788,3540630⟩,
  ⟨3232739,3540586⟩,
  ⟨3232689,3540542⟩,
  ⟨3232640,3540498⟩,
  ⟨3232591,3540455⟩,
  ⟨3232541,3540411⟩,
  ⟨3232492,3540367⟩,
  ⟨3232443,3540323⟩,
  ⟨3232393,3540279⟩,
  ⟨3232344,3540236⟩,
  ⟨3232295,3540192⟩,
  ⟨3232245,3540148⟩,
  ⟨3232196,3540104⟩,
  ⟨3232147,3540060⟩,
  ⟨3232098,3540017⟩,
  ⟨3232048,3539973⟩,
  ⟨3231999,3539929⟩,
  ⟨3231950,3539885⟩,
  ⟨3231900,3539841⟩,
  ⟨3231851,3539798⟩,
  ⟨3231802,3539754⟩,
  ⟨3231753,3539710⟩,
  ⟨3231703,3539666⟩,
  ⟨3231654,3539622⟩,
  ⟨3231605,3539579⟩,
  ⟨3231555,3539535⟩
]

theorem screenA130300Block12032_12064 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12032 screenA130300Boundary12064 screenA130300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12032 screenA130300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12064_12096 : List CellEndpoint := [
  ⟨3231506,3539491⟩,
  ⟨3231457,3539447⟩,
  ⟨3231408,3539404⟩,
  ⟨3231358,3539360⟩,
  ⟨3231309,3539316⟩,
  ⟨3231260,3539272⟩,
  ⟨3231211,3539229⟩,
  ⟨3231161,3539185⟩,
  ⟨3231112,3539141⟩,
  ⟨3231063,3539097⟩,
  ⟨3231014,3539054⟩,
  ⟨3230965,3539010⟩,
  ⟨3230915,3538966⟩,
  ⟨3230866,3538923⟩,
  ⟨3230817,3538879⟩,
  ⟨3230768,3538835⟩,
  ⟨3230718,3538791⟩,
  ⟨3230669,3538748⟩,
  ⟨3230620,3538704⟩,
  ⟨3230571,3538660⟩,
  ⟨3230522,3538617⟩,
  ⟨3230472,3538573⟩,
  ⟨3230423,3538529⟩,
  ⟨3230374,3538486⟩,
  ⟨3230325,3538442⟩,
  ⟨3230276,3538398⟩,
  ⟨3230227,3538355⟩,
  ⟨3230177,3538311⟩,
  ⟨3230128,3538267⟩,
  ⟨3230079,3538224⟩,
  ⟨3230030,3538180⟩,
  ⟨3229981,3538136⟩
]

theorem screenA130300Block12064_12096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12064 screenA130300Boundary12096 screenA130300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12064 screenA130300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12096_12128 : List CellEndpoint := [
  ⟨3229932,3538093⟩,
  ⟨3229882,3538049⟩,
  ⟨3229833,3538005⟩,
  ⟨3229784,3537962⟩,
  ⟨3229735,3537918⟩,
  ⟨3229686,3537874⟩,
  ⟨3229637,3537831⟩,
  ⟨3229587,3537787⟩,
  ⟨3229538,3537743⟩,
  ⟨3229489,3537700⟩,
  ⟨3229440,3537656⟩,
  ⟨3229391,3537613⟩,
  ⟨3229342,3537569⟩,
  ⟨3229293,3537525⟩,
  ⟨3229244,3537482⟩,
  ⟨3229194,3537438⟩,
  ⟨3229145,3537394⟩,
  ⟨3229096,3537351⟩,
  ⟨3229047,3537307⟩,
  ⟨3228998,3537264⟩,
  ⟨3228949,3537220⟩,
  ⟨3228900,3537176⟩,
  ⟨3228851,3537133⟩,
  ⟨3228802,3537089⟩,
  ⟨3228753,3537046⟩,
  ⟨3228704,3537002⟩,
  ⟨3228654,3536959⟩,
  ⟨3228605,3536915⟩,
  ⟨3228556,3536871⟩,
  ⟨3228507,3536828⟩,
  ⟨3228458,3536784⟩,
  ⟨3228409,3536741⟩
]

theorem screenA130300Block12096_12128 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12096 screenA130300Boundary12128 screenA130300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12096 screenA130300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12128_12160 : List CellEndpoint := [
  ⟨3228360,3536697⟩,
  ⟨3228311,3536654⟩,
  ⟨3228262,3536610⟩,
  ⟨3228213,3536566⟩,
  ⟨3228164,3536523⟩,
  ⟨3228115,3536479⟩,
  ⟨3228066,3536436⟩,
  ⟨3228017,3536392⟩,
  ⟨3227968,3536349⟩,
  ⟨3227919,3536305⟩,
  ⟨3227869,3536262⟩,
  ⟨3227820,3536218⟩,
  ⟨3227771,3536175⟩,
  ⟨3227722,3536131⟩,
  ⟨3227673,3536088⟩,
  ⟨3227624,3536044⟩,
  ⟨3227575,3536001⟩,
  ⟨3227526,3535957⟩,
  ⟨3227477,3535914⟩,
  ⟨3227428,3535870⟩,
  ⟨3227379,3535827⟩,
  ⟨3227330,3535783⟩,
  ⟨3227281,3535740⟩,
  ⟨3227232,3535696⟩,
  ⟨3227183,3535653⟩,
  ⟨3227134,3535609⟩,
  ⟨3227085,3535566⟩,
  ⟨3227036,3535522⟩,
  ⟨3226987,3535479⟩,
  ⟨3226938,3535435⟩,
  ⟨3226889,3535392⟩,
  ⟨3226840,3535348⟩
]

theorem screenA130300Block12128_12160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12128 screenA130300Boundary12160 screenA130300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12128 screenA130300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12160_12192 : List CellEndpoint := [
  ⟨3226791,3535305⟩,
  ⟨3226742,3535261⟩,
  ⟨3226693,3535218⟩,
  ⟨3226644,3535175⟩,
  ⟨3226596,3535131⟩,
  ⟨3226547,3535088⟩,
  ⟨3226498,3535044⟩,
  ⟨3226449,3535001⟩,
  ⟨3226400,3534957⟩,
  ⟨3226351,3534914⟩,
  ⟨3226302,3534870⟩,
  ⟨3226253,3534827⟩,
  ⟨3226204,3534784⟩,
  ⟨3226155,3534740⟩,
  ⟨3226106,3534697⟩,
  ⟨3226057,3534653⟩,
  ⟨3226008,3534610⟩,
  ⟨3225959,3534567⟩,
  ⟨3225910,3534523⟩,
  ⟨3225861,3534480⟩,
  ⟨3225813,3534436⟩,
  ⟨3225764,3534393⟩,
  ⟨3225715,3534350⟩,
  ⟨3225666,3534306⟩,
  ⟨3225617,3534263⟩,
  ⟨3225568,3534219⟩,
  ⟨3225519,3534176⟩,
  ⟨3225470,3534133⟩,
  ⟨3225421,3534089⟩,
  ⟨3225372,3534046⟩,
  ⟨3225324,3534003⟩,
  ⟨3225275,3533959⟩
]

theorem screenA130300Block12160_12192 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12160 screenA130300Boundary12192 screenA130300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12160 screenA130300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12192_12224 : List CellEndpoint := [
  ⟨3225226,3533916⟩,
  ⟨3225177,3533872⟩,
  ⟨3225128,3533829⟩,
  ⟨3225079,3533786⟩,
  ⟨3225030,3533742⟩,
  ⟨3224982,3533699⟩,
  ⟨3224933,3533656⟩,
  ⟨3224884,3533612⟩,
  ⟨3224835,3533569⟩,
  ⟨3224786,3533526⟩,
  ⟨3224737,3533482⟩,
  ⟨3224688,3533439⟩,
  ⟨3224640,3533396⟩,
  ⟨3224591,3533352⟩,
  ⟨3224542,3533309⟩,
  ⟨3224493,3533266⟩,
  ⟨3224444,3533222⟩,
  ⟨3224395,3533179⟩,
  ⟨3224347,3533136⟩,
  ⟨3224298,3533093⟩,
  ⟨3224249,3533049⟩,
  ⟨3224200,3533006⟩,
  ⟨3224151,3532963⟩,
  ⟨3224103,3532919⟩,
  ⟨3224054,3532876⟩,
  ⟨3224005,3532833⟩,
  ⟨3223956,3532790⟩,
  ⟨3223907,3532746⟩,
  ⟨3223859,3532703⟩,
  ⟨3223810,3532660⟩,
  ⟨3223761,3532616⟩,
  ⟨3223712,3532573⟩
]

theorem screenA130300Block12192_12224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12192 screenA130300Boundary12224 screenA130300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12192 screenA130300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12224_12256 : List CellEndpoint := [
  ⟨3223663,3532530⟩,
  ⟨3223615,3532487⟩,
  ⟨3223566,3532443⟩,
  ⟨3223517,3532400⟩,
  ⟨3223468,3532357⟩,
  ⟨3223420,3532314⟩,
  ⟨3223371,3532270⟩,
  ⟨3223322,3532227⟩,
  ⟨3223273,3532184⟩,
  ⟨3223225,3532141⟩,
  ⟨3223176,3532097⟩,
  ⟨3223127,3532054⟩,
  ⟨3223078,3532011⟩,
  ⟨3223030,3531968⟩,
  ⟨3222981,3531925⟩,
  ⟨3222932,3531881⟩,
  ⟨3222883,3531838⟩,
  ⟨3222835,3531795⟩,
  ⟨3222786,3531752⟩,
  ⟨3222737,3531709⟩,
  ⟨3222689,3531665⟩,
  ⟨3222640,3531622⟩,
  ⟨3222591,3531579⟩,
  ⟨3222542,3531536⟩,
  ⟨3222494,3531493⟩,
  ⟨3222445,3531449⟩,
  ⟨3222396,3531406⟩,
  ⟨3222348,3531363⟩,
  ⟨3222299,3531320⟩,
  ⟨3222250,3531277⟩,
  ⟨3222202,3531234⟩,
  ⟨3222153,3531190⟩
]

theorem screenA130300Block12224_12256 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12224 screenA130300Boundary12256 screenA130300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12224 screenA130300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12256_12288 : List CellEndpoint := [
  ⟨3222104,3531147⟩,
  ⟨3222055,3531104⟩,
  ⟨3222007,3531061⟩,
  ⟨3221958,3531018⟩,
  ⟨3221909,3530975⟩,
  ⟨3221861,3530931⟩,
  ⟨3221812,3530888⟩,
  ⟨3221763,3530845⟩,
  ⟨3221715,3530802⟩,
  ⟨3221666,3530759⟩,
  ⟨3221617,3530716⟩,
  ⟨3221569,3530673⟩,
  ⟨3221520,3530629⟩,
  ⟨3221471,3530586⟩,
  ⟨3221423,3530543⟩,
  ⟨3221374,3530500⟩,
  ⟨3221326,3530457⟩,
  ⟨3221277,3530414⟩,
  ⟨3221228,3530371⟩,
  ⟨3221180,3530328⟩,
  ⟨3221131,3530285⟩,
  ⟨3221082,3530241⟩,
  ⟨3221034,3530198⟩,
  ⟨3220985,3530155⟩,
  ⟨3220937,3530112⟩,
  ⟨3220888,3530069⟩,
  ⟨3220839,3530026⟩,
  ⟨3220791,3529983⟩,
  ⟨3220742,3529940⟩,
  ⟨3220694,3529897⟩,
  ⟨3220645,3529854⟩,
  ⟨3220596,3529811⟩
]

theorem screenA130300Block12256_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12256 screenA130300Boundary12288 screenA130300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12256 screenA130300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows11776_11840 : List CellEndpoint := screenA130300Rows11776_11808++screenA130300Rows11808_11840
theorem screenA130300Block11776_11840 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11776 screenA130300Boundary11840 screenA130300Rows11776_11840 :=
  screenA130300Block11776_11808.append screenA130300Block11808_11840

def screenA130300Rows11840_11904 : List CellEndpoint := screenA130300Rows11840_11872++screenA130300Rows11872_11904
theorem screenA130300Block11840_11904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11840 screenA130300Boundary11904 screenA130300Rows11840_11904 :=
  screenA130300Block11840_11872.append screenA130300Block11872_11904

def screenA130300Rows11776_11904 : List CellEndpoint := screenA130300Rows11776_11840++screenA130300Rows11840_11904
theorem screenA130300Block11776_11904 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11776 screenA130300Boundary11904 screenA130300Rows11776_11904 :=
  screenA130300Block11776_11840.append screenA130300Block11840_11904

def screenA130300Rows11904_11968 : List CellEndpoint := screenA130300Rows11904_11936++screenA130300Rows11936_11968
theorem screenA130300Block11904_11968 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11904 screenA130300Boundary11968 screenA130300Rows11904_11968 :=
  screenA130300Block11904_11936.append screenA130300Block11936_11968

def screenA130300Rows11968_12032 : List CellEndpoint := screenA130300Rows11968_12000++screenA130300Rows12000_12032
theorem screenA130300Block11968_12032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11968 screenA130300Boundary12032 screenA130300Rows11968_12032 :=
  screenA130300Block11968_12000.append screenA130300Block12000_12032

def screenA130300Rows11904_12032 : List CellEndpoint := screenA130300Rows11904_11968++screenA130300Rows11968_12032
theorem screenA130300Block11904_12032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11904 screenA130300Boundary12032 screenA130300Rows11904_12032 :=
  screenA130300Block11904_11968.append screenA130300Block11968_12032

def screenA130300Rows11776_12032 : List CellEndpoint := screenA130300Rows11776_11904++screenA130300Rows11904_12032
theorem screenA130300Block11776_12032 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11776 screenA130300Boundary12032 screenA130300Rows11776_12032 :=
  screenA130300Block11776_11904.append screenA130300Block11904_12032

def screenA130300Rows12032_12096 : List CellEndpoint := screenA130300Rows12032_12064++screenA130300Rows12064_12096
theorem screenA130300Block12032_12096 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12032 screenA130300Boundary12096 screenA130300Rows12032_12096 :=
  screenA130300Block12032_12064.append screenA130300Block12064_12096

def screenA130300Rows12096_12160 : List CellEndpoint := screenA130300Rows12096_12128++screenA130300Rows12128_12160
theorem screenA130300Block12096_12160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12096 screenA130300Boundary12160 screenA130300Rows12096_12160 :=
  screenA130300Block12096_12128.append screenA130300Block12128_12160

def screenA130300Rows12032_12160 : List CellEndpoint := screenA130300Rows12032_12096++screenA130300Rows12096_12160
theorem screenA130300Block12032_12160 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12032 screenA130300Boundary12160 screenA130300Rows12032_12160 :=
  screenA130300Block12032_12096.append screenA130300Block12096_12160

def screenA130300Rows12160_12224 : List CellEndpoint := screenA130300Rows12160_12192++screenA130300Rows12192_12224
theorem screenA130300Block12160_12224 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12160 screenA130300Boundary12224 screenA130300Rows12160_12224 :=
  screenA130300Block12160_12192.append screenA130300Block12192_12224

def screenA130300Rows12224_12288 : List CellEndpoint := screenA130300Rows12224_12256++screenA130300Rows12256_12288
theorem screenA130300Block12224_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12224 screenA130300Boundary12288 screenA130300Rows12224_12288 :=
  screenA130300Block12224_12256.append screenA130300Block12256_12288

def screenA130300Rows12160_12288 : List CellEndpoint := screenA130300Rows12160_12224++screenA130300Rows12224_12288
theorem screenA130300Block12160_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12160 screenA130300Boundary12288 screenA130300Rows12160_12288 :=
  screenA130300Block12160_12224.append screenA130300Block12224_12288

def screenA130300Rows12032_12288 : List CellEndpoint := screenA130300Rows12032_12160++screenA130300Rows12160_12288
theorem screenA130300Block12032_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12032 screenA130300Boundary12288 screenA130300Rows12032_12288 :=
  screenA130300Block12032_12160.append screenA130300Block12160_12288

def screenA130300Rows11776_12288 : List CellEndpoint := screenA130300Rows11776_12032++screenA130300Rows12032_12288
theorem screenA130300Block11776_12288 : GridCertificateBlock screenA130300Parameters screenA130300Boundary11776 screenA130300Boundary12288 screenA130300Rows11776_12288 :=
  screenA130300Block11776_12032.append screenA130300Block12032_12288

end V8.RealModel.ScreenGrid
