import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows08704_08736 : List CellEndpoint := [
  ⟨3486308,3771437⟩,
  ⟨3486246,3771380⟩,
  ⟨3486184,3771322⟩,
  ⟨3486121,3771265⟩,
  ⟨3486059,3771208⟩,
  ⟨3485997,3771150⟩,
  ⟨3485935,3771093⟩,
  ⟨3485873,3771036⟩,
  ⟨3485810,3770979⟩,
  ⟨3485748,3770921⟩,
  ⟨3485686,3770864⟩,
  ⟨3485624,3770807⟩,
  ⟨3485562,3770749⟩,
  ⟨3485499,3770692⟩,
  ⟨3485437,3770635⟩,
  ⟨3485375,3770578⟩,
  ⟨3485313,3770521⟩,
  ⟨3485251,3770463⟩,
  ⟨3485189,3770406⟩,
  ⟨3485126,3770349⟩,
  ⟨3485064,3770292⟩,
  ⟨3485002,3770234⟩,
  ⟨3484940,3770177⟩,
  ⟨3484878,3770120⟩,
  ⟨3484816,3770063⟩,
  ⟨3484754,3770006⟩,
  ⟨3484692,3769948⟩,
  ⟨3484630,3769891⟩,
  ⟨3484567,3769834⟩,
  ⟨3484505,3769777⟩,
  ⟨3484443,3769720⟩,
  ⟨3484381,3769663⟩
]

theorem screenA165100Block08704_08736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08704 screenA165100Boundary08736 screenA165100Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8704 screenA165100Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08736_08768 : List CellEndpoint := [
  ⟨3484319,3769605⟩,
  ⟨3484257,3769548⟩,
  ⟨3484195,3769491⟩,
  ⟨3484133,3769434⟩,
  ⟨3484071,3769377⟩,
  ⟨3484009,3769320⟩,
  ⟨3483947,3769263⟩,
  ⟨3483885,3769206⟩,
  ⟨3483823,3769149⟩,
  ⟨3483761,3769091⟩,
  ⟨3483699,3769034⟩,
  ⟨3483637,3768977⟩,
  ⟨3483575,3768920⟩,
  ⟨3483513,3768863⟩,
  ⟨3483451,3768806⟩,
  ⟨3483389,3768749⟩,
  ⟨3483327,3768692⟩,
  ⟨3483265,3768635⟩,
  ⟨3483203,3768578⟩,
  ⟨3483141,3768521⟩,
  ⟨3483079,3768464⟩,
  ⟨3483017,3768407⟩,
  ⟨3482955,3768350⟩,
  ⟨3482893,3768293⟩,
  ⟨3482831,3768236⟩,
  ⟨3482769,3768179⟩,
  ⟨3482708,3768122⟩,
  ⟨3482646,3768065⟩,
  ⟨3482584,3768008⟩,
  ⟨3482522,3767951⟩,
  ⟨3482460,3767894⟩,
  ⟨3482398,3767837⟩
]

theorem screenA165100Block08736_08768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08736 screenA165100Boundary08768 screenA165100Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8736 screenA165100Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08768_08800 : List CellEndpoint := [
  ⟨3482336,3767780⟩,
  ⟨3482274,3767723⟩,
  ⟨3482212,3767666⟩,
  ⟨3482150,3767609⟩,
  ⟨3482089,3767552⟩,
  ⟨3482027,3767495⟩,
  ⟨3481965,3767438⟩,
  ⟨3481903,3767381⟩,
  ⟨3481841,3767324⟩,
  ⟨3481779,3767267⟩,
  ⟨3481718,3767211⟩,
  ⟨3481656,3767154⟩,
  ⟨3481594,3767097⟩,
  ⟨3481532,3767040⟩,
  ⟨3481470,3766983⟩,
  ⟨3481409,3766926⟩,
  ⟨3481347,3766869⟩,
  ⟨3481285,3766812⟩,
  ⟨3481223,3766756⟩,
  ⟨3481161,3766699⟩,
  ⟨3481100,3766642⟩,
  ⟨3481038,3766585⟩,
  ⟨3480976,3766528⟩,
  ⟨3480914,3766471⟩,
  ⟨3480853,3766415⟩,
  ⟨3480791,3766358⟩,
  ⟨3480729,3766301⟩,
  ⟨3480667,3766244⟩,
  ⟨3480606,3766187⟩,
  ⟨3480544,3766131⟩,
  ⟨3480482,3766074⟩,
  ⟨3480420,3766017⟩
]

theorem screenA165100Block08768_08800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08768 screenA165100Boundary08800 screenA165100Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8768 screenA165100Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08800_08832 : List CellEndpoint := [
  ⟨3480359,3765960⟩,
  ⟨3480297,3765903⟩,
  ⟨3480235,3765847⟩,
  ⟨3480174,3765790⟩,
  ⟨3480112,3765733⟩,
  ⟨3480050,3765676⟩,
  ⟨3479989,3765620⟩,
  ⟨3479927,3765563⟩,
  ⟨3479865,3765506⟩,
  ⟨3479804,3765449⟩,
  ⟨3479742,3765393⟩,
  ⟨3479680,3765336⟩,
  ⟨3479619,3765279⟩,
  ⟨3479557,3765223⟩,
  ⟨3479496,3765166⟩,
  ⟨3479434,3765109⟩,
  ⟨3479372,3765052⟩,
  ⟨3479311,3764996⟩,
  ⟨3479249,3764939⟩,
  ⟨3479188,3764882⟩,
  ⟨3479126,3764826⟩,
  ⟨3479064,3764769⟩,
  ⟨3479003,3764712⟩,
  ⟨3478941,3764656⟩,
  ⟨3478880,3764599⟩,
  ⟨3478818,3764543⟩,
  ⟨3478757,3764486⟩,
  ⟨3478695,3764429⟩,
  ⟨3478633,3764373⟩,
  ⟨3478572,3764316⟩,
  ⟨3478510,3764259⟩,
  ⟨3478449,3764203⟩
]

theorem screenA165100Block08800_08832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08800 screenA165100Boundary08832 screenA165100Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8800 screenA165100Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08832_08864 : List CellEndpoint := [
  ⟨3478387,3764146⟩,
  ⟨3478326,3764090⟩,
  ⟨3478264,3764033⟩,
  ⟨3478203,3763976⟩,
  ⟨3478141,3763920⟩,
  ⟨3478080,3763863⟩,
  ⟨3478018,3763807⟩,
  ⟨3477957,3763750⟩,
  ⟨3477895,3763694⟩,
  ⟨3477834,3763637⟩,
  ⟨3477772,3763581⟩,
  ⟨3477711,3763524⟩,
  ⟨3477650,3763468⟩,
  ⟨3477588,3763411⟩,
  ⟨3477527,3763354⟩,
  ⟨3477465,3763298⟩,
  ⟨3477404,3763241⟩,
  ⟨3477342,3763185⟩,
  ⟨3477281,3763128⟩,
  ⟨3477220,3763072⟩,
  ⟨3477158,3763015⟩,
  ⟨3477097,3762959⟩,
  ⟨3477035,3762903⟩,
  ⟨3476974,3762846⟩,
  ⟨3476913,3762790⟩,
  ⟨3476851,3762733⟩,
  ⟨3476790,3762677⟩,
  ⟨3476728,3762620⟩,
  ⟨3476667,3762564⟩,
  ⟨3476606,3762507⟩,
  ⟨3476544,3762451⟩,
  ⟨3476483,3762395⟩
]

theorem screenA165100Block08832_08864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08832 screenA165100Boundary08864 screenA165100Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8832 screenA165100Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08864_08896 : List CellEndpoint := [
  ⟨3476422,3762338⟩,
  ⟨3476360,3762282⟩,
  ⟨3476299,3762225⟩,
  ⟨3476238,3762169⟩,
  ⟨3476176,3762112⟩,
  ⟨3476115,3762056⟩,
  ⟨3476054,3762000⟩,
  ⟨3475993,3761943⟩,
  ⟨3475931,3761887⟩,
  ⟨3475870,3761831⟩,
  ⟨3475809,3761774⟩,
  ⟨3475747,3761718⟩,
  ⟨3475686,3761662⟩,
  ⟨3475625,3761605⟩,
  ⟨3475564,3761549⟩,
  ⟨3475502,3761493⟩,
  ⟨3475441,3761436⟩,
  ⟨3475380,3761380⟩,
  ⟨3475319,3761324⟩,
  ⟨3475257,3761267⟩,
  ⟨3475196,3761211⟩,
  ⟨3475135,3761155⟩,
  ⟨3475074,3761098⟩,
  ⟨3475013,3761042⟩,
  ⟨3474951,3760986⟩,
  ⟨3474890,3760930⟩,
  ⟨3474829,3760873⟩,
  ⟨3474768,3760817⟩,
  ⟨3474707,3760761⟩,
  ⟨3474646,3760704⟩,
  ⟨3474584,3760648⟩,
  ⟨3474523,3760592⟩
]

theorem screenA165100Block08864_08896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08864 screenA165100Boundary08896 screenA165100Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8864 screenA165100Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08896_08928 : List CellEndpoint := [
  ⟨3474462,3760536⟩,
  ⟨3474401,3760479⟩,
  ⟨3474340,3760423⟩,
  ⟨3474279,3760367⟩,
  ⟨3474217,3760311⟩,
  ⟨3474156,3760255⟩,
  ⟨3474095,3760198⟩,
  ⟨3474034,3760142⟩,
  ⟨3473973,3760086⟩,
  ⟨3473912,3760030⟩,
  ⟨3473851,3759974⟩,
  ⟨3473790,3759917⟩,
  ⟨3473729,3759861⟩,
  ⟨3473667,3759805⟩,
  ⟨3473606,3759749⟩,
  ⟨3473545,3759693⟩,
  ⟨3473484,3759637⟩,
  ⟨3473423,3759581⟩,
  ⟨3473362,3759524⟩,
  ⟨3473301,3759468⟩,
  ⟨3473240,3759412⟩,
  ⟨3473179,3759356⟩,
  ⟨3473118,3759300⟩,
  ⟨3473057,3759244⟩,
  ⟨3472996,3759188⟩,
  ⟨3472935,3759132⟩,
  ⟨3472874,3759075⟩,
  ⟨3472813,3759019⟩,
  ⟨3472752,3758963⟩,
  ⟨3472691,3758907⟩,
  ⟨3472630,3758851⟩,
  ⟨3472569,3758795⟩
]

theorem screenA165100Block08896_08928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08896 screenA165100Boundary08928 screenA165100Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8896 screenA165100Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08928_08960 : List CellEndpoint := [
  ⟨3472508,3758739⟩,
  ⟨3472447,3758683⟩,
  ⟨3472386,3758627⟩,
  ⟨3472325,3758571⟩,
  ⟨3472264,3758515⟩,
  ⟨3472203,3758459⟩,
  ⟨3472142,3758403⟩,
  ⟨3472081,3758347⟩,
  ⟨3472020,3758291⟩,
  ⟨3471959,3758235⟩,
  ⟨3471898,3758179⟩,
  ⟨3471837,3758123⟩,
  ⟨3471776,3758067⟩,
  ⟨3471715,3758011⟩,
  ⟨3471655,3757955⟩,
  ⟨3471594,3757899⟩,
  ⟨3471533,3757843⟩,
  ⟨3471472,3757787⟩,
  ⟨3471411,3757731⟩,
  ⟨3471350,3757675⟩,
  ⟨3471289,3757619⟩,
  ⟨3471228,3757563⟩,
  ⟨3471167,3757507⟩,
  ⟨3471107,3757451⟩,
  ⟨3471046,3757395⟩,
  ⟨3470985,3757339⟩,
  ⟨3470924,3757283⟩,
  ⟨3470863,3757227⟩,
  ⟨3470802,3757172⟩,
  ⟨3470742,3757116⟩,
  ⟨3470681,3757060⟩,
  ⟨3470620,3757004⟩
]

theorem screenA165100Block08928_08960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08928 screenA165100Boundary08960 screenA165100Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8928 screenA165100Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08960_08992 : List CellEndpoint := [
  ⟨3470559,3756948⟩,
  ⟨3470498,3756892⟩,
  ⟨3470438,3756836⟩,
  ⟨3470377,3756780⟩,
  ⟨3470316,3756725⟩,
  ⟨3470255,3756669⟩,
  ⟨3470194,3756613⟩,
  ⟨3470134,3756557⟩,
  ⟨3470073,3756501⟩,
  ⟨3470012,3756445⟩,
  ⟨3469951,3756389⟩,
  ⟨3469891,3756334⟩,
  ⟨3469830,3756278⟩,
  ⟨3469769,3756222⟩,
  ⟨3469708,3756166⟩,
  ⟨3469648,3756110⟩,
  ⟨3469587,3756055⟩,
  ⟨3469526,3755999⟩,
  ⟨3469466,3755943⟩,
  ⟨3469405,3755887⟩,
  ⟨3469344,3755831⟩,
  ⟨3469284,3755776⟩,
  ⟨3469223,3755720⟩,
  ⟨3469162,3755664⟩,
  ⟨3469102,3755608⟩,
  ⟨3469041,3755553⟩,
  ⟨3468980,3755497⟩,
  ⟨3468920,3755441⟩,
  ⟨3468859,3755386⟩,
  ⟨3468798,3755330⟩,
  ⟨3468738,3755274⟩,
  ⟨3468677,3755218⟩
]

theorem screenA165100Block08960_08992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08960 screenA165100Boundary08992 screenA165100Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8960 screenA165100Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08992_09024 : List CellEndpoint := [
  ⟨3468616,3755163⟩,
  ⟨3468556,3755107⟩,
  ⟨3468495,3755051⟩,
  ⟨3468435,3754996⟩,
  ⟨3468374,3754940⟩,
  ⟨3468313,3754884⟩,
  ⟨3468253,3754828⟩,
  ⟨3468192,3754773⟩,
  ⟨3468132,3754717⟩,
  ⟨3468071,3754662⟩,
  ⟨3468010,3754606⟩,
  ⟨3467950,3754550⟩,
  ⟨3467889,3754495⟩,
  ⟨3467829,3754439⟩,
  ⟨3467768,3754383⟩,
  ⟨3467708,3754328⟩,
  ⟨3467647,3754272⟩,
  ⟨3467587,3754216⟩,
  ⟨3467526,3754161⟩,
  ⟨3467466,3754105⟩,
  ⟨3467405,3754050⟩,
  ⟨3467345,3753994⟩,
  ⟨3467284,3753938⟩,
  ⟨3467224,3753883⟩,
  ⟨3467163,3753827⟩,
  ⟨3467102,3753772⟩,
  ⟨3467042,3753716⟩,
  ⟨3466982,3753661⟩,
  ⟨3466921,3753605⟩,
  ⟨3466861,3753549⟩,
  ⟨3466800,3753494⟩,
  ⟨3466740,3753438⟩
]

theorem screenA165100Block08992_09024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08992 screenA165100Boundary09024 screenA165100Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 8992 screenA165100Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09024_09056 : List CellEndpoint := [
  ⟨3466679,3753383⟩,
  ⟨3466619,3753327⟩,
  ⟨3466558,3753272⟩,
  ⟨3466498,3753216⟩,
  ⟨3466437,3753161⟩,
  ⟨3466377,3753105⟩,
  ⟨3466317,3753050⟩,
  ⟨3466256,3752994⟩,
  ⟨3466196,3752939⟩,
  ⟨3466135,3752883⟩,
  ⟨3466075,3752828⟩,
  ⟨3466014,3752772⟩,
  ⟨3465954,3752717⟩,
  ⟨3465894,3752661⟩,
  ⟨3465833,3752606⟩,
  ⟨3465773,3752550⟩,
  ⟨3465713,3752495⟩,
  ⟨3465652,3752440⟩,
  ⟨3465592,3752384⟩,
  ⟨3465531,3752329⟩,
  ⟨3465471,3752273⟩,
  ⟨3465411,3752218⟩,
  ⟨3465350,3752162⟩,
  ⟨3465290,3752107⟩,
  ⟨3465230,3752052⟩,
  ⟨3465169,3751996⟩,
  ⟨3465109,3751941⟩,
  ⟨3465049,3751885⟩,
  ⟨3464988,3751830⟩,
  ⟨3464928,3751775⟩,
  ⟨3464868,3751719⟩,
  ⟨3464808,3751664⟩
]

theorem screenA165100Block09024_09056 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09024 screenA165100Boundary09056 screenA165100Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9024 screenA165100Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09056_09088 : List CellEndpoint := [
  ⟨3464747,3751609⟩,
  ⟨3464687,3751553⟩,
  ⟨3464627,3751498⟩,
  ⟨3464566,3751443⟩,
  ⟨3464506,3751387⟩,
  ⟨3464446,3751332⟩,
  ⟨3464386,3751277⟩,
  ⟨3464325,3751221⟩,
  ⟨3464265,3751166⟩,
  ⟨3464205,3751111⟩,
  ⟨3464145,3751055⟩,
  ⟨3464085,3751000⟩,
  ⟨3464024,3750945⟩,
  ⟨3463964,3750889⟩,
  ⟨3463904,3750834⟩,
  ⟨3463844,3750779⟩,
  ⟨3463783,3750724⟩,
  ⟨3463723,3750668⟩,
  ⟨3463663,3750613⟩,
  ⟨3463603,3750558⟩,
  ⟨3463543,3750502⟩,
  ⟨3463483,3750447⟩,
  ⟨3463422,3750392⟩,
  ⟨3463362,3750337⟩,
  ⟨3463302,3750282⟩,
  ⟨3463242,3750226⟩,
  ⟨3463182,3750171⟩,
  ⟨3463122,3750116⟩,
  ⟨3463062,3750061⟩,
  ⟨3463001,3750005⟩,
  ⟨3462941,3749950⟩,
  ⟨3462881,3749895⟩
]

theorem screenA165100Block09056_09088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09056 screenA165100Boundary09088 screenA165100Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9056 screenA165100Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09088_09120 : List CellEndpoint := [
  ⟨3462821,3749840⟩,
  ⟨3462761,3749785⟩,
  ⟨3462701,3749729⟩,
  ⟨3462641,3749674⟩,
  ⟨3462581,3749619⟩,
  ⟨3462521,3749564⟩,
  ⟨3462461,3749509⟩,
  ⟨3462400,3749454⟩,
  ⟨3462340,3749399⟩,
  ⟨3462280,3749343⟩,
  ⟨3462220,3749288⟩,
  ⟨3462160,3749233⟩,
  ⟨3462100,3749178⟩,
  ⟨3462040,3749123⟩,
  ⟨3461980,3749068⟩,
  ⟨3461920,3749013⟩,
  ⟨3461860,3748958⟩,
  ⟨3461800,3748902⟩,
  ⟨3461740,3748847⟩,
  ⟨3461680,3748792⟩,
  ⟨3461620,3748737⟩,
  ⟨3461560,3748682⟩,
  ⟨3461500,3748627⟩,
  ⟨3461440,3748572⟩,
  ⟨3461380,3748517⟩,
  ⟨3461320,3748462⟩,
  ⟨3461260,3748407⟩,
  ⟨3461200,3748352⟩,
  ⟨3461140,3748297⟩,
  ⟨3461080,3748242⟩,
  ⟨3461020,3748187⟩,
  ⟨3460960,3748132⟩
]

theorem screenA165100Block09088_09120 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09088 screenA165100Boundary09120 screenA165100Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9088 screenA165100Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09120_09152 : List CellEndpoint := [
  ⟨3460900,3748077⟩,
  ⟨3460841,3748022⟩,
  ⟨3460781,3747967⟩,
  ⟨3460721,3747912⟩,
  ⟨3460661,3747857⟩,
  ⟨3460601,3747802⟩,
  ⟨3460541,3747747⟩,
  ⟨3460481,3747692⟩,
  ⟨3460421,3747637⟩,
  ⟨3460361,3747582⟩,
  ⟨3460301,3747527⟩,
  ⟨3460241,3747472⟩,
  ⟨3460182,3747417⟩,
  ⟨3460122,3747362⟩,
  ⟨3460062,3747307⟩,
  ⟨3460002,3747252⟩,
  ⟨3459942,3747197⟩,
  ⟨3459882,3747142⟩,
  ⟨3459822,3747087⟩,
  ⟨3459762,3747032⟩,
  ⟨3459703,3746977⟩,
  ⟨3459643,3746922⟩,
  ⟨3459583,3746868⟩,
  ⟨3459523,3746813⟩,
  ⟨3459463,3746758⟩,
  ⟨3459403,3746703⟩,
  ⟨3459344,3746648⟩,
  ⟨3459284,3746593⟩,
  ⟨3459224,3746538⟩,
  ⟨3459164,3746483⟩,
  ⟨3459104,3746428⟩,
  ⟨3459045,3746374⟩
]

theorem screenA165100Block09120_09152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09120 screenA165100Boundary09152 screenA165100Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9120 screenA165100Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09152_09184 : List CellEndpoint := [
  ⟨3458985,3746319⟩,
  ⟨3458925,3746264⟩,
  ⟨3458865,3746209⟩,
  ⟨3458806,3746154⟩,
  ⟨3458746,3746099⟩,
  ⟨3458686,3746045⟩,
  ⟨3458626,3745990⟩,
  ⟨3458567,3745935⟩,
  ⟨3458507,3745880⟩,
  ⟨3458447,3745825⟩,
  ⟨3458387,3745771⟩,
  ⟨3458328,3745716⟩,
  ⟨3458268,3745661⟩,
  ⟨3458208,3745606⟩,
  ⟨3458149,3745551⟩,
  ⟨3458089,3745497⟩,
  ⟨3458029,3745442⟩,
  ⟨3457970,3745387⟩,
  ⟨3457910,3745332⟩,
  ⟨3457850,3745278⟩,
  ⟨3457791,3745223⟩,
  ⟨3457731,3745168⟩,
  ⟨3457671,3745113⟩,
  ⟨3457612,3745059⟩,
  ⟨3457552,3745004⟩,
  ⟨3457492,3744949⟩,
  ⟨3457433,3744895⟩,
  ⟨3457373,3744840⟩,
  ⟨3457313,3744785⟩,
  ⟨3457254,3744730⟩,
  ⟨3457194,3744676⟩,
  ⟨3457135,3744621⟩
]

theorem screenA165100Block09152_09184 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09152 screenA165100Boundary09184 screenA165100Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9152 screenA165100Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows09184_09216 : List CellEndpoint := [
  ⟨3457075,3744566⟩,
  ⟨3457015,3744512⟩,
  ⟨3456956,3744457⟩,
  ⟨3456896,3744402⟩,
  ⟨3456837,3744348⟩,
  ⟨3456777,3744293⟩,
  ⟨3456717,3744238⟩,
  ⟨3456658,3744184⟩,
  ⟨3456598,3744129⟩,
  ⟨3456539,3744074⟩,
  ⟨3456479,3744020⟩,
  ⟨3456420,3743965⟩,
  ⟨3456360,3743911⟩,
  ⟨3456301,3743856⟩,
  ⟨3456241,3743801⟩,
  ⟨3456182,3743747⟩,
  ⟨3456122,3743692⟩,
  ⟨3456063,3743638⟩,
  ⟨3456003,3743583⟩,
  ⟨3455944,3743528⟩,
  ⟨3455884,3743474⟩,
  ⟨3455825,3743419⟩,
  ⟨3455765,3743365⟩,
  ⟨3455706,3743310⟩,
  ⟨3455646,3743256⟩,
  ⟨3455587,3743201⟩,
  ⟨3455527,3743146⟩,
  ⟨3455468,3743092⟩,
  ⟨3455408,3743037⟩,
  ⟨3455349,3742983⟩,
  ⟨3455289,3742928⟩,
  ⟨3455230,3742874⟩
]

theorem screenA165100Block09184_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09184 screenA165100Boundary09216 screenA165100Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 9184 screenA165100Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows08704_08768 : List CellEndpoint := screenA165100Rows08704_08736++screenA165100Rows08736_08768
theorem screenA165100Block08704_08768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08704 screenA165100Boundary08768 screenA165100Rows08704_08768 :=
  screenA165100Block08704_08736.append screenA165100Block08736_08768

def screenA165100Rows08768_08832 : List CellEndpoint := screenA165100Rows08768_08800++screenA165100Rows08800_08832
theorem screenA165100Block08768_08832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08768 screenA165100Boundary08832 screenA165100Rows08768_08832 :=
  screenA165100Block08768_08800.append screenA165100Block08800_08832

def screenA165100Rows08704_08832 : List CellEndpoint := screenA165100Rows08704_08768++screenA165100Rows08768_08832
theorem screenA165100Block08704_08832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08704 screenA165100Boundary08832 screenA165100Rows08704_08832 :=
  screenA165100Block08704_08768.append screenA165100Block08768_08832

def screenA165100Rows08832_08896 : List CellEndpoint := screenA165100Rows08832_08864++screenA165100Rows08864_08896
theorem screenA165100Block08832_08896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08832 screenA165100Boundary08896 screenA165100Rows08832_08896 :=
  screenA165100Block08832_08864.append screenA165100Block08864_08896

def screenA165100Rows08896_08960 : List CellEndpoint := screenA165100Rows08896_08928++screenA165100Rows08928_08960
theorem screenA165100Block08896_08960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08896 screenA165100Boundary08960 screenA165100Rows08896_08960 :=
  screenA165100Block08896_08928.append screenA165100Block08928_08960

def screenA165100Rows08832_08960 : List CellEndpoint := screenA165100Rows08832_08896++screenA165100Rows08896_08960
theorem screenA165100Block08832_08960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08832 screenA165100Boundary08960 screenA165100Rows08832_08960 :=
  screenA165100Block08832_08896.append screenA165100Block08896_08960

def screenA165100Rows08704_08960 : List CellEndpoint := screenA165100Rows08704_08832++screenA165100Rows08832_08960
theorem screenA165100Block08704_08960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08704 screenA165100Boundary08960 screenA165100Rows08704_08960 :=
  screenA165100Block08704_08832.append screenA165100Block08832_08960

def screenA165100Rows08960_09024 : List CellEndpoint := screenA165100Rows08960_08992++screenA165100Rows08992_09024
theorem screenA165100Block08960_09024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08960 screenA165100Boundary09024 screenA165100Rows08960_09024 :=
  screenA165100Block08960_08992.append screenA165100Block08992_09024

def screenA165100Rows09024_09088 : List CellEndpoint := screenA165100Rows09024_09056++screenA165100Rows09056_09088
theorem screenA165100Block09024_09088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09024 screenA165100Boundary09088 screenA165100Rows09024_09088 :=
  screenA165100Block09024_09056.append screenA165100Block09056_09088

def screenA165100Rows08960_09088 : List CellEndpoint := screenA165100Rows08960_09024++screenA165100Rows09024_09088
theorem screenA165100Block08960_09088 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08960 screenA165100Boundary09088 screenA165100Rows08960_09088 :=
  screenA165100Block08960_09024.append screenA165100Block09024_09088

def screenA165100Rows09088_09152 : List CellEndpoint := screenA165100Rows09088_09120++screenA165100Rows09120_09152
theorem screenA165100Block09088_09152 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09088 screenA165100Boundary09152 screenA165100Rows09088_09152 :=
  screenA165100Block09088_09120.append screenA165100Block09120_09152

def screenA165100Rows09152_09216 : List CellEndpoint := screenA165100Rows09152_09184++screenA165100Rows09184_09216
theorem screenA165100Block09152_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09152 screenA165100Boundary09216 screenA165100Rows09152_09216 :=
  screenA165100Block09152_09184.append screenA165100Block09184_09216

def screenA165100Rows09088_09216 : List CellEndpoint := screenA165100Rows09088_09152++screenA165100Rows09152_09216
theorem screenA165100Block09088_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary09088 screenA165100Boundary09216 screenA165100Rows09088_09216 :=
  screenA165100Block09088_09152.append screenA165100Block09152_09216

def screenA165100Rows08960_09216 : List CellEndpoint := screenA165100Rows08960_09088++screenA165100Rows09088_09216
theorem screenA165100Block08960_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08960 screenA165100Boundary09216 screenA165100Rows08960_09216 :=
  screenA165100Block08960_09088.append screenA165100Block09088_09216

def screenA165100Rows08704_09216 : List CellEndpoint := screenA165100Rows08704_08960++screenA165100Rows08960_09216
theorem screenA165100Block08704_09216 : GridCertificateBlock screenA165100Parameters screenA165100Boundary08704 screenA165100Boundary09216 screenA165100Rows08704_09216 :=
  screenA165100Block08704_08960.append screenA165100Block08960_09216

end V8.RealModel.ScreenGrid
