import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows06144_06176 : List CellEndpoint := [
  ⟨3615235,3890826⟩,
  ⟨3615151,3890747⟩,
  ⟨3615066,3890668⟩,
  ⟨3614982,3890589⟩,
  ⟨3614897,3890510⟩,
  ⟨3614813,3890431⟩,
  ⟨3614728,3890353⟩,
  ⟨3614644,3890274⟩,
  ⟨3614559,3890195⟩,
  ⟨3614475,3890116⟩,
  ⟨3614391,3890037⟩,
  ⟨3614306,3889958⟩,
  ⟨3614222,3889879⟩,
  ⟨3614137,3889800⟩,
  ⟨3614053,3889722⟩,
  ⟨3613969,3889643⟩,
  ⟨3613884,3889564⟩,
  ⟨3613800,3889485⟩,
  ⟨3613716,3889406⟩,
  ⟨3613631,3889328⟩,
  ⟨3613547,3889249⟩,
  ⟨3613463,3889170⟩,
  ⟨3613378,3889091⟩,
  ⟨3613294,3889013⟩,
  ⟨3613210,3888934⟩,
  ⟨3613126,3888855⟩,
  ⟨3613041,3888777⟩,
  ⟨3612957,3888698⟩,
  ⟨3612873,3888619⟩,
  ⟨3612789,3888541⟩,
  ⟨3612704,3888462⟩,
  ⟨3612620,3888383⟩
]

theorem screenA135500Block06144_06176 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary06176 screenA135500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6144 screenA135500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06176_06208 : List CellEndpoint := [
  ⟨3612536,3888305⟩,
  ⟨3612452,3888226⟩,
  ⟨3612368,3888148⟩,
  ⟨3612284,3888069⟩,
  ⟨3612200,3887990⟩,
  ⟨3612115,3887912⟩,
  ⟨3612031,3887833⟩,
  ⟨3611947,3887755⟩,
  ⟨3611863,3887676⟩,
  ⟨3611779,3887598⟩,
  ⟨3611695,3887519⟩,
  ⟨3611611,3887441⟩,
  ⟨3611527,3887362⟩,
  ⟨3611443,3887284⟩,
  ⟨3611359,3887205⟩,
  ⟨3611275,3887127⟩,
  ⟨3611191,3887048⟩,
  ⟨3611107,3886970⟩,
  ⟨3611023,3886891⟩,
  ⟨3610939,3886813⟩,
  ⟨3610855,3886735⟩,
  ⟨3610771,3886656⟩,
  ⟨3610687,3886578⟩,
  ⟨3610603,3886500⟩,
  ⟨3610520,3886421⟩,
  ⟨3610436,3886343⟩,
  ⟨3610352,3886265⟩,
  ⟨3610268,3886186⟩,
  ⟨3610184,3886108⟩,
  ⟨3610100,3886030⟩,
  ⟨3610016,3885951⟩,
  ⟨3609933,3885873⟩
]

theorem screenA135500Block06176_06208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06176 screenA135500Boundary06208 screenA135500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6176 screenA135500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06208_06240 : List CellEndpoint := [
  ⟨3609849,3885795⟩,
  ⟨3609765,3885717⟩,
  ⟨3609681,3885638⟩,
  ⟨3609598,3885560⟩,
  ⟨3609514,3885482⟩,
  ⟨3609430,3885404⟩,
  ⟨3609346,3885325⟩,
  ⟨3609263,3885247⟩,
  ⟨3609179,3885169⟩,
  ⟨3609095,3885091⟩,
  ⟨3609012,3885013⟩,
  ⟨3608928,3884935⟩,
  ⟨3608844,3884857⟩,
  ⟨3608761,3884778⟩,
  ⟨3608677,3884700⟩,
  ⟨3608593,3884622⟩,
  ⟨3608510,3884544⟩,
  ⟨3608426,3884466⟩,
  ⟨3608342,3884388⟩,
  ⟨3608259,3884310⟩,
  ⟨3608175,3884232⟩,
  ⟨3608092,3884154⟩,
  ⟨3608008,3884076⟩,
  ⟨3607925,3883998⟩,
  ⟨3607841,3883920⟩,
  ⟨3607758,3883842⟩,
  ⟨3607674,3883764⟩,
  ⟨3607591,3883686⟩,
  ⟨3607507,3883608⟩,
  ⟨3607424,3883530⟩,
  ⟨3607340,3883452⟩,
  ⟨3607257,3883374⟩
]

theorem screenA135500Block06208_06240 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06208 screenA135500Boundary06240 screenA135500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6208 screenA135500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06240_06272 : List CellEndpoint := [
  ⟨3607173,3883296⟩,
  ⟨3607090,3883218⟩,
  ⟨3607007,3883141⟩,
  ⟨3606923,3883063⟩,
  ⟨3606840,3882985⟩,
  ⟨3606756,3882907⟩,
  ⟨3606673,3882829⟩,
  ⟨3606590,3882751⟩,
  ⟨3606506,3882674⟩,
  ⟨3606423,3882596⟩,
  ⟨3606340,3882518⟩,
  ⟨3606256,3882440⟩,
  ⟨3606173,3882362⟩,
  ⟨3606090,3882285⟩,
  ⟨3606006,3882207⟩,
  ⟨3605923,3882129⟩,
  ⟨3605840,3882051⟩,
  ⟨3605757,3881974⟩,
  ⟨3605674,3881896⟩,
  ⟨3605590,3881818⟩,
  ⟨3605507,3881741⟩,
  ⟨3605424,3881663⟩,
  ⟨3605341,3881585⟩,
  ⟨3605258,3881508⟩,
  ⟨3605174,3881430⟩,
  ⟨3605091,3881352⟩,
  ⟨3605008,3881275⟩,
  ⟨3604925,3881197⟩,
  ⟨3604842,3881120⟩,
  ⟨3604759,3881042⟩,
  ⟨3604676,3880964⟩,
  ⟨3604593,3880887⟩
]

theorem screenA135500Block06240_06272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06240 screenA135500Boundary06272 screenA135500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6240 screenA135500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06272_06304 : List CellEndpoint := [
  ⟨3604510,3880809⟩,
  ⟨3604427,3880732⟩,
  ⟨3604344,3880654⟩,
  ⟨3604260,3880577⟩,
  ⟨3604177,3880499⟩,
  ⟨3604094,3880422⟩,
  ⟨3604011,3880344⟩,
  ⟨3603928,3880267⟩,
  ⟨3603846,3880189⟩,
  ⟨3603763,3880112⟩,
  ⟨3603680,3880034⟩,
  ⟨3603597,3879957⟩,
  ⟨3603514,3879879⟩,
  ⟨3603431,3879802⟩,
  ⟨3603348,3879725⟩,
  ⟨3603265,3879647⟩,
  ⟨3603182,3879570⟩,
  ⟨3603099,3879493⟩,
  ⟨3603016,3879415⟩,
  ⟨3602934,3879338⟩,
  ⟨3602851,3879260⟩,
  ⟨3602768,3879183⟩,
  ⟨3602685,3879106⟩,
  ⟨3602602,3879029⟩,
  ⟨3602519,3878951⟩,
  ⟨3602437,3878874⟩,
  ⟨3602354,3878797⟩,
  ⟨3602271,3878719⟩,
  ⟨3602188,3878642⟩,
  ⟨3602106,3878565⟩,
  ⟨3602023,3878488⟩,
  ⟨3601940,3878411⟩
]

theorem screenA135500Block06272_06304 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06272 screenA135500Boundary06304 screenA135500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6272 screenA135500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06304_06336 : List CellEndpoint := [
  ⟨3601858,3878333⟩,
  ⟨3601775,3878256⟩,
  ⟨3601692,3878179⟩,
  ⟨3601610,3878102⟩,
  ⟨3601527,3878025⟩,
  ⟨3601444,3877948⟩,
  ⟨3601362,3877870⟩,
  ⟨3601279,3877793⟩,
  ⟨3601196,3877716⟩,
  ⟨3601114,3877639⟩,
  ⟨3601031,3877562⟩,
  ⟨3600949,3877485⟩,
  ⟨3600866,3877408⟩,
  ⟨3600783,3877331⟩,
  ⟨3600701,3877254⟩,
  ⟨3600618,3877177⟩,
  ⟨3600536,3877100⟩,
  ⟨3600453,3877023⟩,
  ⟨3600371,3876946⟩,
  ⟨3600288,3876869⟩,
  ⟨3600206,3876792⟩,
  ⟨3600123,3876715⟩,
  ⟨3600041,3876638⟩,
  ⟨3599958,3876561⟩,
  ⟨3599876,3876484⟩,
  ⟨3599794,3876407⟩,
  ⟨3599711,3876330⟩,
  ⟨3599629,3876253⟩,
  ⟨3599546,3876176⟩,
  ⟨3599464,3876099⟩,
  ⟨3599382,3876022⟩,
  ⟨3599299,3875945⟩
]

theorem screenA135500Block06304_06336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06304 screenA135500Boundary06336 screenA135500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6304 screenA135500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06336_06368 : List CellEndpoint := [
  ⟨3599217,3875869⟩,
  ⟨3599135,3875792⟩,
  ⟨3599052,3875715⟩,
  ⟨3598970,3875638⟩,
  ⟨3598888,3875561⟩,
  ⟨3598805,3875484⟩,
  ⟨3598723,3875408⟩,
  ⟨3598641,3875331⟩,
  ⟨3598558,3875254⟩,
  ⟨3598476,3875177⟩,
  ⟨3598394,3875101⟩,
  ⟨3598312,3875024⟩,
  ⟨3598230,3874947⟩,
  ⟨3598147,3874870⟩,
  ⟨3598065,3874794⟩,
  ⟨3597983,3874717⟩,
  ⟨3597901,3874640⟩,
  ⟨3597819,3874564⟩,
  ⟨3597736,3874487⟩,
  ⟨3597654,3874410⟩,
  ⟨3597572,3874334⟩,
  ⟨3597490,3874257⟩,
  ⟨3597408,3874180⟩,
  ⟨3597326,3874104⟩,
  ⟨3597244,3874027⟩,
  ⟨3597162,3873951⟩,
  ⟨3597080,3873874⟩,
  ⟨3596998,3873798⟩,
  ⟨3596916,3873721⟩,
  ⟨3596834,3873644⟩,
  ⟨3596752,3873568⟩,
  ⟨3596670,3873491⟩
]

theorem screenA135500Block06336_06368 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06336 screenA135500Boundary06368 screenA135500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6336 screenA135500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06368_06400 : List CellEndpoint := [
  ⟨3596588,3873415⟩,
  ⟨3596506,3873338⟩,
  ⟨3596424,3873262⟩,
  ⟨3596342,3873185⟩,
  ⟨3596260,3873109⟩,
  ⟨3596178,3873032⟩,
  ⟨3596096,3872956⟩,
  ⟨3596014,3872880⟩,
  ⟨3595932,3872803⟩,
  ⟨3595850,3872727⟩,
  ⟨3595768,3872650⟩,
  ⟨3595686,3872574⟩,
  ⟨3595604,3872498⟩,
  ⟨3595523,3872421⟩,
  ⟨3595441,3872345⟩,
  ⟨3595359,3872268⟩,
  ⟨3595277,3872192⟩,
  ⟨3595195,3872116⟩,
  ⟨3595114,3872039⟩,
  ⟨3595032,3871963⟩,
  ⟨3594950,3871887⟩,
  ⟨3594868,3871811⟩,
  ⟨3594787,3871734⟩,
  ⟨3594705,3871658⟩,
  ⟨3594623,3871582⟩,
  ⟨3594541,3871506⟩,
  ⟨3594460,3871429⟩,
  ⟨3594378,3871353⟩,
  ⟨3594296,3871277⟩,
  ⟨3594215,3871201⟩,
  ⟨3594133,3871124⟩,
  ⟨3594051,3871048⟩
]

theorem screenA135500Block06368_06400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06368 screenA135500Boundary06400 screenA135500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6368 screenA135500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06400_06432 : List CellEndpoint := [
  ⟨3593970,3870972⟩,
  ⟨3593888,3870896⟩,
  ⟨3593806,3870820⟩,
  ⟨3593725,3870744⟩,
  ⟨3593643,3870667⟩,
  ⟨3593562,3870591⟩,
  ⟨3593480,3870515⟩,
  ⟨3593398,3870439⟩,
  ⟨3593317,3870363⟩,
  ⟨3593235,3870287⟩,
  ⟨3593154,3870211⟩,
  ⟨3593072,3870135⟩,
  ⟨3592991,3870059⟩,
  ⟨3592909,3869983⟩,
  ⟨3592828,3869907⟩,
  ⟨3592746,3869831⟩,
  ⟨3592665,3869755⟩,
  ⟨3592583,3869679⟩,
  ⟨3592502,3869603⟩,
  ⟨3592421,3869527⟩,
  ⟨3592339,3869451⟩,
  ⟨3592258,3869375⟩,
  ⟨3592176,3869299⟩,
  ⟨3592095,3869223⟩,
  ⟨3592013,3869147⟩,
  ⟨3591932,3869071⟩,
  ⟨3591851,3868995⟩,
  ⟨3591769,3868919⟩,
  ⟨3591688,3868843⟩,
  ⟨3591607,3868768⟩,
  ⟨3591525,3868692⟩,
  ⟨3591444,3868616⟩
]

theorem screenA135500Block06400_06432 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06400 screenA135500Boundary06432 screenA135500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6400 screenA135500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06432_06464 : List CellEndpoint := [
  ⟨3591363,3868540⟩,
  ⟨3591281,3868464⟩,
  ⟨3591200,3868388⟩,
  ⟨3591119,3868313⟩,
  ⟨3591038,3868237⟩,
  ⟨3590956,3868161⟩,
  ⟨3590875,3868085⟩,
  ⟨3590794,3868010⟩,
  ⟨3590713,3867934⟩,
  ⟨3590632,3867858⟩,
  ⟨3590550,3867782⟩,
  ⟨3590469,3867707⟩,
  ⟨3590388,3867631⟩,
  ⟨3590307,3867555⟩,
  ⟨3590226,3867479⟩,
  ⟨3590145,3867404⟩,
  ⟨3590063,3867328⟩,
  ⟨3589982,3867252⟩,
  ⟨3589901,3867177⟩,
  ⟨3589820,3867101⟩,
  ⟨3589739,3867026⟩,
  ⟨3589658,3866950⟩,
  ⟨3589577,3866874⟩,
  ⟨3589496,3866799⟩,
  ⟨3589415,3866723⟩,
  ⟨3589334,3866648⟩,
  ⟨3589253,3866572⟩,
  ⟨3589172,3866496⟩,
  ⟨3589091,3866421⟩,
  ⟨3589010,3866345⟩,
  ⟨3588929,3866270⟩,
  ⟨3588848,3866194⟩
]

theorem screenA135500Block06432_06464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06432 screenA135500Boundary06464 screenA135500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6432 screenA135500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06464_06496 : List CellEndpoint := [
  ⟨3588767,3866119⟩,
  ⟨3588686,3866043⟩,
  ⟨3588605,3865968⟩,
  ⟨3588524,3865892⟩,
  ⟨3588443,3865817⟩,
  ⟨3588362,3865741⟩,
  ⟨3588281,3865666⟩,
  ⟨3588200,3865591⟩,
  ⟨3588120,3865515⟩,
  ⟨3588039,3865440⟩,
  ⟨3587958,3865364⟩,
  ⟨3587877,3865289⟩,
  ⟨3587796,3865214⟩,
  ⟨3587715,3865138⟩,
  ⟨3587635,3865063⟩,
  ⟨3587554,3864987⟩,
  ⟨3587473,3864912⟩,
  ⟨3587392,3864837⟩,
  ⟨3587312,3864761⟩,
  ⟨3587231,3864686⟩,
  ⟨3587150,3864611⟩,
  ⟨3587069,3864536⟩,
  ⟨3586989,3864460⟩,
  ⟨3586908,3864385⟩,
  ⟨3586827,3864310⟩,
  ⟨3586747,3864235⟩,
  ⟨3586666,3864159⟩,
  ⟨3586585,3864084⟩,
  ⟨3586505,3864009⟩,
  ⟨3586424,3863934⟩,
  ⟨3586343,3863858⟩,
  ⟨3586263,3863783⟩
]

theorem screenA135500Block06464_06496 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06464 screenA135500Boundary06496 screenA135500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6464 screenA135500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06496_06528 : List CellEndpoint := [
  ⟨3586182,3863708⟩,
  ⟨3586101,3863633⟩,
  ⟨3586021,3863558⟩,
  ⟨3585940,3863483⟩,
  ⟨3585860,3863407⟩,
  ⟨3585779,3863332⟩,
  ⟨3585699,3863257⟩,
  ⟨3585618,3863182⟩,
  ⟨3585538,3863107⟩,
  ⟨3585457,3863032⟩,
  ⟨3585377,3862957⟩,
  ⟨3585296,3862882⟩,
  ⟨3585216,3862807⟩,
  ⟨3585135,3862732⟩,
  ⟨3585055,3862657⟩,
  ⟨3584974,3862582⟩,
  ⟨3584894,3862507⟩,
  ⟨3584813,3862432⟩,
  ⟨3584733,3862357⟩,
  ⟨3584652,3862282⟩,
  ⟨3584572,3862207⟩,
  ⟨3584492,3862132⟩,
  ⟨3584411,3862057⟩,
  ⟨3584331,3861982⟩,
  ⟨3584251,3861907⟩,
  ⟨3584170,3861832⟩,
  ⟨3584090,3861757⟩,
  ⟨3584010,3861682⟩,
  ⟨3583929,3861607⟩,
  ⟨3583849,3861532⟩,
  ⟨3583769,3861458⟩,
  ⟨3583688,3861383⟩
]

theorem screenA135500Block06496_06528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06496 screenA135500Boundary06528 screenA135500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6496 screenA135500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06528_06560 : List CellEndpoint := [
  ⟨3583608,3861308⟩,
  ⟨3583528,3861233⟩,
  ⟨3583447,3861158⟩,
  ⟨3583367,3861083⟩,
  ⟨3583287,3861009⟩,
  ⟨3583207,3860934⟩,
  ⟨3583127,3860859⟩,
  ⟨3583046,3860784⟩,
  ⟨3582966,3860709⟩,
  ⟨3582886,3860635⟩,
  ⟨3582806,3860560⟩,
  ⟨3582726,3860485⟩,
  ⟨3582645,3860411⟩,
  ⟨3582565,3860336⟩,
  ⟨3582485,3860261⟩,
  ⟨3582405,3860186⟩,
  ⟨3582325,3860112⟩,
  ⟨3582245,3860037⟩,
  ⟨3582165,3859962⟩,
  ⟨3582085,3859888⟩,
  ⟨3582005,3859813⟩,
  ⟨3581925,3859738⟩,
  ⟨3581845,3859664⟩,
  ⟨3581764,3859589⟩,
  ⟨3581684,3859515⟩,
  ⟨3581604,3859440⟩,
  ⟨3581524,3859365⟩,
  ⟨3581444,3859291⟩,
  ⟨3581364,3859216⟩,
  ⟨3581284,3859142⟩,
  ⟨3581205,3859067⟩,
  ⟨3581125,3858993⟩
]

theorem screenA135500Block06528_06560 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06528 screenA135500Boundary06560 screenA135500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6528 screenA135500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06560_06592 : List CellEndpoint := [
  ⟨3581045,3858918⟩,
  ⟨3580965,3858844⟩,
  ⟨3580885,3858769⟩,
  ⟨3580805,3858695⟩,
  ⟨3580725,3858620⟩,
  ⟨3580645,3858546⟩,
  ⟨3580565,3858471⟩,
  ⟨3580485,3858397⟩,
  ⟨3580405,3858322⟩,
  ⟨3580326,3858248⟩,
  ⟨3580246,3858173⟩,
  ⟨3580166,3858099⟩,
  ⟨3580086,3858025⟩,
  ⟨3580006,3857950⟩,
  ⟨3579927,3857876⟩,
  ⟨3579847,3857801⟩,
  ⟨3579767,3857727⟩,
  ⟨3579687,3857653⟩,
  ⟨3579607,3857578⟩,
  ⟨3579528,3857504⟩,
  ⟨3579448,3857430⟩,
  ⟨3579368,3857355⟩,
  ⟨3579289,3857281⟩,
  ⟨3579209,3857207⟩,
  ⟨3579129,3857133⟩,
  ⟨3579049,3857058⟩,
  ⟨3578970,3856984⟩,
  ⟨3578890,3856910⟩,
  ⟨3578810,3856836⟩,
  ⟨3578731,3856761⟩,
  ⟨3578651,3856687⟩,
  ⟨3578572,3856613⟩
]

theorem screenA135500Block06560_06592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06560 screenA135500Boundary06592 screenA135500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6560 screenA135500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06592_06624 : List CellEndpoint := [
  ⟨3578492,3856539⟩,
  ⟨3578412,3856464⟩,
  ⟨3578333,3856390⟩,
  ⟨3578253,3856316⟩,
  ⟨3578174,3856242⟩,
  ⟨3578094,3856168⟩,
  ⟨3578015,3856094⟩,
  ⟨3577935,3856020⟩,
  ⟨3577855,3855945⟩,
  ⟨3577776,3855871⟩,
  ⟨3577696,3855797⟩,
  ⟨3577617,3855723⟩,
  ⟨3577537,3855649⟩,
  ⟨3577458,3855575⟩,
  ⟨3577378,3855501⟩,
  ⟨3577299,3855427⟩,
  ⟨3577220,3855353⟩,
  ⟨3577140,3855279⟩,
  ⟨3577061,3855205⟩,
  ⟨3576981,3855131⟩,
  ⟨3576902,3855057⟩,
  ⟨3576822,3854983⟩,
  ⟨3576743,3854909⟩,
  ⟨3576664,3854835⟩,
  ⟨3576584,3854761⟩,
  ⟨3576505,3854687⟩,
  ⟨3576426,3854613⟩,
  ⟨3576346,3854539⟩,
  ⟨3576267,3854465⟩,
  ⟨3576188,3854391⟩,
  ⟨3576108,3854317⟩,
  ⟨3576029,3854243⟩
]

theorem screenA135500Block06592_06624 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06592 screenA135500Boundary06624 screenA135500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6592 screenA135500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06624_06656 : List CellEndpoint := [
  ⟨3575950,3854169⟩,
  ⟨3575870,3854096⟩,
  ⟨3575791,3854022⟩,
  ⟨3575712,3853948⟩,
  ⟨3575633,3853874⟩,
  ⟨3575553,3853800⟩,
  ⟨3575474,3853726⟩,
  ⟨3575395,3853653⟩,
  ⟨3575316,3853579⟩,
  ⟨3575237,3853505⟩,
  ⟨3575157,3853431⟩,
  ⟨3575078,3853357⟩,
  ⟨3574999,3853284⟩,
  ⟨3574920,3853210⟩,
  ⟨3574841,3853136⟩,
  ⟨3574762,3853062⟩,
  ⟨3574682,3852989⟩,
  ⟨3574603,3852915⟩,
  ⟨3574524,3852841⟩,
  ⟨3574445,3852767⟩,
  ⟨3574366,3852694⟩,
  ⟨3574287,3852620⟩,
  ⟨3574208,3852546⟩,
  ⟨3574129,3852473⟩,
  ⟨3574050,3852399⟩,
  ⟨3573971,3852326⟩,
  ⟨3573892,3852252⟩,
  ⟨3573813,3852178⟩,
  ⟨3573734,3852105⟩,
  ⟨3573655,3852031⟩,
  ⟨3573576,3851957⟩,
  ⟨3573497,3851884⟩
]

theorem screenA135500Block06624_06656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06624 screenA135500Boundary06656 screenA135500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 6624 screenA135500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows06144_06208 : List CellEndpoint := screenA135500Rows06144_06176++screenA135500Rows06176_06208
theorem screenA135500Block06144_06208 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary06208 screenA135500Rows06144_06208 :=
  screenA135500Block06144_06176.append screenA135500Block06176_06208

def screenA135500Rows06208_06272 : List CellEndpoint := screenA135500Rows06208_06240++screenA135500Rows06240_06272
theorem screenA135500Block06208_06272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06208 screenA135500Boundary06272 screenA135500Rows06208_06272 :=
  screenA135500Block06208_06240.append screenA135500Block06240_06272

def screenA135500Rows06144_06272 : List CellEndpoint := screenA135500Rows06144_06208++screenA135500Rows06208_06272
theorem screenA135500Block06144_06272 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary06272 screenA135500Rows06144_06272 :=
  screenA135500Block06144_06208.append screenA135500Block06208_06272

def screenA135500Rows06272_06336 : List CellEndpoint := screenA135500Rows06272_06304++screenA135500Rows06304_06336
theorem screenA135500Block06272_06336 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06272 screenA135500Boundary06336 screenA135500Rows06272_06336 :=
  screenA135500Block06272_06304.append screenA135500Block06304_06336

def screenA135500Rows06336_06400 : List CellEndpoint := screenA135500Rows06336_06368++screenA135500Rows06368_06400
theorem screenA135500Block06336_06400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06336 screenA135500Boundary06400 screenA135500Rows06336_06400 :=
  screenA135500Block06336_06368.append screenA135500Block06368_06400

def screenA135500Rows06272_06400 : List CellEndpoint := screenA135500Rows06272_06336++screenA135500Rows06336_06400
theorem screenA135500Block06272_06400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06272 screenA135500Boundary06400 screenA135500Rows06272_06400 :=
  screenA135500Block06272_06336.append screenA135500Block06336_06400

def screenA135500Rows06144_06400 : List CellEndpoint := screenA135500Rows06144_06272++screenA135500Rows06272_06400
theorem screenA135500Block06144_06400 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary06400 screenA135500Rows06144_06400 :=
  screenA135500Block06144_06272.append screenA135500Block06272_06400

def screenA135500Rows06400_06464 : List CellEndpoint := screenA135500Rows06400_06432++screenA135500Rows06432_06464
theorem screenA135500Block06400_06464 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06400 screenA135500Boundary06464 screenA135500Rows06400_06464 :=
  screenA135500Block06400_06432.append screenA135500Block06432_06464

def screenA135500Rows06464_06528 : List CellEndpoint := screenA135500Rows06464_06496++screenA135500Rows06496_06528
theorem screenA135500Block06464_06528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06464 screenA135500Boundary06528 screenA135500Rows06464_06528 :=
  screenA135500Block06464_06496.append screenA135500Block06496_06528

def screenA135500Rows06400_06528 : List CellEndpoint := screenA135500Rows06400_06464++screenA135500Rows06464_06528
theorem screenA135500Block06400_06528 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06400 screenA135500Boundary06528 screenA135500Rows06400_06528 :=
  screenA135500Block06400_06464.append screenA135500Block06464_06528

def screenA135500Rows06528_06592 : List CellEndpoint := screenA135500Rows06528_06560++screenA135500Rows06560_06592
theorem screenA135500Block06528_06592 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06528 screenA135500Boundary06592 screenA135500Rows06528_06592 :=
  screenA135500Block06528_06560.append screenA135500Block06560_06592

def screenA135500Rows06592_06656 : List CellEndpoint := screenA135500Rows06592_06624++screenA135500Rows06624_06656
theorem screenA135500Block06592_06656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06592 screenA135500Boundary06656 screenA135500Rows06592_06656 :=
  screenA135500Block06592_06624.append screenA135500Block06624_06656

def screenA135500Rows06528_06656 : List CellEndpoint := screenA135500Rows06528_06592++screenA135500Rows06592_06656
theorem screenA135500Block06528_06656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06528 screenA135500Boundary06656 screenA135500Rows06528_06656 :=
  screenA135500Block06528_06592.append screenA135500Block06592_06656

def screenA135500Rows06400_06656 : List CellEndpoint := screenA135500Rows06400_06528++screenA135500Rows06528_06656
theorem screenA135500Block06400_06656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06400 screenA135500Boundary06656 screenA135500Rows06400_06656 :=
  screenA135500Block06400_06528.append screenA135500Block06528_06656

def screenA135500Rows06144_06656 : List CellEndpoint := screenA135500Rows06144_06400++screenA135500Rows06400_06656
theorem screenA135500Block06144_06656 : GridCertificateBlock screenA135500Parameters screenA135500Boundary06144 screenA135500Boundary06656 screenA135500Rows06144_06656 :=
  screenA135500Block06144_06400.append screenA135500Block06400_06656

end V8.RealModel.ScreenGrid
