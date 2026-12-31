import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows04608_04640 : List CellEndpoint := [
  ⟨3741331,4008993⟩,
  ⟨3741222,4008890⟩,
  ⟨3741113,4008788⟩,
  ⟨3741004,4008685⟩,
  ⟨3740895,4008583⟩,
  ⟨3740786,4008480⟩,
  ⟨3740677,4008378⟩,
  ⟨3740568,4008276⟩,
  ⟨3740459,4008173⟩,
  ⟨3740350,4008071⟩,
  ⟨3740241,4007969⟩,
  ⟨3740132,4007866⟩,
  ⟨3740023,4007764⟩,
  ⟨3739914,4007662⟩,
  ⟨3739805,4007560⟩,
  ⟨3739697,4007457⟩,
  ⟨3739588,4007355⟩,
  ⟨3739479,4007253⟩,
  ⟨3739370,4007151⟩,
  ⟨3739262,4007049⟩,
  ⟨3739153,4006947⟩,
  ⟨3739044,4006844⟩,
  ⟨3738936,4006742⟩,
  ⟨3738827,4006640⟩,
  ⟨3738718,4006538⟩,
  ⟨3738610,4006436⟩,
  ⟨3738501,4006334⟩,
  ⟨3738393,4006232⟩,
  ⟨3738284,4006130⟩,
  ⟨3738176,4006028⟩,
  ⟨3738067,4005926⟩,
  ⟨3737959,4005825⟩
]

theorem screenA125000Block04608_04640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04608 screenA125000Boundary04640 screenA125000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4608 screenA125000Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04640_04672 : List CellEndpoint := [
  ⟨3737850,4005723⟩,
  ⟨3737742,4005621⟩,
  ⟨3737633,4005519⟩,
  ⟨3737525,4005417⟩,
  ⟨3737416,4005315⟩,
  ⟨3737308,4005214⟩,
  ⟨3737200,4005112⟩,
  ⟨3737091,4005010⟩,
  ⟨3736983,4004908⟩,
  ⟨3736875,4004807⟩,
  ⟨3736767,4004705⟩,
  ⟨3736658,4004603⟩,
  ⟨3736550,4004502⟩,
  ⟨3736442,4004400⟩,
  ⟨3736334,4004298⟩,
  ⟨3736226,4004197⟩,
  ⟨3736118,4004095⟩,
  ⟨3736009,4003994⟩,
  ⟨3735901,4003892⟩,
  ⟨3735793,4003791⟩,
  ⟨3735685,4003689⟩,
  ⟨3735577,4003588⟩,
  ⟨3735469,4003486⟩,
  ⟨3735361,4003385⟩,
  ⟨3735253,4003283⟩,
  ⟨3735145,4003182⟩,
  ⟨3735037,4003081⟩,
  ⟨3734930,4002979⟩,
  ⟨3734822,4002878⟩,
  ⟨3734714,4002777⟩,
  ⟨3734606,4002675⟩,
  ⟨3734498,4002574⟩
]

theorem screenA125000Block04640_04672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04640 screenA125000Boundary04672 screenA125000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4640 screenA125000Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04672_04704 : List CellEndpoint := [
  ⟨3734390,4002473⟩,
  ⟨3734283,4002371⟩,
  ⟨3734175,4002270⟩,
  ⟨3734067,4002169⟩,
  ⟨3733959,4002068⟩,
  ⟨3733852,4001967⟩,
  ⟨3733744,4001866⟩,
  ⟨3733636,4001764⟩,
  ⟨3733529,4001663⟩,
  ⟨3733421,4001562⟩,
  ⟨3733313,4001461⟩,
  ⟨3733206,4001360⟩,
  ⟨3733098,4001259⟩,
  ⟨3732991,4001158⟩,
  ⟨3732883,4001057⟩,
  ⟨3732776,4000956⟩,
  ⟨3732668,4000855⟩,
  ⟨3732561,4000754⟩,
  ⟨3732453,4000653⟩,
  ⟨3732346,4000552⟩,
  ⟨3732238,4000452⟩,
  ⟨3732131,4000351⟩,
  ⟨3732024,4000250⟩,
  ⟨3731916,4000149⟩,
  ⟨3731809,4000048⟩,
  ⟨3731702,3999947⟩,
  ⟨3731594,3999847⟩,
  ⟨3731487,3999746⟩,
  ⟨3731380,3999645⟩,
  ⟨3731273,3999545⟩,
  ⟨3731166,3999444⟩,
  ⟨3731058,3999343⟩
]

theorem screenA125000Block04672_04704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04672 screenA125000Boundary04704 screenA125000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4672 screenA125000Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04704_04736 : List CellEndpoint := [
  ⟨3730951,3999243⟩,
  ⟨3730844,3999142⟩,
  ⟨3730737,3999041⟩,
  ⟨3730630,3998941⟩,
  ⟨3730523,3998840⟩,
  ⟨3730416,3998740⟩,
  ⟨3730309,3998639⟩,
  ⟨3730202,3998539⟩,
  ⟨3730095,3998438⟩,
  ⟨3729988,3998338⟩,
  ⟨3729881,3998237⟩,
  ⟨3729774,3998137⟩,
  ⟨3729667,3998036⟩,
  ⟨3729560,3997936⟩,
  ⟨3729453,3997836⟩,
  ⟨3729346,3997735⟩,
  ⟨3729239,3997635⟩,
  ⟨3729132,3997534⟩,
  ⟨3729026,3997434⟩,
  ⟨3728919,3997334⟩,
  ⟨3728812,3997234⟩,
  ⟨3728705,3997133⟩,
  ⟨3728599,3997033⟩,
  ⟨3728492,3996933⟩,
  ⟨3728385,3996833⟩,
  ⟨3728279,3996733⟩,
  ⟨3728172,3996632⟩,
  ⟨3728065,3996532⟩,
  ⟨3727959,3996432⟩,
  ⟨3727852,3996332⟩,
  ⟨3727746,3996232⟩,
  ⟨3727639,3996132⟩
]

theorem screenA125000Block04704_04736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04704 screenA125000Boundary04736 screenA125000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4704 screenA125000Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04736_04768 : List CellEndpoint := [
  ⟨3727532,3996032⟩,
  ⟨3727426,3995932⟩,
  ⟨3727319,3995832⟩,
  ⟨3727213,3995732⟩,
  ⟨3727107,3995632⟩,
  ⟨3727000,3995532⟩,
  ⟨3726894,3995432⟩,
  ⟨3726787,3995332⟩,
  ⟨3726681,3995232⟩,
  ⟨3726575,3995132⟩,
  ⟨3726468,3995033⟩,
  ⟨3726362,3994933⟩,
  ⟨3726256,3994833⟩,
  ⟨3726149,3994733⟩,
  ⟨3726043,3994633⟩,
  ⟨3725937,3994534⟩,
  ⟨3725831,3994434⟩,
  ⟨3725724,3994334⟩,
  ⟨3725618,3994235⟩,
  ⟨3725512,3994135⟩,
  ⟨3725406,3994035⟩,
  ⟨3725300,3993936⟩,
  ⟨3725194,3993836⟩,
  ⟨3725088,3993736⟩,
  ⟨3724982,3993637⟩,
  ⟨3724876,3993537⟩,
  ⟨3724770,3993438⟩,
  ⟨3724664,3993338⟩,
  ⟨3724558,3993239⟩,
  ⟨3724452,3993139⟩,
  ⟨3724346,3993040⟩,
  ⟨3724240,3992940⟩
]

theorem screenA125000Block04736_04768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04736 screenA125000Boundary04768 screenA125000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4736 screenA125000Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04768_04800 : List CellEndpoint := [
  ⟨3724134,3992841⟩,
  ⟨3724028,3992741⟩,
  ⟨3723922,3992642⟩,
  ⟨3723816,3992542⟩,
  ⟨3723710,3992443⟩,
  ⟨3723605,3992344⟩,
  ⟨3723499,3992244⟩,
  ⟨3723393,3992145⟩,
  ⟨3723287,3992046⟩,
  ⟨3723182,3991947⟩,
  ⟨3723076,3991847⟩,
  ⟨3722970,3991748⟩,
  ⟨3722865,3991649⟩,
  ⟨3722759,3991550⟩,
  ⟨3722653,3991451⟩,
  ⟨3722548,3991351⟩,
  ⟨3722442,3991252⟩,
  ⟨3722337,3991153⟩,
  ⟨3722231,3991054⟩,
  ⟨3722125,3990955⟩,
  ⟨3722020,3990856⟩,
  ⟨3721914,3990757⟩,
  ⟨3721809,3990658⟩,
  ⟨3721703,3990559⟩,
  ⟨3721598,3990460⟩,
  ⟨3721493,3990361⟩,
  ⟨3721387,3990262⟩,
  ⟨3721282,3990163⟩,
  ⟨3721176,3990064⟩,
  ⟨3721071,3989965⟩,
  ⟨3720966,3989866⟩,
  ⟨3720861,3989767⟩
]

theorem screenA125000Block04768_04800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04768 screenA125000Boundary04800 screenA125000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4768 screenA125000Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04800_04832 : List CellEndpoint := [
  ⟨3720755,3989669⟩,
  ⟨3720650,3989570⟩,
  ⟨3720545,3989471⟩,
  ⟨3720439,3989372⟩,
  ⟨3720334,3989273⟩,
  ⟨3720229,3989175⟩,
  ⟨3720124,3989076⟩,
  ⟨3720019,3988977⟩,
  ⟨3719914,3988878⟩,
  ⟨3719808,3988780⟩,
  ⟨3719703,3988681⟩,
  ⟨3719598,3988582⟩,
  ⟨3719493,3988484⟩,
  ⟨3719388,3988385⟩,
  ⟨3719283,3988287⟩,
  ⟨3719178,3988188⟩,
  ⟨3719073,3988089⟩,
  ⟨3718968,3987991⟩,
  ⟨3718863,3987892⟩,
  ⟨3718758,3987794⟩,
  ⟨3718653,3987695⟩,
  ⟨3718549,3987597⟩,
  ⟨3718444,3987499⟩,
  ⟨3718339,3987400⟩,
  ⟨3718234,3987302⟩,
  ⟨3718129,3987203⟩,
  ⟨3718024,3987105⟩,
  ⟨3717920,3987007⟩,
  ⟨3717815,3986908⟩,
  ⟨3717710,3986810⟩,
  ⟨3717605,3986712⟩,
  ⟨3717501,3986613⟩
]

theorem screenA125000Block04800_04832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04800 screenA125000Boundary04832 screenA125000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4800 screenA125000Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04832_04864 : List CellEndpoint := [
  ⟨3717396,3986515⟩,
  ⟨3717291,3986417⟩,
  ⟨3717187,3986319⟩,
  ⟨3717082,3986220⟩,
  ⟨3716978,3986122⟩,
  ⟨3716873,3986024⟩,
  ⟨3716768,3985926⟩,
  ⟨3716664,3985828⟩,
  ⟨3716559,3985730⟩,
  ⟨3716455,3985632⟩,
  ⟨3716350,3985534⟩,
  ⟨3716246,3985435⟩,
  ⟨3716141,3985337⟩,
  ⟨3716037,3985239⟩,
  ⟨3715933,3985141⟩,
  ⟨3715828,3985043⟩,
  ⟨3715724,3984945⟩,
  ⟨3715619,3984847⟩,
  ⟨3715515,3984750⟩,
  ⟨3715411,3984652⟩,
  ⟨3715307,3984554⟩,
  ⟨3715202,3984456⟩,
  ⟨3715098,3984358⟩,
  ⟨3714994,3984260⟩,
  ⟨3714890,3984162⟩,
  ⟨3714785,3984065⟩,
  ⟨3714681,3983967⟩,
  ⟨3714577,3983869⟩,
  ⟨3714473,3983771⟩,
  ⟨3714369,3983673⟩,
  ⟨3714265,3983576⟩,
  ⟨3714161,3983478⟩
]

theorem screenA125000Block04832_04864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04832 screenA125000Boundary04864 screenA125000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4832 screenA125000Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04864_04896 : List CellEndpoint := [
  ⟨3714056,3983380⟩,
  ⟨3713952,3983283⟩,
  ⟨3713848,3983185⟩,
  ⟨3713744,3983087⟩,
  ⟨3713640,3982990⟩,
  ⟨3713536,3982892⟩,
  ⟨3713432,3982795⟩,
  ⟨3713328,3982697⟩,
  ⟨3713225,3982600⟩,
  ⟨3713121,3982502⟩,
  ⟨3713017,3982405⟩,
  ⟨3712913,3982307⟩,
  ⟨3712809,3982210⟩,
  ⟨3712705,3982112⟩,
  ⟨3712601,3982015⟩,
  ⟨3712498,3981917⟩,
  ⟨3712394,3981820⟩,
  ⟨3712290,3981722⟩,
  ⟨3712186,3981625⟩,
  ⟨3712083,3981528⟩,
  ⟨3711979,3981430⟩,
  ⟨3711875,3981333⟩,
  ⟨3711772,3981236⟩,
  ⟨3711668,3981139⟩,
  ⟨3711564,3981041⟩,
  ⟨3711461,3980944⟩,
  ⟨3711357,3980847⟩,
  ⟨3711253,3980750⟩,
  ⟨3711150,3980652⟩,
  ⟨3711046,3980555⟩,
  ⟨3710943,3980458⟩,
  ⟨3710839,3980361⟩
]

theorem screenA125000Block04864_04896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04864 screenA125000Boundary04896 screenA125000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4864 screenA125000Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04896_04928 : List CellEndpoint := [
  ⟨3710736,3980264⟩,
  ⟨3710632,3980167⟩,
  ⟨3710529,3980070⟩,
  ⟨3710426,3979973⟩,
  ⟨3710322,3979876⟩,
  ⟨3710219,3979779⟩,
  ⟨3710115,3979682⟩,
  ⟨3710012,3979585⟩,
  ⟨3709909,3979488⟩,
  ⟨3709805,3979391⟩,
  ⟨3709702,3979294⟩,
  ⟨3709599,3979197⟩,
  ⟨3709496,3979100⟩,
  ⟨3709392,3979003⟩,
  ⟨3709289,3978906⟩,
  ⟨3709186,3978809⟩,
  ⟨3709083,3978713⟩,
  ⟨3708979,3978616⟩,
  ⟨3708876,3978519⟩,
  ⟨3708773,3978422⟩,
  ⟨3708670,3978325⟩,
  ⟨3708567,3978229⟩,
  ⟨3708464,3978132⟩,
  ⟨3708361,3978035⟩,
  ⟨3708258,3977939⟩,
  ⟨3708155,3977842⟩,
  ⟨3708052,3977745⟩,
  ⟨3707949,3977649⟩,
  ⟨3707846,3977552⟩,
  ⟨3707743,3977455⟩,
  ⟨3707640,3977359⟩,
  ⟨3707537,3977262⟩
]

theorem screenA125000Block04896_04928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04896 screenA125000Boundary04928 screenA125000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4896 screenA125000Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04928_04960 : List CellEndpoint := [
  ⟨3707434,3977166⟩,
  ⟨3707331,3977069⟩,
  ⟨3707228,3976973⟩,
  ⟨3707126,3976876⟩,
  ⟨3707023,3976780⟩,
  ⟨3706920,3976683⟩,
  ⟨3706817,3976587⟩,
  ⟨3706714,3976490⟩,
  ⟨3706612,3976394⟩,
  ⟨3706509,3976297⟩,
  ⟨3706406,3976201⟩,
  ⟨3706304,3976105⟩,
  ⟨3706201,3976008⟩,
  ⟨3706098,3975912⟩,
  ⟨3705996,3975816⟩,
  ⟨3705893,3975719⟩,
  ⟨3705790,3975623⟩,
  ⟨3705688,3975527⟩,
  ⟨3705585,3975431⟩,
  ⟨3705483,3975334⟩,
  ⟨3705380,3975238⟩,
  ⟨3705278,3975142⟩,
  ⟨3705175,3975046⟩,
  ⟨3705073,3974950⟩,
  ⟨3704970,3974854⟩,
  ⟨3704868,3974758⟩,
  ⟨3704765,3974661⟩,
  ⟨3704663,3974565⟩,
  ⟨3704560,3974469⟩,
  ⟨3704458,3974373⟩,
  ⟨3704356,3974277⟩,
  ⟨3704253,3974181⟩
]

theorem screenA125000Block04928_04960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04928 screenA125000Boundary04960 screenA125000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4928 screenA125000Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04960_04992 : List CellEndpoint := [
  ⟨3704151,3974085⟩,
  ⟨3704049,3973989⟩,
  ⟨3703947,3973893⟩,
  ⟨3703844,3973797⟩,
  ⟨3703742,3973701⟩,
  ⟨3703640,3973606⟩,
  ⟨3703538,3973510⟩,
  ⟨3703435,3973414⟩,
  ⟨3703333,3973318⟩,
  ⟨3703231,3973222⟩,
  ⟨3703129,3973126⟩,
  ⟨3703027,3973030⟩,
  ⟨3702925,3972935⟩,
  ⟨3702823,3972839⟩,
  ⟨3702721,3972743⟩,
  ⟨3702619,3972647⟩,
  ⟨3702517,3972552⟩,
  ⟨3702415,3972456⟩,
  ⟨3702313,3972360⟩,
  ⟨3702211,3972265⟩,
  ⟨3702109,3972169⟩,
  ⟨3702007,3972073⟩,
  ⟨3701905,3971978⟩,
  ⟨3701803,3971882⟩,
  ⟨3701701,3971787⟩,
  ⟨3701599,3971691⟩,
  ⟨3701497,3971595⟩,
  ⟨3701395,3971500⟩,
  ⟨3701294,3971404⟩,
  ⟨3701192,3971309⟩,
  ⟨3701090,3971213⟩,
  ⟨3700988,3971118⟩
]

theorem screenA125000Block04960_04992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04960 screenA125000Boundary04992 screenA125000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4960 screenA125000Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04992_05024 : List CellEndpoint := [
  ⟨3700887,3971022⟩,
  ⟨3700785,3970927⟩,
  ⟨3700683,3970832⟩,
  ⟨3700581,3970736⟩,
  ⟨3700480,3970641⟩,
  ⟨3700378,3970546⟩,
  ⟨3700276,3970450⟩,
  ⟨3700175,3970355⟩,
  ⟨3700073,3970260⟩,
  ⟨3699972,3970164⟩,
  ⟨3699870,3970069⟩,
  ⟨3699768,3969974⟩,
  ⟨3699667,3969878⟩,
  ⟨3699565,3969783⟩,
  ⟨3699464,3969688⟩,
  ⟨3699362,3969593⟩,
  ⟨3699261,3969498⟩,
  ⟨3699160,3969403⟩,
  ⟨3699058,3969307⟩,
  ⟨3698957,3969212⟩,
  ⟨3698855,3969117⟩,
  ⟨3698754,3969022⟩,
  ⟨3698653,3968927⟩,
  ⟨3698551,3968832⟩,
  ⟨3698450,3968737⟩,
  ⟨3698349,3968642⟩,
  ⟨3698247,3968547⟩,
  ⟨3698146,3968452⟩,
  ⟨3698045,3968357⟩,
  ⟨3697944,3968262⟩,
  ⟨3697842,3968167⟩,
  ⟨3697741,3968072⟩
]

theorem screenA125000Block04992_05024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04992 screenA125000Boundary05024 screenA125000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 4992 screenA125000Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05024_05056 : List CellEndpoint := [
  ⟨3697640,3967977⟩,
  ⟨3697539,3967882⟩,
  ⟨3697438,3967787⟩,
  ⟨3697337,3967693⟩,
  ⟨3697235,3967598⟩,
  ⟨3697134,3967503⟩,
  ⟨3697033,3967408⟩,
  ⟨3696932,3967313⟩,
  ⟨3696831,3967219⟩,
  ⟨3696730,3967124⟩,
  ⟨3696629,3967029⟩,
  ⟨3696528,3966934⟩,
  ⟨3696427,3966840⟩,
  ⟨3696326,3966745⟩,
  ⟨3696225,3966650⟩,
  ⟨3696124,3966556⟩,
  ⟨3696024,3966461⟩,
  ⟨3695923,3966366⟩,
  ⟨3695822,3966272⟩,
  ⟨3695721,3966177⟩,
  ⟨3695620,3966083⟩,
  ⟨3695519,3965988⟩,
  ⟨3695419,3965894⟩,
  ⟨3695318,3965799⟩,
  ⟨3695217,3965705⟩,
  ⟨3695116,3965610⟩,
  ⟨3695016,3965516⟩,
  ⟨3694915,3965421⟩,
  ⟨3694814,3965327⟩,
  ⟨3694713,3965232⟩,
  ⟨3694613,3965138⟩,
  ⟨3694512,3965044⟩
]

theorem screenA125000Block05024_05056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05024 screenA125000Boundary05056 screenA125000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5024 screenA125000Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05056_05088 : List CellEndpoint := [
  ⟨3694412,3964949⟩,
  ⟨3694311,3964855⟩,
  ⟨3694210,3964761⟩,
  ⟨3694110,3964666⟩,
  ⟨3694009,3964572⟩,
  ⟨3693909,3964478⟩,
  ⟨3693808,3964383⟩,
  ⟨3693708,3964289⟩,
  ⟨3693607,3964195⟩,
  ⟨3693507,3964101⟩,
  ⟨3693406,3964006⟩,
  ⟨3693306,3963912⟩,
  ⟨3693206,3963818⟩,
  ⟨3693105,3963724⟩,
  ⟨3693005,3963630⟩,
  ⟨3692904,3963536⟩,
  ⟨3692804,3963442⟩,
  ⟨3692704,3963347⟩,
  ⟨3692603,3963253⟩,
  ⟨3692503,3963159⟩,
  ⟨3692403,3963065⟩,
  ⟨3692303,3962971⟩,
  ⟨3692202,3962877⟩,
  ⟨3692102,3962783⟩,
  ⟨3692002,3962689⟩,
  ⟨3691902,3962595⟩,
  ⟨3691802,3962501⟩,
  ⟨3691701,3962408⟩,
  ⟨3691601,3962314⟩,
  ⟨3691501,3962220⟩,
  ⟨3691401,3962126⟩,
  ⟨3691301,3962032⟩
]

theorem screenA125000Block05056_05088 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05056 screenA125000Boundary05088 screenA125000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5056 screenA125000Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows05088_05120 : List CellEndpoint := [
  ⟨3691201,3961938⟩,
  ⟨3691101,3961844⟩,
  ⟨3691001,3961751⟩,
  ⟨3690901,3961657⟩,
  ⟨3690801,3961563⟩,
  ⟨3690701,3961469⟩,
  ⟨3690601,3961376⟩,
  ⟨3690501,3961282⟩,
  ⟨3690401,3961188⟩,
  ⟨3690301,3961094⟩,
  ⟨3690201,3961001⟩,
  ⟨3690101,3960907⟩,
  ⟨3690001,3960813⟩,
  ⟨3689902,3960720⟩,
  ⟨3689802,3960626⟩,
  ⟨3689702,3960533⟩,
  ⟨3689602,3960439⟩,
  ⟨3689502,3960345⟩,
  ⟨3689403,3960252⟩,
  ⟨3689303,3960158⟩,
  ⟨3689203,3960065⟩,
  ⟨3689103,3959971⟩,
  ⟨3689004,3959878⟩,
  ⟨3688904,3959784⟩,
  ⟨3688804,3959691⟩,
  ⟨3688705,3959598⟩,
  ⟨3688605,3959504⟩,
  ⟨3688505,3959411⟩,
  ⟨3688406,3959317⟩,
  ⟨3688306,3959224⟩,
  ⟨3688207,3959131⟩,
  ⟨3688107,3959037⟩
]

theorem screenA125000Block05088_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05088 screenA125000Boundary05120 screenA125000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 5088 screenA125000Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows04608_04672 : List CellEndpoint := screenA125000Rows04608_04640++screenA125000Rows04640_04672
theorem screenA125000Block04608_04672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04608 screenA125000Boundary04672 screenA125000Rows04608_04672 :=
  screenA125000Block04608_04640.append screenA125000Block04640_04672

def screenA125000Rows04672_04736 : List CellEndpoint := screenA125000Rows04672_04704++screenA125000Rows04704_04736
theorem screenA125000Block04672_04736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04672 screenA125000Boundary04736 screenA125000Rows04672_04736 :=
  screenA125000Block04672_04704.append screenA125000Block04704_04736

def screenA125000Rows04608_04736 : List CellEndpoint := screenA125000Rows04608_04672++screenA125000Rows04672_04736
theorem screenA125000Block04608_04736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04608 screenA125000Boundary04736 screenA125000Rows04608_04736 :=
  screenA125000Block04608_04672.append screenA125000Block04672_04736

def screenA125000Rows04736_04800 : List CellEndpoint := screenA125000Rows04736_04768++screenA125000Rows04768_04800
theorem screenA125000Block04736_04800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04736 screenA125000Boundary04800 screenA125000Rows04736_04800 :=
  screenA125000Block04736_04768.append screenA125000Block04768_04800

def screenA125000Rows04800_04864 : List CellEndpoint := screenA125000Rows04800_04832++screenA125000Rows04832_04864
theorem screenA125000Block04800_04864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04800 screenA125000Boundary04864 screenA125000Rows04800_04864 :=
  screenA125000Block04800_04832.append screenA125000Block04832_04864

def screenA125000Rows04736_04864 : List CellEndpoint := screenA125000Rows04736_04800++screenA125000Rows04800_04864
theorem screenA125000Block04736_04864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04736 screenA125000Boundary04864 screenA125000Rows04736_04864 :=
  screenA125000Block04736_04800.append screenA125000Block04800_04864

def screenA125000Rows04608_04864 : List CellEndpoint := screenA125000Rows04608_04736++screenA125000Rows04736_04864
theorem screenA125000Block04608_04864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04608 screenA125000Boundary04864 screenA125000Rows04608_04864 :=
  screenA125000Block04608_04736.append screenA125000Block04736_04864

def screenA125000Rows04864_04928 : List CellEndpoint := screenA125000Rows04864_04896++screenA125000Rows04896_04928
theorem screenA125000Block04864_04928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04864 screenA125000Boundary04928 screenA125000Rows04864_04928 :=
  screenA125000Block04864_04896.append screenA125000Block04896_04928

def screenA125000Rows04928_04992 : List CellEndpoint := screenA125000Rows04928_04960++screenA125000Rows04960_04992
theorem screenA125000Block04928_04992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04928 screenA125000Boundary04992 screenA125000Rows04928_04992 :=
  screenA125000Block04928_04960.append screenA125000Block04960_04992

def screenA125000Rows04864_04992 : List CellEndpoint := screenA125000Rows04864_04928++screenA125000Rows04928_04992
theorem screenA125000Block04864_04992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04864 screenA125000Boundary04992 screenA125000Rows04864_04992 :=
  screenA125000Block04864_04928.append screenA125000Block04928_04992

def screenA125000Rows04992_05056 : List CellEndpoint := screenA125000Rows04992_05024++screenA125000Rows05024_05056
theorem screenA125000Block04992_05056 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04992 screenA125000Boundary05056 screenA125000Rows04992_05056 :=
  screenA125000Block04992_05024.append screenA125000Block05024_05056

def screenA125000Rows05056_05120 : List CellEndpoint := screenA125000Rows05056_05088++screenA125000Rows05088_05120
theorem screenA125000Block05056_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary05056 screenA125000Boundary05120 screenA125000Rows05056_05120 :=
  screenA125000Block05056_05088.append screenA125000Block05088_05120

def screenA125000Rows04992_05120 : List CellEndpoint := screenA125000Rows04992_05056++screenA125000Rows05056_05120
theorem screenA125000Block04992_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04992 screenA125000Boundary05120 screenA125000Rows04992_05120 :=
  screenA125000Block04992_05056.append screenA125000Block05056_05120

def screenA125000Rows04864_05120 : List CellEndpoint := screenA125000Rows04864_04992++screenA125000Rows04992_05120
theorem screenA125000Block04864_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04864 screenA125000Boundary05120 screenA125000Rows04864_05120 :=
  screenA125000Block04864_04992.append screenA125000Block04992_05120

def screenA125000Rows04608_05120 : List CellEndpoint := screenA125000Rows04608_04864++screenA125000Rows04864_05120
theorem screenA125000Block04608_05120 : GridCertificateBlock screenA125000Parameters screenA125000Boundary04608 screenA125000Boundary05120 screenA125000Rows04608_05120 :=
  screenA125000Block04608_04864.append screenA125000Block04864_05120

end V8.RealModel.ScreenGrid
