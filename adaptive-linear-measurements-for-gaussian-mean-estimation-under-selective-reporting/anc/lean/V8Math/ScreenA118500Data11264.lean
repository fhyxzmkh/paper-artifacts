import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows11264_11296 : List CellEndpoint := [
  ⟨3242047,3547296⟩,
  ⟨3241995,3547249⟩,
  ⟨3241943,3547202⟩,
  ⟨3241891,3547155⟩,
  ⟨3241839,3547109⟩,
  ⟨3241786,3547062⟩,
  ⟨3241734,3547015⟩,
  ⟨3241682,3546968⟩,
  ⟨3241630,3546922⟩,
  ⟨3241578,3546875⟩,
  ⟨3241526,3546828⟩,
  ⟨3241474,3546781⟩,
  ⟨3241422,3546735⟩,
  ⟨3241370,3546688⟩,
  ⟨3241317,3546641⟩,
  ⟨3241265,3546594⟩,
  ⟨3241213,3546548⟩,
  ⟨3241161,3546501⟩,
  ⟨3241109,3546454⟩,
  ⟨3241057,3546408⟩,
  ⟨3241005,3546361⟩,
  ⟨3240953,3546314⟩,
  ⟨3240901,3546268⟩,
  ⟨3240849,3546221⟩,
  ⟨3240797,3546174⟩,
  ⟨3240745,3546127⟩,
  ⟨3240693,3546081⟩,
  ⟨3240641,3546034⟩,
  ⟨3240588,3545987⟩,
  ⟨3240536,3545941⟩,
  ⟨3240484,3545894⟩,
  ⟨3240432,3545847⟩
]

theorem screenA118500Block11264_11296 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary11296 screenA118500Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11264 screenA118500Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11296_11328 : List CellEndpoint := [
  ⟨3240380,3545801⟩,
  ⟨3240328,3545754⟩,
  ⟨3240276,3545707⟩,
  ⟨3240224,3545661⟩,
  ⟨3240172,3545614⟩,
  ⟨3240120,3545568⟩,
  ⟨3240068,3545521⟩,
  ⟨3240016,3545474⟩,
  ⟨3239964,3545428⟩,
  ⟨3239912,3545381⟩,
  ⟨3239860,3545334⟩,
  ⟨3239808,3545288⟩,
  ⟨3239756,3545241⟩,
  ⟨3239704,3545194⟩,
  ⟨3239652,3545148⟩,
  ⟨3239600,3545101⟩,
  ⟨3239548,3545055⟩,
  ⟨3239496,3545008⟩,
  ⟨3239444,3544961⟩,
  ⟨3239392,3544915⟩,
  ⟨3239340,3544868⟩,
  ⟨3239288,3544822⟩,
  ⟨3239236,3544775⟩,
  ⟨3239184,3544729⟩,
  ⟨3239133,3544682⟩,
  ⟨3239081,3544635⟩,
  ⟨3239029,3544589⟩,
  ⟨3238977,3544542⟩,
  ⟨3238925,3544496⟩,
  ⟨3238873,3544449⟩,
  ⟨3238821,3544403⟩,
  ⟨3238769,3544356⟩
]

theorem screenA118500Block11296_11328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11296 screenA118500Boundary11328 screenA118500Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11296 screenA118500Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11328_11360 : List CellEndpoint := [
  ⟨3238717,3544310⟩,
  ⟨3238665,3544263⟩,
  ⟨3238613,3544216⟩,
  ⟨3238561,3544170⟩,
  ⟨3238509,3544123⟩,
  ⟨3238457,3544077⟩,
  ⟨3238406,3544030⟩,
  ⟨3238354,3543984⟩,
  ⟨3238302,3543937⟩,
  ⟨3238250,3543891⟩,
  ⟨3238198,3543844⟩,
  ⟨3238146,3543798⟩,
  ⟨3238094,3543751⟩,
  ⟨3238042,3543705⟩,
  ⟨3237990,3543658⟩,
  ⟨3237939,3543612⟩,
  ⟨3237887,3543565⟩,
  ⟨3237835,3543519⟩,
  ⟨3237783,3543472⟩,
  ⟨3237731,3543426⟩,
  ⟨3237679,3543379⟩,
  ⟨3237627,3543333⟩,
  ⟨3237576,3543286⟩,
  ⟨3237524,3543240⟩,
  ⟨3237472,3543193⟩,
  ⟨3237420,3543147⟩,
  ⟨3237368,3543101⟩,
  ⟨3237316,3543054⟩,
  ⟨3237265,3543008⟩,
  ⟨3237213,3542961⟩,
  ⟨3237161,3542915⟩,
  ⟨3237109,3542868⟩
]

theorem screenA118500Block11328_11360 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11328 screenA118500Boundary11360 screenA118500Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11328 screenA118500Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11360_11392 : List CellEndpoint := [
  ⟨3237057,3542822⟩,
  ⟨3237006,3542775⟩,
  ⟨3236954,3542729⟩,
  ⟨3236902,3542683⟩,
  ⟨3236850,3542636⟩,
  ⟨3236798,3542590⟩,
  ⟨3236747,3542543⟩,
  ⟨3236695,3542497⟩,
  ⟨3236643,3542451⟩,
  ⟨3236591,3542404⟩,
  ⟨3236539,3542358⟩,
  ⟨3236488,3542311⟩,
  ⟨3236436,3542265⟩,
  ⟨3236384,3542219⟩,
  ⟨3236332,3542172⟩,
  ⟨3236281,3542126⟩,
  ⟨3236229,3542079⟩,
  ⟨3236177,3542033⟩,
  ⟨3236125,3541987⟩,
  ⟨3236074,3541940⟩,
  ⟨3236022,3541894⟩,
  ⟨3235970,3541848⟩,
  ⟨3235918,3541801⟩,
  ⟨3235867,3541755⟩,
  ⟨3235815,3541709⟩,
  ⟨3235763,3541662⟩,
  ⟨3235711,3541616⟩,
  ⟨3235660,3541570⟩,
  ⟨3235608,3541523⟩,
  ⟨3235556,3541477⟩,
  ⟨3235505,3541431⟩,
  ⟨3235453,3541384⟩
]

theorem screenA118500Block11360_11392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11360 screenA118500Boundary11392 screenA118500Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11360 screenA118500Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11392_11424 : List CellEndpoint := [
  ⟨3235401,3541338⟩,
  ⟨3235350,3541292⟩,
  ⟨3235298,3541245⟩,
  ⟨3235246,3541199⟩,
  ⟨3235194,3541153⟩,
  ⟨3235143,3541106⟩,
  ⟨3235091,3541060⟩,
  ⟨3235039,3541014⟩,
  ⟨3234988,3540967⟩,
  ⟨3234936,3540921⟩,
  ⟨3234884,3540875⟩,
  ⟨3234833,3540829⟩,
  ⟨3234781,3540782⟩,
  ⟨3234729,3540736⟩,
  ⟨3234678,3540690⟩,
  ⟨3234626,3540644⟩,
  ⟨3234574,3540597⟩,
  ⟨3234523,3540551⟩,
  ⟨3234471,3540505⟩,
  ⟨3234420,3540459⟩,
  ⟨3234368,3540412⟩,
  ⟨3234316,3540366⟩,
  ⟨3234265,3540320⟩,
  ⟨3234213,3540274⟩,
  ⟨3234161,3540227⟩,
  ⟨3234110,3540181⟩,
  ⟨3234058,3540135⟩,
  ⟨3234007,3540089⟩,
  ⟨3233955,3540042⟩,
  ⟨3233903,3539996⟩,
  ⟨3233852,3539950⟩,
  ⟨3233800,3539904⟩
]

theorem screenA118500Block11392_11424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11392 screenA118500Boundary11424 screenA118500Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11392 screenA118500Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11424_11456 : List CellEndpoint := [
  ⟨3233749,3539858⟩,
  ⟨3233697,3539811⟩,
  ⟨3233645,3539765⟩,
  ⟨3233594,3539719⟩,
  ⟨3233542,3539673⟩,
  ⟨3233491,3539627⟩,
  ⟨3233439,3539580⟩,
  ⟨3233388,3539534⟩,
  ⟨3233336,3539488⟩,
  ⟨3233284,3539442⟩,
  ⟨3233233,3539396⟩,
  ⟨3233181,3539350⟩,
  ⟨3233130,3539303⟩,
  ⟨3233078,3539257⟩,
  ⟨3233027,3539211⟩,
  ⟨3232975,3539165⟩,
  ⟨3232924,3539119⟩,
  ⟨3232872,3539073⟩,
  ⟨3232821,3539026⟩,
  ⟨3232769,3538980⟩,
  ⟨3232718,3538934⟩,
  ⟨3232666,3538888⟩,
  ⟨3232615,3538842⟩,
  ⟨3232563,3538796⟩,
  ⟨3232512,3538750⟩,
  ⟨3232460,3538704⟩,
  ⟨3232409,3538657⟩,
  ⟨3232357,3538611⟩,
  ⟨3232306,3538565⟩,
  ⟨3232254,3538519⟩,
  ⟨3232203,3538473⟩,
  ⟨3232151,3538427⟩
]

theorem screenA118500Block11424_11456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11424 screenA118500Boundary11456 screenA118500Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11424 screenA118500Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11456_11488 : List CellEndpoint := [
  ⟨3232100,3538381⟩,
  ⟨3232048,3538335⟩,
  ⟨3231997,3538289⟩,
  ⟨3231945,3538243⟩,
  ⟨3231894,3538196⟩,
  ⟨3231842,3538150⟩,
  ⟨3231791,3538104⟩,
  ⟨3231739,3538058⟩,
  ⟨3231688,3538012⟩,
  ⟨3231636,3537966⟩,
  ⟨3231585,3537920⟩,
  ⟨3231534,3537874⟩,
  ⟨3231482,3537828⟩,
  ⟨3231431,3537782⟩,
  ⟨3231379,3537736⟩,
  ⟨3231328,3537690⟩,
  ⟨3231276,3537644⟩,
  ⟨3231225,3537598⟩,
  ⟨3231173,3537552⟩,
  ⟨3231122,3537506⟩,
  ⟨3231071,3537460⟩,
  ⟨3231019,3537414⟩,
  ⟨3230968,3537368⟩,
  ⟨3230916,3537322⟩,
  ⟨3230865,3537276⟩,
  ⟨3230814,3537230⟩,
  ⟨3230762,3537184⟩,
  ⟨3230711,3537138⟩,
  ⟨3230659,3537092⟩,
  ⟨3230608,3537046⟩,
  ⟨3230557,3537000⟩,
  ⟨3230505,3536954⟩
]

theorem screenA118500Block11456_11488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11456 screenA118500Boundary11488 screenA118500Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11456 screenA118500Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11488_11520 : List CellEndpoint := [
  ⟨3230454,3536908⟩,
  ⟨3230403,3536862⟩,
  ⟨3230351,3536816⟩,
  ⟨3230300,3536770⟩,
  ⟨3230248,3536724⟩,
  ⟨3230197,3536678⟩,
  ⟨3230146,3536632⟩,
  ⟨3230094,3536586⟩,
  ⟨3230043,3536540⟩,
  ⟨3229992,3536494⟩,
  ⟨3229940,3536448⟩,
  ⟨3229889,3536402⟩,
  ⟨3229838,3536356⟩,
  ⟨3229786,3536310⟩,
  ⟨3229735,3536264⟩,
  ⟨3229684,3536218⟩,
  ⟨3229632,3536172⟩,
  ⟨3229581,3536126⟩,
  ⟨3229530,3536081⟩,
  ⟨3229478,3536035⟩,
  ⟨3229427,3535989⟩,
  ⟨3229376,3535943⟩,
  ⟨3229324,3535897⟩,
  ⟨3229273,3535851⟩,
  ⟨3229222,3535805⟩,
  ⟨3229171,3535759⟩,
  ⟨3229119,3535713⟩,
  ⟨3229068,3535667⟩,
  ⟨3229017,3535622⟩,
  ⟨3228965,3535576⟩,
  ⟨3228914,3535530⟩,
  ⟨3228863,3535484⟩
]

theorem screenA118500Block11488_11520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11488 screenA118500Boundary11520 screenA118500Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11488 screenA118500Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11520_11552 : List CellEndpoint := [
  ⟨3228812,3535438⟩,
  ⟨3228760,3535392⟩,
  ⟨3228709,3535346⟩,
  ⟨3228658,3535300⟩,
  ⟨3228607,3535255⟩,
  ⟨3228555,3535209⟩,
  ⟨3228504,3535163⟩,
  ⟨3228453,3535117⟩,
  ⟨3228402,3535071⟩,
  ⟨3228350,3535025⟩,
  ⟨3228299,3534979⟩,
  ⟨3228248,3534934⟩,
  ⟨3228197,3534888⟩,
  ⟨3228145,3534842⟩,
  ⟨3228094,3534796⟩,
  ⟨3228043,3534750⟩,
  ⟨3227992,3534705⟩,
  ⟨3227941,3534659⟩,
  ⟨3227889,3534613⟩,
  ⟨3227838,3534567⟩,
  ⟨3227787,3534521⟩,
  ⟨3227736,3534475⟩,
  ⟨3227685,3534430⟩,
  ⟨3227633,3534384⟩,
  ⟨3227582,3534338⟩,
  ⟨3227531,3534292⟩,
  ⟨3227480,3534247⟩,
  ⟨3227429,3534201⟩,
  ⟨3227378,3534155⟩,
  ⟨3227326,3534109⟩,
  ⟨3227275,3534063⟩,
  ⟨3227224,3534018⟩
]

theorem screenA118500Block11520_11552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11520 screenA118500Boundary11552 screenA118500Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11520 screenA118500Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11552_11584 : List CellEndpoint := [
  ⟨3227173,3533972⟩,
  ⟨3227122,3533926⟩,
  ⟨3227071,3533880⟩,
  ⟨3227019,3533835⟩,
  ⟨3226968,3533789⟩,
  ⟨3226917,3533743⟩,
  ⟨3226866,3533697⟩,
  ⟨3226815,3533652⟩,
  ⟨3226764,3533606⟩,
  ⟨3226713,3533560⟩,
  ⟨3226661,3533514⟩,
  ⟨3226610,3533469⟩,
  ⟨3226559,3533423⟩,
  ⟨3226508,3533377⟩,
  ⟨3226457,3533332⟩,
  ⟨3226406,3533286⟩,
  ⟨3226355,3533240⟩,
  ⟨3226304,3533194⟩,
  ⟨3226253,3533149⟩,
  ⟨3226202,3533103⟩,
  ⟨3226150,3533057⟩,
  ⟨3226099,3533012⟩,
  ⟨3226048,3532966⟩,
  ⟨3225997,3532920⟩,
  ⟨3225946,3532875⟩,
  ⟨3225895,3532829⟩,
  ⟨3225844,3532783⟩,
  ⟨3225793,3532738⟩,
  ⟨3225742,3532692⟩,
  ⟨3225691,3532646⟩,
  ⟨3225640,3532601⟩,
  ⟨3225589,3532555⟩
]

theorem screenA118500Block11552_11584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11552 screenA118500Boundary11584 screenA118500Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11552 screenA118500Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11584_11616 : List CellEndpoint := [
  ⟨3225538,3532509⟩,
  ⟨3225487,3532464⟩,
  ⟨3225436,3532418⟩,
  ⟨3225384,3532372⟩,
  ⟨3225333,3532327⟩,
  ⟨3225282,3532281⟩,
  ⟨3225231,3532236⟩,
  ⟨3225180,3532190⟩,
  ⟨3225129,3532144⟩,
  ⟨3225078,3532099⟩,
  ⟨3225027,3532053⟩,
  ⟨3224976,3532007⟩,
  ⟨3224925,3531962⟩,
  ⟨3224874,3531916⟩,
  ⟨3224823,3531871⟩,
  ⟨3224772,3531825⟩,
  ⟨3224721,3531779⟩,
  ⟨3224670,3531734⟩,
  ⟨3224619,3531688⟩,
  ⟨3224568,3531643⟩,
  ⟨3224517,3531597⟩,
  ⟨3224466,3531551⟩,
  ⟨3224415,3531506⟩,
  ⟨3224364,3531460⟩,
  ⟨3224313,3531415⟩,
  ⟨3224262,3531369⟩,
  ⟨3224211,3531324⟩,
  ⟨3224160,3531278⟩,
  ⟨3224109,3531232⟩,
  ⟨3224059,3531187⟩,
  ⟨3224008,3531141⟩,
  ⟨3223957,3531096⟩
]

theorem screenA118500Block11584_11616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11584 screenA118500Boundary11616 screenA118500Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11584 screenA118500Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11616_11648 : List CellEndpoint := [
  ⟨3223906,3531050⟩,
  ⟨3223855,3531005⟩,
  ⟨3223804,3530959⟩,
  ⟨3223753,3530914⟩,
  ⟨3223702,3530868⟩,
  ⟨3223651,3530823⟩,
  ⟨3223600,3530777⟩,
  ⟨3223549,3530732⟩,
  ⟨3223498,3530686⟩,
  ⟨3223447,3530641⟩,
  ⟨3223396,3530595⟩,
  ⟨3223346,3530550⟩,
  ⟨3223295,3530504⟩,
  ⟨3223244,3530459⟩,
  ⟨3223193,3530413⟩,
  ⟨3223142,3530368⟩,
  ⟨3223091,3530322⟩,
  ⟨3223040,3530277⟩,
  ⟨3222989,3530231⟩,
  ⟨3222938,3530186⟩,
  ⟨3222887,3530140⟩,
  ⟨3222837,3530095⟩,
  ⟨3222786,3530049⟩,
  ⟨3222735,3530004⟩,
  ⟨3222684,3529958⟩,
  ⟨3222633,3529913⟩,
  ⟨3222582,3529867⟩,
  ⟨3222531,3529822⟩,
  ⟨3222481,3529776⟩,
  ⟨3222430,3529731⟩,
  ⟨3222379,3529686⟩,
  ⟨3222328,3529640⟩
]

theorem screenA118500Block11616_11648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11616 screenA118500Boundary11648 screenA118500Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11616 screenA118500Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11648_11680 : List CellEndpoint := [
  ⟨3222277,3529595⟩,
  ⟨3222226,3529549⟩,
  ⟨3222175,3529504⟩,
  ⟨3222125,3529458⟩,
  ⟨3222074,3529413⟩,
  ⟨3222023,3529368⟩,
  ⟨3221972,3529322⟩,
  ⟨3221921,3529277⟩,
  ⟨3221871,3529231⟩,
  ⟨3221820,3529186⟩,
  ⟨3221769,3529141⟩,
  ⟨3221718,3529095⟩,
  ⟨3221667,3529050⟩,
  ⟨3221617,3529004⟩,
  ⟨3221566,3528959⟩,
  ⟨3221515,3528914⟩,
  ⟨3221464,3528868⟩,
  ⟨3221413,3528823⟩,
  ⟨3221363,3528777⟩,
  ⟨3221312,3528732⟩,
  ⟨3221261,3528687⟩,
  ⟨3221210,3528641⟩,
  ⟨3221159,3528596⟩,
  ⟨3221109,3528551⟩,
  ⟨3221058,3528505⟩,
  ⟨3221007,3528460⟩,
  ⟨3220956,3528415⟩,
  ⟨3220906,3528369⟩,
  ⟨3220855,3528324⟩,
  ⟨3220804,3528279⟩,
  ⟨3220753,3528233⟩,
  ⟨3220703,3528188⟩
]

theorem screenA118500Block11648_11680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11648 screenA118500Boundary11680 screenA118500Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11648 screenA118500Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11680_11712 : List CellEndpoint := [
  ⟨3220652,3528143⟩,
  ⟨3220601,3528097⟩,
  ⟨3220550,3528052⟩,
  ⟨3220500,3528007⟩,
  ⟨3220449,3527961⟩,
  ⟨3220398,3527916⟩,
  ⟨3220348,3527871⟩,
  ⟨3220297,3527825⟩,
  ⟨3220246,3527780⟩,
  ⟨3220195,3527735⟩,
  ⟨3220145,3527690⟩,
  ⟨3220094,3527644⟩,
  ⟨3220043,3527599⟩,
  ⟨3219993,3527554⟩,
  ⟨3219942,3527508⟩,
  ⟨3219891,3527463⟩,
  ⟨3219841,3527418⟩,
  ⟨3219790,3527373⟩,
  ⟨3219739,3527327⟩,
  ⟨3219689,3527282⟩,
  ⟨3219638,3527237⟩,
  ⟨3219587,3527192⟩,
  ⟨3219537,3527146⟩,
  ⟨3219486,3527101⟩,
  ⟨3219435,3527056⟩,
  ⟨3219385,3527011⟩,
  ⟨3219334,3526965⟩,
  ⟨3219283,3526920⟩,
  ⟨3219233,3526875⟩,
  ⟨3219182,3526830⟩,
  ⟨3219131,3526784⟩,
  ⟨3219081,3526739⟩
]

theorem screenA118500Block11680_11712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11680 screenA118500Boundary11712 screenA118500Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11680 screenA118500Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11712_11744 : List CellEndpoint := [
  ⟨3219030,3526694⟩,
  ⟨3218980,3526649⟩,
  ⟨3218929,3526604⟩,
  ⟨3218878,3526558⟩,
  ⟨3218828,3526513⟩,
  ⟨3218777,3526468⟩,
  ⟨3218726,3526423⟩,
  ⟨3218676,3526378⟩,
  ⟨3218625,3526332⟩,
  ⟨3218575,3526287⟩,
  ⟨3218524,3526242⟩,
  ⟨3218473,3526197⟩,
  ⟨3218423,3526152⟩,
  ⟨3218372,3526106⟩,
  ⟨3218322,3526061⟩,
  ⟨3218271,3526016⟩,
  ⟨3218221,3525971⟩,
  ⟨3218170,3525926⟩,
  ⟨3218119,3525881⟩,
  ⟨3218069,3525835⟩,
  ⟨3218018,3525790⟩,
  ⟨3217968,3525745⟩,
  ⟨3217917,3525700⟩,
  ⟨3217867,3525655⟩,
  ⟨3217816,3525610⟩,
  ⟨3217765,3525565⟩,
  ⟨3217715,3525519⟩,
  ⟨3217664,3525474⟩,
  ⟨3217614,3525429⟩,
  ⟨3217563,3525384⟩,
  ⟨3217513,3525339⟩,
  ⟨3217462,3525294⟩
]

theorem screenA118500Block11712_11744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11712 screenA118500Boundary11744 screenA118500Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11712 screenA118500Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11744_11776 : List CellEndpoint := [
  ⟨3217412,3525249⟩,
  ⟨3217361,3525204⟩,
  ⟨3217311,3525159⟩,
  ⟨3217260,3525113⟩,
  ⟨3217210,3525068⟩,
  ⟨3217159,3525023⟩,
  ⟨3217109,3524978⟩,
  ⟨3217058,3524933⟩,
  ⟨3217008,3524888⟩,
  ⟨3216957,3524843⟩,
  ⟨3216907,3524798⟩,
  ⟨3216856,3524753⟩,
  ⟨3216806,3524708⟩,
  ⟨3216755,3524663⟩,
  ⟨3216705,3524618⟩,
  ⟨3216654,3524572⟩,
  ⟨3216604,3524527⟩,
  ⟨3216553,3524482⟩,
  ⟨3216503,3524437⟩,
  ⟨3216452,3524392⟩,
  ⟨3216402,3524347⟩,
  ⟨3216351,3524302⟩,
  ⟨3216301,3524257⟩,
  ⟨3216250,3524212⟩,
  ⟨3216200,3524167⟩,
  ⟨3216150,3524122⟩,
  ⟨3216099,3524077⟩,
  ⟨3216049,3524032⟩,
  ⟨3215998,3523987⟩,
  ⟨3215948,3523942⟩,
  ⟨3215897,3523897⟩,
  ⟨3215847,3523852⟩
]

theorem screenA118500Block11744_11776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11744 screenA118500Boundary11776 screenA118500Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 11744 screenA118500Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows11264_11328 : List CellEndpoint := screenA118500Rows11264_11296++screenA118500Rows11296_11328
theorem screenA118500Block11264_11328 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary11328 screenA118500Rows11264_11328 :=
  screenA118500Block11264_11296.append screenA118500Block11296_11328

def screenA118500Rows11328_11392 : List CellEndpoint := screenA118500Rows11328_11360++screenA118500Rows11360_11392
theorem screenA118500Block11328_11392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11328 screenA118500Boundary11392 screenA118500Rows11328_11392 :=
  screenA118500Block11328_11360.append screenA118500Block11360_11392

def screenA118500Rows11264_11392 : List CellEndpoint := screenA118500Rows11264_11328++screenA118500Rows11328_11392
theorem screenA118500Block11264_11392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary11392 screenA118500Rows11264_11392 :=
  screenA118500Block11264_11328.append screenA118500Block11328_11392

def screenA118500Rows11392_11456 : List CellEndpoint := screenA118500Rows11392_11424++screenA118500Rows11424_11456
theorem screenA118500Block11392_11456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11392 screenA118500Boundary11456 screenA118500Rows11392_11456 :=
  screenA118500Block11392_11424.append screenA118500Block11424_11456

def screenA118500Rows11456_11520 : List CellEndpoint := screenA118500Rows11456_11488++screenA118500Rows11488_11520
theorem screenA118500Block11456_11520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11456 screenA118500Boundary11520 screenA118500Rows11456_11520 :=
  screenA118500Block11456_11488.append screenA118500Block11488_11520

def screenA118500Rows11392_11520 : List CellEndpoint := screenA118500Rows11392_11456++screenA118500Rows11456_11520
theorem screenA118500Block11392_11520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11392 screenA118500Boundary11520 screenA118500Rows11392_11520 :=
  screenA118500Block11392_11456.append screenA118500Block11456_11520

def screenA118500Rows11264_11520 : List CellEndpoint := screenA118500Rows11264_11392++screenA118500Rows11392_11520
theorem screenA118500Block11264_11520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary11520 screenA118500Rows11264_11520 :=
  screenA118500Block11264_11392.append screenA118500Block11392_11520

def screenA118500Rows11520_11584 : List CellEndpoint := screenA118500Rows11520_11552++screenA118500Rows11552_11584
theorem screenA118500Block11520_11584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11520 screenA118500Boundary11584 screenA118500Rows11520_11584 :=
  screenA118500Block11520_11552.append screenA118500Block11552_11584

def screenA118500Rows11584_11648 : List CellEndpoint := screenA118500Rows11584_11616++screenA118500Rows11616_11648
theorem screenA118500Block11584_11648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11584 screenA118500Boundary11648 screenA118500Rows11584_11648 :=
  screenA118500Block11584_11616.append screenA118500Block11616_11648

def screenA118500Rows11520_11648 : List CellEndpoint := screenA118500Rows11520_11584++screenA118500Rows11584_11648
theorem screenA118500Block11520_11648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11520 screenA118500Boundary11648 screenA118500Rows11520_11648 :=
  screenA118500Block11520_11584.append screenA118500Block11584_11648

def screenA118500Rows11648_11712 : List CellEndpoint := screenA118500Rows11648_11680++screenA118500Rows11680_11712
theorem screenA118500Block11648_11712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11648 screenA118500Boundary11712 screenA118500Rows11648_11712 :=
  screenA118500Block11648_11680.append screenA118500Block11680_11712

def screenA118500Rows11712_11776 : List CellEndpoint := screenA118500Rows11712_11744++screenA118500Rows11744_11776
theorem screenA118500Block11712_11776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11712 screenA118500Boundary11776 screenA118500Rows11712_11776 :=
  screenA118500Block11712_11744.append screenA118500Block11744_11776

def screenA118500Rows11648_11776 : List CellEndpoint := screenA118500Rows11648_11712++screenA118500Rows11712_11776
theorem screenA118500Block11648_11776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11648 screenA118500Boundary11776 screenA118500Rows11648_11776 :=
  screenA118500Block11648_11712.append screenA118500Block11712_11776

def screenA118500Rows11520_11776 : List CellEndpoint := screenA118500Rows11520_11648++screenA118500Rows11648_11776
theorem screenA118500Block11520_11776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11520 screenA118500Boundary11776 screenA118500Rows11520_11776 :=
  screenA118500Block11520_11648.append screenA118500Block11648_11776

def screenA118500Rows11264_11776 : List CellEndpoint := screenA118500Rows11264_11520++screenA118500Rows11520_11776
theorem screenA118500Block11264_11776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary11264 screenA118500Boundary11776 screenA118500Rows11264_11776 :=
  screenA118500Block11264_11520.append screenA118500Block11520_11776

end V8.RealModel.ScreenGrid
