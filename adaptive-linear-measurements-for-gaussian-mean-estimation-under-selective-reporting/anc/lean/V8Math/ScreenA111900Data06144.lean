import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows06144_06176 : List CellEndpoint := [
  ⟨3561474,3840522⟩,
  ⟨3561389,3840442⟩,
  ⟨3561303,3840362⟩,
  ⟨3561217,3840282⟩,
  ⟨3561132,3840202⟩,
  ⟨3561046,3840123⟩,
  ⟨3560960,3840043⟩,
  ⟨3560875,3839963⟩,
  ⟨3560789,3839883⟩,
  ⟨3560704,3839803⟩,
  ⟨3560618,3839724⟩,
  ⟨3560532,3839644⟩,
  ⟨3560447,3839564⟩,
  ⟨3560361,3839484⟩,
  ⟨3560276,3839404⟩,
  ⟨3560190,3839325⟩,
  ⟨3560105,3839245⟩,
  ⟨3560019,3839165⟩,
  ⟨3559934,3839086⟩,
  ⟨3559848,3839006⟩,
  ⟨3559763,3838926⟩,
  ⟨3559678,3838847⟩,
  ⟨3559592,3838767⟩,
  ⟨3559507,3838687⟩,
  ⟨3559421,3838608⟩,
  ⟨3559336,3838528⟩,
  ⟨3559251,3838448⟩,
  ⟨3559165,3838369⟩,
  ⟨3559080,3838289⟩,
  ⟨3558995,3838210⟩,
  ⟨3558909,3838130⟩,
  ⟨3558824,3838050⟩
]

theorem screenA111900Block06144_06176 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06144 screenA111900Boundary06176 screenA111900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6144 screenA111900Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06176_06208 : List CellEndpoint := [
  ⟨3558739,3837971⟩,
  ⟨3558653,3837891⟩,
  ⟨3558568,3837812⟩,
  ⟨3558483,3837732⟩,
  ⟨3558398,3837653⟩,
  ⟨3558312,3837573⟩,
  ⟨3558227,3837494⟩,
  ⟨3558142,3837414⟩,
  ⟨3558057,3837335⟩,
  ⟨3557971,3837256⟩,
  ⟨3557886,3837176⟩,
  ⟨3557801,3837097⟩,
  ⟨3557716,3837017⟩,
  ⟨3557631,3836938⟩,
  ⟨3557546,3836858⟩,
  ⟨3557460,3836779⟩,
  ⟨3557375,3836700⟩,
  ⟨3557290,3836620⟩,
  ⟨3557205,3836541⟩,
  ⟨3557120,3836462⟩,
  ⟨3557035,3836382⟩,
  ⟨3556950,3836303⟩,
  ⟨3556865,3836224⟩,
  ⟨3556780,3836145⟩,
  ⟨3556695,3836065⟩,
  ⟨3556610,3835986⟩,
  ⟨3556525,3835907⟩,
  ⟨3556440,3835828⟩,
  ⟨3556355,3835748⟩,
  ⟨3556270,3835669⟩,
  ⟨3556185,3835590⟩,
  ⟨3556100,3835511⟩
]

theorem screenA111900Block06176_06208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06176 screenA111900Boundary06208 screenA111900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6176 screenA111900Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06208_06240 : List CellEndpoint := [
  ⟨3556015,3835431⟩,
  ⟨3555930,3835352⟩,
  ⟨3555845,3835273⟩,
  ⟨3555760,3835194⟩,
  ⟨3555675,3835115⟩,
  ⟨3555591,3835036⟩,
  ⟨3555506,3834957⟩,
  ⟨3555421,3834878⟩,
  ⟨3555336,3834798⟩,
  ⟨3555251,3834719⟩,
  ⟨3555166,3834640⟩,
  ⟨3555082,3834561⟩,
  ⟨3554997,3834482⟩,
  ⟨3554912,3834403⟩,
  ⟨3554827,3834324⟩,
  ⟨3554742,3834245⟩,
  ⟨3554658,3834166⟩,
  ⟨3554573,3834087⟩,
  ⟨3554488,3834008⟩,
  ⟨3554404,3833929⟩,
  ⟨3554319,3833850⟩,
  ⟨3554234,3833771⟩,
  ⟨3554150,3833692⟩,
  ⟨3554065,3833613⟩,
  ⟨3553980,3833535⟩,
  ⟨3553896,3833456⟩,
  ⟨3553811,3833377⟩,
  ⟨3553726,3833298⟩,
  ⟨3553642,3833219⟩,
  ⟨3553557,3833140⟩,
  ⟨3553473,3833061⟩,
  ⟨3553388,3832982⟩
]

theorem screenA111900Block06208_06240 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06208 screenA111900Boundary06240 screenA111900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6208 screenA111900Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06240_06272 : List CellEndpoint := [
  ⟨3553303,3832904⟩,
  ⟨3553219,3832825⟩,
  ⟨3553134,3832746⟩,
  ⟨3553050,3832667⟩,
  ⟨3552965,3832588⟩,
  ⟨3552881,3832510⟩,
  ⟨3552796,3832431⟩,
  ⟨3552712,3832352⟩,
  ⟨3552627,3832273⟩,
  ⟨3552543,3832195⟩,
  ⟨3552459,3832116⟩,
  ⟨3552374,3832037⟩,
  ⟨3552290,3831959⟩,
  ⟨3552205,3831880⟩,
  ⟨3552121,3831801⟩,
  ⟨3552037,3831723⟩,
  ⟨3551952,3831644⟩,
  ⟨3551868,3831565⟩,
  ⟨3551783,3831487⟩,
  ⟨3551699,3831408⟩,
  ⟨3551615,3831330⟩,
  ⟨3551530,3831251⟩,
  ⟨3551446,3831172⟩,
  ⟨3551362,3831094⟩,
  ⟨3551278,3831015⟩,
  ⟨3551193,3830937⟩,
  ⟨3551109,3830858⟩,
  ⟨3551025,3830780⟩,
  ⟨3550941,3830701⟩,
  ⟨3550856,3830623⟩,
  ⟨3550772,3830544⟩,
  ⟨3550688,3830466⟩
]

theorem screenA111900Block06240_06272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06240 screenA111900Boundary06272 screenA111900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6240 screenA111900Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06272_06304 : List CellEndpoint := [
  ⟨3550604,3830387⟩,
  ⟨3550520,3830309⟩,
  ⟨3550435,3830230⟩,
  ⟨3550351,3830152⟩,
  ⟨3550267,3830073⟩,
  ⟨3550183,3829995⟩,
  ⟨3550099,3829917⟩,
  ⟨3550015,3829838⟩,
  ⟨3549931,3829760⟩,
  ⟨3549846,3829681⟩,
  ⟨3549762,3829603⟩,
  ⟨3549678,3829525⟩,
  ⟨3549594,3829446⟩,
  ⟨3549510,3829368⟩,
  ⟨3549426,3829290⟩,
  ⟨3549342,3829212⟩,
  ⟨3549258,3829133⟩,
  ⟨3549174,3829055⟩,
  ⟨3549090,3828977⟩,
  ⟨3549006,3828898⟩,
  ⟨3548922,3828820⟩,
  ⟨3548838,3828742⟩,
  ⟨3548754,3828664⟩,
  ⟨3548670,3828586⟩,
  ⟨3548586,3828507⟩,
  ⟨3548503,3828429⟩,
  ⟨3548419,3828351⟩,
  ⟨3548335,3828273⟩,
  ⟨3548251,3828195⟩,
  ⟨3548167,3828116⟩,
  ⟨3548083,3828038⟩,
  ⟨3547999,3827960⟩
]

theorem screenA111900Block06272_06304 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06272 screenA111900Boundary06304 screenA111900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6272 screenA111900Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06304_06336 : List CellEndpoint := [
  ⟨3547916,3827882⟩,
  ⟨3547832,3827804⟩,
  ⟨3547748,3827726⟩,
  ⟨3547664,3827648⟩,
  ⟨3547580,3827570⟩,
  ⟨3547497,3827492⟩,
  ⟨3547413,3827414⟩,
  ⟨3547329,3827336⟩,
  ⟨3547245,3827258⟩,
  ⟨3547162,3827180⟩,
  ⟨3547078,3827102⟩,
  ⟨3546994,3827024⟩,
  ⟨3546910,3826946⟩,
  ⟨3546827,3826868⟩,
  ⟨3546743,3826790⟩,
  ⟨3546659,3826712⟩,
  ⟨3546576,3826634⟩,
  ⟨3546492,3826556⟩,
  ⟨3546409,3826478⟩,
  ⟨3546325,3826400⟩,
  ⟨3546241,3826322⟩,
  ⟨3546158,3826244⟩,
  ⟨3546074,3826166⟩,
  ⟨3545991,3826089⟩,
  ⟨3545907,3826011⟩,
  ⟨3545824,3825933⟩,
  ⟨3545740,3825855⟩,
  ⟨3545657,3825777⟩,
  ⟨3545573,3825699⟩,
  ⟨3545489,3825622⟩,
  ⟨3545406,3825544⟩,
  ⟨3545323,3825466⟩
]

theorem screenA111900Block06304_06336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06304 screenA111900Boundary06336 screenA111900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6304 screenA111900Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06336_06368 : List CellEndpoint := [
  ⟨3545239,3825388⟩,
  ⟨3545156,3825310⟩,
  ⟨3545072,3825233⟩,
  ⟨3544989,3825155⟩,
  ⟨3544905,3825077⟩,
  ⟨3544822,3825000⟩,
  ⟨3544739,3824922⟩,
  ⟨3544655,3824844⟩,
  ⟨3544572,3824767⟩,
  ⟨3544488,3824689⟩,
  ⟨3544405,3824611⟩,
  ⟨3544322,3824534⟩,
  ⟨3544238,3824456⟩,
  ⟨3544155,3824378⟩,
  ⟨3544072,3824301⟩,
  ⟨3543989,3824223⟩,
  ⟨3543905,3824145⟩,
  ⟨3543822,3824068⟩,
  ⟨3543739,3823990⟩,
  ⟨3543655,3823913⟩,
  ⟨3543572,3823835⟩,
  ⟨3543489,3823758⟩,
  ⟨3543406,3823680⟩,
  ⟨3543323,3823603⟩,
  ⟨3543239,3823525⟩,
  ⟨3543156,3823448⟩,
  ⟨3543073,3823370⟩,
  ⟨3542990,3823293⟩,
  ⟨3542907,3823215⟩,
  ⟨3542824,3823138⟩,
  ⟨3542740,3823060⟩,
  ⟨3542657,3822983⟩
]

theorem screenA111900Block06336_06368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06336 screenA111900Boundary06368 screenA111900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6336 screenA111900Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06368_06400 : List CellEndpoint := [
  ⟨3542574,3822905⟩,
  ⟨3542491,3822828⟩,
  ⟨3542408,3822751⟩,
  ⟨3542325,3822673⟩,
  ⟨3542242,3822596⟩,
  ⟨3542159,3822519⟩,
  ⟨3542076,3822441⟩,
  ⟨3541993,3822364⟩,
  ⟨3541910,3822287⟩,
  ⟨3541827,3822209⟩,
  ⟨3541744,3822132⟩,
  ⟨3541661,3822055⟩,
  ⟨3541578,3821977⟩,
  ⟨3541495,3821900⟩,
  ⟨3541412,3821823⟩,
  ⟨3541329,3821745⟩,
  ⟨3541246,3821668⟩,
  ⟨3541163,3821591⟩,
  ⟨3541080,3821514⟩,
  ⟨3540997,3821437⟩,
  ⟨3540914,3821359⟩,
  ⟨3540831,3821282⟩,
  ⟨3540749,3821205⟩,
  ⟨3540666,3821128⟩,
  ⟨3540583,3821051⟩,
  ⟨3540500,3820974⟩,
  ⟨3540417,3820896⟩,
  ⟨3540334,3820819⟩,
  ⟨3540252,3820742⟩,
  ⟨3540169,3820665⟩,
  ⟨3540086,3820588⟩,
  ⟨3540003,3820511⟩
]

theorem screenA111900Block06368_06400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06368 screenA111900Boundary06400 screenA111900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6368 screenA111900Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06400_06432 : List CellEndpoint := [
  ⟨3539920,3820434⟩,
  ⟨3539838,3820357⟩,
  ⟨3539755,3820280⟩,
  ⟨3539672,3820203⟩,
  ⟨3539589,3820126⟩,
  ⟨3539507,3820049⟩,
  ⟨3539424,3819972⟩,
  ⟨3539341,3819895⟩,
  ⟨3539259,3819818⟩,
  ⟨3539176,3819741⟩,
  ⟨3539093,3819664⟩,
  ⟨3539011,3819587⟩,
  ⟨3538928,3819510⟩,
  ⟨3538846,3819433⟩,
  ⟨3538763,3819356⟩,
  ⟨3538680,3819279⟩,
  ⟨3538598,3819202⟩,
  ⟨3538515,3819125⟩,
  ⟨3538433,3819048⟩,
  ⟨3538350,3818971⟩,
  ⟨3538268,3818894⟩,
  ⟨3538185,3818818⟩,
  ⟨3538103,3818741⟩,
  ⟨3538020,3818664⟩,
  ⟨3537938,3818587⟩,
  ⟨3537855,3818510⟩,
  ⟨3537773,3818434⟩,
  ⟨3537690,3818357⟩,
  ⟨3537608,3818280⟩,
  ⟨3537525,3818203⟩,
  ⟨3537443,3818126⟩,
  ⟨3537360,3818050⟩
]

theorem screenA111900Block06400_06432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06400 screenA111900Boundary06432 screenA111900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6400 screenA111900Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06432_06464 : List CellEndpoint := [
  ⟨3537278,3817973⟩,
  ⟨3537196,3817896⟩,
  ⟨3537113,3817819⟩,
  ⟨3537031,3817743⟩,
  ⟨3536948,3817666⟩,
  ⟨3536866,3817589⟩,
  ⟨3536784,3817513⟩,
  ⟨3536701,3817436⟩,
  ⟨3536619,3817359⟩,
  ⟨3536537,3817283⟩,
  ⟨3536455,3817206⟩,
  ⟨3536372,3817130⟩,
  ⟨3536290,3817053⟩,
  ⟨3536208,3816976⟩,
  ⟨3536126,3816900⟩,
  ⟨3536043,3816823⟩,
  ⟨3535961,3816747⟩,
  ⟨3535879,3816670⟩,
  ⟨3535797,3816593⟩,
  ⟨3535714,3816517⟩,
  ⟨3535632,3816440⟩,
  ⟨3535550,3816364⟩,
  ⟨3535468,3816287⟩,
  ⟨3535386,3816211⟩,
  ⟨3535304,3816134⟩,
  ⟨3535221,3816058⟩,
  ⟨3535139,3815981⟩,
  ⟨3535057,3815905⟩,
  ⟨3534975,3815829⟩,
  ⟨3534893,3815752⟩,
  ⟨3534811,3815676⟩,
  ⟨3534729,3815599⟩
]

theorem screenA111900Block06432_06464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06432 screenA111900Boundary06464 screenA111900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6432 screenA111900Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06464_06496 : List CellEndpoint := [
  ⟨3534647,3815523⟩,
  ⟨3534565,3815447⟩,
  ⟨3534483,3815370⟩,
  ⟨3534401,3815294⟩,
  ⟨3534319,3815217⟩,
  ⟨3534237,3815141⟩,
  ⟨3534155,3815065⟩,
  ⟨3534073,3814988⟩,
  ⟨3533991,3814912⟩,
  ⟨3533909,3814836⟩,
  ⟨3533827,3814759⟩,
  ⟨3533745,3814683⟩,
  ⟨3533663,3814607⟩,
  ⟨3533581,3814531⟩,
  ⟨3533499,3814454⟩,
  ⟨3533417,3814378⟩,
  ⟨3533335,3814302⟩,
  ⟨3533253,3814226⟩,
  ⟨3533172,3814149⟩,
  ⟨3533090,3814073⟩,
  ⟨3533008,3813997⟩,
  ⟨3532926,3813921⟩,
  ⟨3532844,3813845⟩,
  ⟨3532762,3813769⟩,
  ⟨3532681,3813692⟩,
  ⟨3532599,3813616⟩,
  ⟨3532517,3813540⟩,
  ⟨3532435,3813464⟩,
  ⟨3532353,3813388⟩,
  ⟨3532272,3813312⟩,
  ⟨3532190,3813236⟩,
  ⟨3532108,3813160⟩
]

theorem screenA111900Block06464_06496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06464 screenA111900Boundary06496 screenA111900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6464 screenA111900Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06496_06528 : List CellEndpoint := [
  ⟨3532026,3813084⟩,
  ⟨3531945,3813008⟩,
  ⟨3531863,3812931⟩,
  ⟨3531781,3812855⟩,
  ⟨3531700,3812779⟩,
  ⟨3531618,3812703⟩,
  ⟨3531536,3812627⟩,
  ⟨3531455,3812551⟩,
  ⟨3531373,3812475⟩,
  ⟨3531291,3812399⟩,
  ⟨3531210,3812323⟩,
  ⟨3531128,3812248⟩,
  ⟨3531047,3812172⟩,
  ⟨3530965,3812096⟩,
  ⟨3530884,3812020⟩,
  ⟨3530802,3811944⟩,
  ⟨3530720,3811868⟩,
  ⟨3530639,3811792⟩,
  ⟨3530557,3811716⟩,
  ⟨3530476,3811640⟩,
  ⟨3530394,3811564⟩,
  ⟨3530313,3811489⟩,
  ⟨3530231,3811413⟩,
  ⟨3530150,3811337⟩,
  ⟨3530068,3811261⟩,
  ⟨3529987,3811185⟩,
  ⟨3529906,3811109⟩,
  ⟨3529824,3811034⟩,
  ⟨3529743,3810958⟩,
  ⟨3529661,3810882⟩,
  ⟨3529580,3810806⟩,
  ⟨3529499,3810731⟩
]

theorem screenA111900Block06496_06528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06496 screenA111900Boundary06528 screenA111900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6496 screenA111900Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06528_06560 : List CellEndpoint := [
  ⟨3529417,3810655⟩,
  ⟨3529336,3810579⟩,
  ⟨3529254,3810503⟩,
  ⟨3529173,3810428⟩,
  ⟨3529092,3810352⟩,
  ⟨3529010,3810276⟩,
  ⟨3528929,3810201⟩,
  ⟨3528848,3810125⟩,
  ⟨3528767,3810049⟩,
  ⟨3528685,3809974⟩,
  ⟨3528604,3809898⟩,
  ⟨3528523,3809822⟩,
  ⟨3528441,3809747⟩,
  ⟨3528360,3809671⟩,
  ⟨3528279,3809596⟩,
  ⟨3528198,3809520⟩,
  ⟨3528117,3809444⟩,
  ⟨3528035,3809369⟩,
  ⟨3527954,3809293⟩,
  ⟨3527873,3809218⟩,
  ⟨3527792,3809142⟩,
  ⟨3527711,3809067⟩,
  ⟨3527630,3808991⟩,
  ⟨3527548,3808916⟩,
  ⟨3527467,3808840⟩,
  ⟨3527386,3808765⟩,
  ⟨3527305,3808689⟩,
  ⟨3527224,3808614⟩,
  ⟨3527143,3808538⟩,
  ⟨3527062,3808463⟩,
  ⟨3526981,3808387⟩,
  ⟨3526900,3808312⟩
]

theorem screenA111900Block06528_06560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06528 screenA111900Boundary06560 screenA111900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6528 screenA111900Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06560_06592 : List CellEndpoint := [
  ⟨3526819,3808237⟩,
  ⟨3526738,3808161⟩,
  ⟨3526657,3808086⟩,
  ⟨3526576,3808010⟩,
  ⟨3526495,3807935⟩,
  ⟨3526414,3807860⟩,
  ⟨3526333,3807784⟩,
  ⟨3526252,3807709⟩,
  ⟨3526171,3807634⟩,
  ⟨3526090,3807558⟩,
  ⟨3526009,3807483⟩,
  ⟨3525928,3807408⟩,
  ⟨3525847,3807332⟩,
  ⟨3525766,3807257⟩,
  ⟨3525685,3807182⟩,
  ⟨3525604,3807107⟩,
  ⟨3525523,3807031⟩,
  ⟨3525443,3806956⟩,
  ⟨3525362,3806881⟩,
  ⟨3525281,3806806⟩,
  ⟨3525200,3806731⟩,
  ⟨3525119,3806655⟩,
  ⟨3525038,3806580⟩,
  ⟨3524958,3806505⟩,
  ⟨3524877,3806430⟩,
  ⟨3524796,3806355⟩,
  ⟨3524715,3806279⟩,
  ⟨3524634,3806204⟩,
  ⟨3524554,3806129⟩,
  ⟨3524473,3806054⟩,
  ⟨3524392,3805979⟩,
  ⟨3524311,3805904⟩
]

theorem screenA111900Block06560_06592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06560 screenA111900Boundary06592 screenA111900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6560 screenA111900Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06592_06624 : List CellEndpoint := [
  ⟨3524231,3805829⟩,
  ⟨3524150,3805754⟩,
  ⟨3524069,3805679⟩,
  ⟨3523989,3805604⟩,
  ⟨3523908,3805529⟩,
  ⟨3523827,3805454⟩,
  ⟨3523747,3805378⟩,
  ⟨3523666,3805303⟩,
  ⟨3523585,3805228⟩,
  ⟨3523505,3805153⟩,
  ⟨3523424,3805078⟩,
  ⟨3523344,3805004⟩,
  ⟨3523263,3804929⟩,
  ⟨3523182,3804854⟩,
  ⟨3523102,3804779⟩,
  ⟨3523021,3804704⟩,
  ⟨3522941,3804629⟩,
  ⟨3522860,3804554⟩,
  ⟨3522780,3804479⟩,
  ⟨3522699,3804404⟩,
  ⟨3522619,3804329⟩,
  ⟨3522538,3804254⟩,
  ⟨3522458,3804179⟩,
  ⟨3522377,3804105⟩,
  ⟨3522297,3804030⟩,
  ⟨3522216,3803955⟩,
  ⟨3522136,3803880⟩,
  ⟨3522056,3803805⟩,
  ⟨3521975,3803730⟩,
  ⟨3521895,3803656⟩,
  ⟨3521814,3803581⟩,
  ⟨3521734,3803506⟩
]

theorem screenA111900Block06592_06624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06592 screenA111900Boundary06624 screenA111900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6592 screenA111900Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06624_06656 : List CellEndpoint := [
  ⟨3521654,3803431⟩,
  ⟨3521573,3803357⟩,
  ⟨3521493,3803282⟩,
  ⟨3521413,3803207⟩,
  ⟨3521332,3803132⟩,
  ⟨3521252,3803058⟩,
  ⟨3521172,3802983⟩,
  ⟨3521091,3802908⟩,
  ⟨3521011,3802834⟩,
  ⟨3520931,3802759⟩,
  ⟨3520850,3802684⟩,
  ⟨3520770,3802610⟩,
  ⟨3520690,3802535⟩,
  ⟨3520610,3802460⟩,
  ⟨3520529,3802386⟩,
  ⟨3520449,3802311⟩,
  ⟨3520369,3802236⟩,
  ⟨3520289,3802162⟩,
  ⟨3520209,3802087⟩,
  ⟨3520128,3802013⟩,
  ⟨3520048,3801938⟩,
  ⟨3519968,3801863⟩,
  ⟨3519888,3801789⟩,
  ⟨3519808,3801714⟩,
  ⟨3519728,3801640⟩,
  ⟨3519648,3801565⟩,
  ⟨3519567,3801491⟩,
  ⟨3519487,3801416⟩,
  ⟨3519407,3801342⟩,
  ⟨3519327,3801267⟩,
  ⟨3519247,3801193⟩,
  ⟨3519167,3801118⟩
]

theorem screenA111900Block06624_06656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06624 screenA111900Boundary06656 screenA111900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 6624 screenA111900Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows06144_06208 : List CellEndpoint := screenA111900Rows06144_06176++screenA111900Rows06176_06208
theorem screenA111900Block06144_06208 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06144 screenA111900Boundary06208 screenA111900Rows06144_06208 :=
  screenA111900Block06144_06176.append screenA111900Block06176_06208

def screenA111900Rows06208_06272 : List CellEndpoint := screenA111900Rows06208_06240++screenA111900Rows06240_06272
theorem screenA111900Block06208_06272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06208 screenA111900Boundary06272 screenA111900Rows06208_06272 :=
  screenA111900Block06208_06240.append screenA111900Block06240_06272

def screenA111900Rows06144_06272 : List CellEndpoint := screenA111900Rows06144_06208++screenA111900Rows06208_06272
theorem screenA111900Block06144_06272 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06144 screenA111900Boundary06272 screenA111900Rows06144_06272 :=
  screenA111900Block06144_06208.append screenA111900Block06208_06272

def screenA111900Rows06272_06336 : List CellEndpoint := screenA111900Rows06272_06304++screenA111900Rows06304_06336
theorem screenA111900Block06272_06336 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06272 screenA111900Boundary06336 screenA111900Rows06272_06336 :=
  screenA111900Block06272_06304.append screenA111900Block06304_06336

def screenA111900Rows06336_06400 : List CellEndpoint := screenA111900Rows06336_06368++screenA111900Rows06368_06400
theorem screenA111900Block06336_06400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06336 screenA111900Boundary06400 screenA111900Rows06336_06400 :=
  screenA111900Block06336_06368.append screenA111900Block06368_06400

def screenA111900Rows06272_06400 : List CellEndpoint := screenA111900Rows06272_06336++screenA111900Rows06336_06400
theorem screenA111900Block06272_06400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06272 screenA111900Boundary06400 screenA111900Rows06272_06400 :=
  screenA111900Block06272_06336.append screenA111900Block06336_06400

def screenA111900Rows06144_06400 : List CellEndpoint := screenA111900Rows06144_06272++screenA111900Rows06272_06400
theorem screenA111900Block06144_06400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06144 screenA111900Boundary06400 screenA111900Rows06144_06400 :=
  screenA111900Block06144_06272.append screenA111900Block06272_06400

def screenA111900Rows06400_06464 : List CellEndpoint := screenA111900Rows06400_06432++screenA111900Rows06432_06464
theorem screenA111900Block06400_06464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06400 screenA111900Boundary06464 screenA111900Rows06400_06464 :=
  screenA111900Block06400_06432.append screenA111900Block06432_06464

def screenA111900Rows06464_06528 : List CellEndpoint := screenA111900Rows06464_06496++screenA111900Rows06496_06528
theorem screenA111900Block06464_06528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06464 screenA111900Boundary06528 screenA111900Rows06464_06528 :=
  screenA111900Block06464_06496.append screenA111900Block06496_06528

def screenA111900Rows06400_06528 : List CellEndpoint := screenA111900Rows06400_06464++screenA111900Rows06464_06528
theorem screenA111900Block06400_06528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06400 screenA111900Boundary06528 screenA111900Rows06400_06528 :=
  screenA111900Block06400_06464.append screenA111900Block06464_06528

def screenA111900Rows06528_06592 : List CellEndpoint := screenA111900Rows06528_06560++screenA111900Rows06560_06592
theorem screenA111900Block06528_06592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06528 screenA111900Boundary06592 screenA111900Rows06528_06592 :=
  screenA111900Block06528_06560.append screenA111900Block06560_06592

def screenA111900Rows06592_06656 : List CellEndpoint := screenA111900Rows06592_06624++screenA111900Rows06624_06656
theorem screenA111900Block06592_06656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06592 screenA111900Boundary06656 screenA111900Rows06592_06656 :=
  screenA111900Block06592_06624.append screenA111900Block06624_06656

def screenA111900Rows06528_06656 : List CellEndpoint := screenA111900Rows06528_06592++screenA111900Rows06592_06656
theorem screenA111900Block06528_06656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06528 screenA111900Boundary06656 screenA111900Rows06528_06656 :=
  screenA111900Block06528_06592.append screenA111900Block06592_06656

def screenA111900Rows06400_06656 : List CellEndpoint := screenA111900Rows06400_06528++screenA111900Rows06528_06656
theorem screenA111900Block06400_06656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06400 screenA111900Boundary06656 screenA111900Rows06400_06656 :=
  screenA111900Block06400_06528.append screenA111900Block06528_06656

def screenA111900Rows06144_06656 : List CellEndpoint := screenA111900Rows06144_06400++screenA111900Rows06400_06656
theorem screenA111900Block06144_06656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary06144 screenA111900Boundary06656 screenA111900Rows06144_06656 :=
  screenA111900Block06144_06400.append screenA111900Block06400_06656

end V8.RealModel.ScreenGrid
