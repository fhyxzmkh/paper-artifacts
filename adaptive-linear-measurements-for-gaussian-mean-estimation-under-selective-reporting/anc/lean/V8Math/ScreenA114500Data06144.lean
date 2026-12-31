import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows06144_06176 : List CellEndpoint := [
  ⟨3567737,3846363⟩,
  ⟨3567651,3846283⟩,
  ⟨3567566,3846203⟩,
  ⟨3567480,3846124⟩,
  ⟨3567395,3846044⟩,
  ⟨3567309,3845964⟩,
  ⟨3567224,3845884⟩,
  ⟨3567138,3845805⟩,
  ⟨3567053,3845725⟩,
  ⟨3566968,3845645⟩,
  ⟨3566882,3845565⟩,
  ⟨3566797,3845486⟩,
  ⟨3566711,3845406⟩,
  ⟨3566626,3845326⟩,
  ⟨3566541,3845247⟩,
  ⟨3566455,3845167⟩,
  ⟨3566370,3845088⟩,
  ⟨3566285,3845008⟩,
  ⟨3566199,3844928⟩,
  ⟨3566114,3844849⟩,
  ⟨3566029,3844769⟩,
  ⟨3565943,3844690⟩,
  ⟨3565858,3844610⟩,
  ⟨3565773,3844531⟩,
  ⟨3565688,3844451⟩,
  ⟨3565602,3844372⟩,
  ⟨3565517,3844292⟩,
  ⟨3565432,3844213⟩,
  ⟨3565347,3844133⟩,
  ⟨3565261,3844054⟩,
  ⟨3565176,3843974⟩,
  ⟨3565091,3843895⟩
]

theorem screenA114500Block06144_06176 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary06176 screenA114500Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6144 screenA114500Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06176_06208 : List CellEndpoint := [
  ⟨3565006,3843815⟩,
  ⟨3564921,3843736⟩,
  ⟨3564836,3843656⟩,
  ⟨3564751,3843577⟩,
  ⟨3564665,3843498⟩,
  ⟨3564580,3843418⟩,
  ⟨3564495,3843339⟩,
  ⟨3564410,3843259⟩,
  ⟨3564325,3843180⟩,
  ⟨3564240,3843101⟩,
  ⟨3564155,3843021⟩,
  ⟨3564070,3842942⟩,
  ⟨3563985,3842863⟩,
  ⟨3563900,3842784⟩,
  ⟨3563815,3842704⟩,
  ⟨3563730,3842625⟩,
  ⟨3563645,3842546⟩,
  ⟨3563560,3842467⟩,
  ⟨3563475,3842387⟩,
  ⟨3563390,3842308⟩,
  ⟨3563305,3842229⟩,
  ⟨3563220,3842150⟩,
  ⟨3563135,3842071⟩,
  ⟨3563051,3841991⟩,
  ⟨3562966,3841912⟩,
  ⟨3562881,3841833⟩,
  ⟨3562796,3841754⟩,
  ⟨3562711,3841675⟩,
  ⟨3562626,3841596⟩,
  ⟨3562541,3841517⟩,
  ⟨3562457,3841437⟩,
  ⟨3562372,3841358⟩
]

theorem screenA114500Block06176_06208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06176 screenA114500Boundary06208 screenA114500Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6176 screenA114500Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06208_06240 : List CellEndpoint := [
  ⟨3562287,3841279⟩,
  ⟨3562202,3841200⟩,
  ⟨3562118,3841121⟩,
  ⟨3562033,3841042⟩,
  ⟨3561948,3840963⟩,
  ⟨3561863,3840884⟩,
  ⟨3561779,3840805⟩,
  ⟨3561694,3840726⟩,
  ⟨3561609,3840647⟩,
  ⟨3561525,3840568⟩,
  ⟨3561440,3840489⟩,
  ⟨3561355,3840410⟩,
  ⟨3561271,3840331⟩,
  ⟨3561186,3840252⟩,
  ⟨3561101,3840173⟩,
  ⟨3561017,3840095⟩,
  ⟨3560932,3840016⟩,
  ⟨3560848,3839937⟩,
  ⟨3560763,3839858⟩,
  ⟨3560678,3839779⟩,
  ⟨3560594,3839700⟩,
  ⟨3560509,3839621⟩,
  ⟨3560425,3839542⟩,
  ⟨3560340,3839464⟩,
  ⟨3560256,3839385⟩,
  ⟨3560171,3839306⟩,
  ⟨3560087,3839227⟩,
  ⟨3560002,3839149⟩,
  ⟨3559918,3839070⟩,
  ⟨3559834,3838991⟩,
  ⟨3559749,3838912⟩,
  ⟨3559665,3838834⟩
]

theorem screenA114500Block06208_06240 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06208 screenA114500Boundary06240 screenA114500Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6208 screenA114500Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06240_06272 : List CellEndpoint := [
  ⟨3559580,3838755⟩,
  ⟨3559496,3838676⟩,
  ⟨3559412,3838597⟩,
  ⟨3559327,3838519⟩,
  ⟨3559243,3838440⟩,
  ⟨3559158,3838361⟩,
  ⟨3559074,3838283⟩,
  ⟨3558990,3838204⟩,
  ⟨3558905,3838126⟩,
  ⟨3558821,3838047⟩,
  ⟨3558737,3837968⟩,
  ⟨3558653,3837890⟩,
  ⟨3558568,3837811⟩,
  ⟨3558484,3837733⟩,
  ⟨3558400,3837654⟩,
  ⟨3558316,3837575⟩,
  ⟨3558231,3837497⟩,
  ⟨3558147,3837418⟩,
  ⟨3558063,3837340⟩,
  ⟨3557979,3837261⟩,
  ⟨3557894,3837183⟩,
  ⟨3557810,3837104⟩,
  ⟨3557726,3837026⟩,
  ⟨3557642,3836947⟩,
  ⟨3557558,3836869⟩,
  ⟨3557474,3836791⟩,
  ⟨3557390,3836712⟩,
  ⟨3557306,3836634⟩,
  ⟨3557221,3836555⟩,
  ⟨3557137,3836477⟩,
  ⟨3557053,3836399⟩,
  ⟨3556969,3836320⟩
]

theorem screenA114500Block06240_06272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06240 screenA114500Boundary06272 screenA114500Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6240 screenA114500Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06272_06304 : List CellEndpoint := [
  ⟨3556885,3836242⟩,
  ⟨3556801,3836163⟩,
  ⟨3556717,3836085⟩,
  ⟨3556633,3836007⟩,
  ⟨3556549,3835929⟩,
  ⟨3556465,3835850⟩,
  ⟨3556381,3835772⟩,
  ⟨3556297,3835694⟩,
  ⟨3556213,3835615⟩,
  ⟨3556129,3835537⟩,
  ⟨3556045,3835459⟩,
  ⟨3555961,3835381⟩,
  ⟨3555878,3835302⟩,
  ⟨3555794,3835224⟩,
  ⟨3555710,3835146⟩,
  ⟨3555626,3835068⟩,
  ⟨3555542,3834990⟩,
  ⟨3555458,3834911⟩,
  ⟨3555374,3834833⟩,
  ⟨3555291,3834755⟩,
  ⟨3555207,3834677⟩,
  ⟨3555123,3834599⟩,
  ⟨3555039,3834521⟩,
  ⟨3554955,3834443⟩,
  ⟨3554872,3834365⟩,
  ⟨3554788,3834286⟩,
  ⟨3554704,3834208⟩,
  ⟨3554620,3834130⟩,
  ⟨3554537,3834052⟩,
  ⟨3554453,3833974⟩,
  ⟨3554369,3833896⟩,
  ⟨3554286,3833818⟩
]

theorem screenA114500Block06272_06304 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06272 screenA114500Boundary06304 screenA114500Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6272 screenA114500Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06304_06336 : List CellEndpoint := [
  ⟨3554202,3833740⟩,
  ⟨3554118,3833662⟩,
  ⟨3554035,3833584⟩,
  ⟨3553951,3833506⟩,
  ⟨3553867,3833428⟩,
  ⟨3553784,3833350⟩,
  ⟨3553700,3833272⟩,
  ⟨3553616,3833194⟩,
  ⟨3553533,3833117⟩,
  ⟨3553449,3833039⟩,
  ⟨3553366,3832961⟩,
  ⟨3553282,3832883⟩,
  ⟨3553199,3832805⟩,
  ⟨3553115,3832727⟩,
  ⟨3553032,3832649⟩,
  ⟨3552948,3832571⟩,
  ⟨3552865,3832494⟩,
  ⟨3552781,3832416⟩,
  ⟨3552698,3832338⟩,
  ⟨3552614,3832260⟩,
  ⟨3552531,3832182⟩,
  ⟨3552447,3832105⟩,
  ⟨3552364,3832027⟩,
  ⟨3552280,3831949⟩,
  ⟨3552197,3831871⟩,
  ⟨3552114,3831794⟩,
  ⟨3552030,3831716⟩,
  ⟨3551947,3831638⟩,
  ⟨3551864,3831560⟩,
  ⟨3551780,3831483⟩,
  ⟨3551697,3831405⟩,
  ⟨3551613,3831327⟩
]

theorem screenA114500Block06304_06336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06304 screenA114500Boundary06336 screenA114500Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6304 screenA114500Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06336_06368 : List CellEndpoint := [
  ⟨3551530,3831250⟩,
  ⟨3551447,3831172⟩,
  ⟨3551364,3831094⟩,
  ⟨3551280,3831017⟩,
  ⟨3551197,3830939⟩,
  ⟨3551114,3830862⟩,
  ⟨3551031,3830784⟩,
  ⟨3550947,3830706⟩,
  ⟨3550864,3830629⟩,
  ⟨3550781,3830551⟩,
  ⟨3550698,3830474⟩,
  ⟨3550614,3830396⟩,
  ⟨3550531,3830319⟩,
  ⟨3550448,3830241⟩,
  ⟨3550365,3830164⟩,
  ⟨3550282,3830086⟩,
  ⟨3550199,3830009⟩,
  ⟨3550115,3829931⟩,
  ⟨3550032,3829854⟩,
  ⟨3549949,3829776⟩,
  ⟨3549866,3829699⟩,
  ⟨3549783,3829621⟩,
  ⟨3549700,3829544⟩,
  ⟨3549617,3829467⟩,
  ⟨3549534,3829389⟩,
  ⟨3549451,3829312⟩,
  ⟨3549368,3829234⟩,
  ⟨3549285,3829157⟩,
  ⟨3549202,3829080⟩,
  ⟨3549119,3829002⟩,
  ⟨3549036,3828925⟩,
  ⟨3548953,3828848⟩
]

theorem screenA114500Block06336_06368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06336 screenA114500Boundary06368 screenA114500Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6336 screenA114500Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06368_06400 : List CellEndpoint := [
  ⟨3548870,3828770⟩,
  ⟨3548787,3828693⟩,
  ⟨3548704,3828616⟩,
  ⟨3548621,3828539⟩,
  ⟨3548538,3828461⟩,
  ⟨3548455,3828384⟩,
  ⟨3548372,3828307⟩,
  ⟨3548289,3828230⟩,
  ⟨3548206,3828152⟩,
  ⟨3548124,3828075⟩,
  ⟨3548041,3827998⟩,
  ⟨3547958,3827921⟩,
  ⟨3547875,3827843⟩,
  ⟨3547792,3827766⟩,
  ⟨3547709,3827689⟩,
  ⟨3547627,3827612⟩,
  ⟨3547544,3827535⟩,
  ⟨3547461,3827458⟩,
  ⟨3547378,3827381⟩,
  ⟨3547296,3827303⟩,
  ⟨3547213,3827226⟩,
  ⟨3547130,3827149⟩,
  ⟨3547047,3827072⟩,
  ⟨3546965,3826995⟩,
  ⟨3546882,3826918⟩,
  ⟨3546799,3826841⟩,
  ⟨3546717,3826764⟩,
  ⟨3546634,3826687⟩,
  ⟨3546551,3826610⟩,
  ⟨3546469,3826533⟩,
  ⟨3546386,3826456⟩,
  ⟨3546303,3826379⟩
]

theorem screenA114500Block06368_06400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06368 screenA114500Boundary06400 screenA114500Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6368 screenA114500Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06400_06432 : List CellEndpoint := [
  ⟨3546221,3826302⟩,
  ⟨3546138,3826225⟩,
  ⟨3546056,3826148⟩,
  ⟨3545973,3826071⟩,
  ⟨3545891,3825994⟩,
  ⟨3545808,3825917⟩,
  ⟨3545725,3825840⟩,
  ⟨3545643,3825764⟩,
  ⟨3545560,3825687⟩,
  ⟨3545478,3825610⟩,
  ⟨3545395,3825533⟩,
  ⟨3545313,3825456⟩,
  ⟨3545230,3825379⟩,
  ⟨3545148,3825302⟩,
  ⟨3545065,3825226⟩,
  ⟨3544983,3825149⟩,
  ⟨3544901,3825072⟩,
  ⟨3544818,3824995⟩,
  ⟨3544736,3824918⟩,
  ⟨3544653,3824842⟩,
  ⟨3544571,3824765⟩,
  ⟨3544489,3824688⟩,
  ⟨3544406,3824611⟩,
  ⟨3544324,3824535⟩,
  ⟨3544242,3824458⟩,
  ⟨3544159,3824381⟩,
  ⟨3544077,3824305⟩,
  ⟨3543995,3824228⟩,
  ⟨3543912,3824151⟩,
  ⟨3543830,3824075⟩,
  ⟨3543748,3823998⟩,
  ⟨3543666,3823921⟩
]

theorem screenA114500Block06400_06432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06400 screenA114500Boundary06432 screenA114500Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6400 screenA114500Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06432_06464 : List CellEndpoint := [
  ⟨3543583,3823845⟩,
  ⟨3543501,3823768⟩,
  ⟨3543419,3823691⟩,
  ⟨3543337,3823615⟩,
  ⟨3543254,3823538⟩,
  ⟨3543172,3823462⟩,
  ⟨3543090,3823385⟩,
  ⟨3543008,3823308⟩,
  ⟨3542926,3823232⟩,
  ⟨3542843,3823155⟩,
  ⟨3542761,3823079⟩,
  ⟨3542679,3823002⟩,
  ⟨3542597,3822926⟩,
  ⟨3542515,3822849⟩,
  ⟨3542433,3822773⟩,
  ⟨3542351,3822696⟩,
  ⟨3542269,3822620⟩,
  ⟨3542187,3822543⟩,
  ⟨3542104,3822467⟩,
  ⟨3542022,3822391⟩,
  ⟨3541940,3822314⟩,
  ⟨3541858,3822238⟩,
  ⟨3541776,3822161⟩,
  ⟨3541694,3822085⟩,
  ⟨3541612,3822009⟩,
  ⟨3541530,3821932⟩,
  ⟨3541448,3821856⟩,
  ⟨3541366,3821780⟩,
  ⟨3541284,3821703⟩,
  ⟨3541202,3821627⟩,
  ⟨3541121,3821551⟩,
  ⟨3541039,3821474⟩
]

theorem screenA114500Block06432_06464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06432 screenA114500Boundary06464 screenA114500Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6432 screenA114500Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06464_06496 : List CellEndpoint := [
  ⟨3540957,3821398⟩,
  ⟨3540875,3821322⟩,
  ⟨3540793,3821245⟩,
  ⟨3540711,3821169⟩,
  ⟨3540629,3821093⟩,
  ⟨3540547,3821017⟩,
  ⟨3540465,3820940⟩,
  ⟨3540384,3820864⟩,
  ⟨3540302,3820788⟩,
  ⟨3540220,3820712⟩,
  ⟨3540138,3820636⟩,
  ⟨3540056,3820559⟩,
  ⟨3539974,3820483⟩,
  ⟨3539893,3820407⟩,
  ⟨3539811,3820331⟩,
  ⟨3539729,3820255⟩,
  ⟨3539647,3820179⟩,
  ⟨3539566,3820103⟩,
  ⟨3539484,3820026⟩,
  ⟨3539402,3819950⟩,
  ⟨3539321,3819874⟩,
  ⟨3539239,3819798⟩,
  ⟨3539157,3819722⟩,
  ⟨3539076,3819646⟩,
  ⟨3538994,3819570⟩,
  ⟨3538912,3819494⟩,
  ⟨3538831,3819418⟩,
  ⟨3538749,3819342⟩,
  ⟨3538667,3819266⟩,
  ⟨3538586,3819190⟩,
  ⟨3538504,3819114⟩,
  ⟨3538423,3819038⟩
]

theorem screenA114500Block06464_06496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06464 screenA114500Boundary06496 screenA114500Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6464 screenA114500Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06496_06528 : List CellEndpoint := [
  ⟨3538341,3818962⟩,
  ⟨3538259,3818886⟩,
  ⟨3538178,3818810⟩,
  ⟨3538096,3818734⟩,
  ⟨3538015,3818658⟩,
  ⟨3537933,3818582⟩,
  ⟨3537852,3818506⟩,
  ⟨3537770,3818431⟩,
  ⟨3537689,3818355⟩,
  ⟨3537607,3818279⟩,
  ⟨3537526,3818203⟩,
  ⟨3537444,3818127⟩,
  ⟨3537363,3818051⟩,
  ⟨3537282,3817975⟩,
  ⟨3537200,3817900⟩,
  ⟨3537119,3817824⟩,
  ⟨3537037,3817748⟩,
  ⟨3536956,3817672⟩,
  ⟨3536875,3817596⟩,
  ⟨3536793,3817521⟩,
  ⟨3536712,3817445⟩,
  ⟨3536631,3817369⟩,
  ⟨3536549,3817293⟩,
  ⟨3536468,3817218⟩,
  ⟨3536387,3817142⟩,
  ⟨3536305,3817066⟩,
  ⟨3536224,3816991⟩,
  ⟨3536143,3816915⟩,
  ⟨3536061,3816839⟩,
  ⟨3535980,3816764⟩,
  ⟨3535899,3816688⟩,
  ⟨3535818,3816612⟩
]

theorem screenA114500Block06496_06528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06496 screenA114500Boundary06528 screenA114500Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6496 screenA114500Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06528_06560 : List CellEndpoint := [
  ⟨3535737,3816537⟩,
  ⟨3535655,3816461⟩,
  ⟨3535574,3816385⟩,
  ⟨3535493,3816310⟩,
  ⟨3535412,3816234⟩,
  ⟨3535331,3816159⟩,
  ⟨3535249,3816083⟩,
  ⟨3535168,3816007⟩,
  ⟨3535087,3815932⟩,
  ⟨3535006,3815856⟩,
  ⟨3534925,3815781⟩,
  ⟨3534844,3815705⟩,
  ⟨3534763,3815630⟩,
  ⟨3534682,3815554⟩,
  ⟨3534600,3815479⟩,
  ⟨3534519,3815403⟩,
  ⟨3534438,3815328⟩,
  ⟨3534357,3815252⟩,
  ⟨3534276,3815177⟩,
  ⟨3534195,3815102⟩,
  ⟨3534114,3815026⟩,
  ⟨3534033,3814951⟩,
  ⟨3533952,3814875⟩,
  ⟨3533871,3814800⟩,
  ⟨3533790,3814724⟩,
  ⟨3533709,3814649⟩,
  ⟨3533628,3814574⟩,
  ⟨3533547,3814498⟩,
  ⟨3533466,3814423⟩,
  ⟨3533385,3814348⟩,
  ⟨3533304,3814272⟩,
  ⟨3533224,3814197⟩
]

theorem screenA114500Block06528_06560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06528 screenA114500Boundary06560 screenA114500Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6528 screenA114500Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06560_06592 : List CellEndpoint := [
  ⟨3533143,3814122⟩,
  ⟨3533062,3814046⟩,
  ⟨3532981,3813971⟩,
  ⟨3532900,3813896⟩,
  ⟨3532819,3813821⟩,
  ⟨3532738,3813745⟩,
  ⟨3532657,3813670⟩,
  ⟨3532577,3813595⟩,
  ⟨3532496,3813520⟩,
  ⟨3532415,3813444⟩,
  ⟨3532334,3813369⟩,
  ⟨3532253,3813294⟩,
  ⟨3532173,3813219⟩,
  ⟨3532092,3813144⟩,
  ⟨3532011,3813068⟩,
  ⟨3531930,3812993⟩,
  ⟨3531850,3812918⟩,
  ⟨3531769,3812843⟩,
  ⟨3531688,3812768⟩,
  ⟨3531608,3812693⟩,
  ⟨3531527,3812618⟩,
  ⟨3531446,3812543⟩,
  ⟨3531366,3812468⟩,
  ⟨3531285,3812392⟩,
  ⟨3531204,3812317⟩,
  ⟨3531124,3812242⟩,
  ⟨3531043,3812167⟩,
  ⟨3530962,3812092⟩,
  ⟨3530882,3812017⟩,
  ⟨3530801,3811942⟩,
  ⟨3530721,3811867⟩,
  ⟨3530640,3811792⟩
]

theorem screenA114500Block06560_06592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06560 screenA114500Boundary06592 screenA114500Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6560 screenA114500Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06592_06624 : List CellEndpoint := [
  ⟨3530560,3811717⟩,
  ⟨3530479,3811642⟩,
  ⟨3530398,3811567⟩,
  ⟨3530318,3811492⟩,
  ⟨3530237,3811417⟩,
  ⟨3530157,3811342⟩,
  ⟨3530076,3811268⟩,
  ⟨3529996,3811193⟩,
  ⟨3529915,3811118⟩,
  ⟨3529835,3811043⟩,
  ⟨3529755,3810968⟩,
  ⟨3529674,3810893⟩,
  ⟨3529594,3810818⟩,
  ⟨3529513,3810743⟩,
  ⟨3529433,3810669⟩,
  ⟨3529352,3810594⟩,
  ⟨3529272,3810519⟩,
  ⟨3529192,3810444⟩,
  ⟨3529111,3810369⟩,
  ⟨3529031,3810294⟩,
  ⟨3528951,3810220⟩,
  ⟨3528870,3810145⟩,
  ⟨3528790,3810070⟩,
  ⟨3528710,3809995⟩,
  ⟨3528629,3809921⟩,
  ⟨3528549,3809846⟩,
  ⟨3528469,3809771⟩,
  ⟨3528388,3809696⟩,
  ⟨3528308,3809622⟩,
  ⟨3528228,3809547⟩,
  ⟨3528148,3809472⟩,
  ⟨3528067,3809398⟩
]

theorem screenA114500Block06592_06624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06592 screenA114500Boundary06624 screenA114500Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6592 screenA114500Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06624_06656 : List CellEndpoint := [
  ⟨3527987,3809323⟩,
  ⟨3527907,3809248⟩,
  ⟨3527827,3809174⟩,
  ⟨3527746,3809099⟩,
  ⟨3527666,3809024⟩,
  ⟨3527586,3808950⟩,
  ⟨3527506,3808875⟩,
  ⟨3527426,3808801⟩,
  ⟨3527346,3808726⟩,
  ⟨3527265,3808652⟩,
  ⟨3527185,3808577⟩,
  ⟨3527105,3808502⟩,
  ⟨3527025,3808428⟩,
  ⟨3526945,3808353⟩,
  ⟨3526865,3808279⟩,
  ⟨3526785,3808204⟩,
  ⟨3526705,3808130⟩,
  ⟨3526625,3808055⟩,
  ⟨3526545,3807981⟩,
  ⟨3526465,3807906⟩,
  ⟨3526385,3807832⟩,
  ⟨3526305,3807757⟩,
  ⟨3526225,3807683⟩,
  ⟨3526145,3807609⟩,
  ⟨3526065,3807534⟩,
  ⟨3525985,3807460⟩,
  ⟨3525905,3807385⟩,
  ⟨3525825,3807311⟩,
  ⟨3525745,3807236⟩,
  ⟨3525665,3807162⟩,
  ⟨3525585,3807088⟩,
  ⟨3525505,3807013⟩
]

theorem screenA114500Block06624_06656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06624 screenA114500Boundary06656 screenA114500Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 6624 screenA114500Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows06144_06208 : List CellEndpoint := screenA114500Rows06144_06176++screenA114500Rows06176_06208
theorem screenA114500Block06144_06208 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary06208 screenA114500Rows06144_06208 :=
  screenA114500Block06144_06176.append screenA114500Block06176_06208

def screenA114500Rows06208_06272 : List CellEndpoint := screenA114500Rows06208_06240++screenA114500Rows06240_06272
theorem screenA114500Block06208_06272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06208 screenA114500Boundary06272 screenA114500Rows06208_06272 :=
  screenA114500Block06208_06240.append screenA114500Block06240_06272

def screenA114500Rows06144_06272 : List CellEndpoint := screenA114500Rows06144_06208++screenA114500Rows06208_06272
theorem screenA114500Block06144_06272 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary06272 screenA114500Rows06144_06272 :=
  screenA114500Block06144_06208.append screenA114500Block06208_06272

def screenA114500Rows06272_06336 : List CellEndpoint := screenA114500Rows06272_06304++screenA114500Rows06304_06336
theorem screenA114500Block06272_06336 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06272 screenA114500Boundary06336 screenA114500Rows06272_06336 :=
  screenA114500Block06272_06304.append screenA114500Block06304_06336

def screenA114500Rows06336_06400 : List CellEndpoint := screenA114500Rows06336_06368++screenA114500Rows06368_06400
theorem screenA114500Block06336_06400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06336 screenA114500Boundary06400 screenA114500Rows06336_06400 :=
  screenA114500Block06336_06368.append screenA114500Block06368_06400

def screenA114500Rows06272_06400 : List CellEndpoint := screenA114500Rows06272_06336++screenA114500Rows06336_06400
theorem screenA114500Block06272_06400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06272 screenA114500Boundary06400 screenA114500Rows06272_06400 :=
  screenA114500Block06272_06336.append screenA114500Block06336_06400

def screenA114500Rows06144_06400 : List CellEndpoint := screenA114500Rows06144_06272++screenA114500Rows06272_06400
theorem screenA114500Block06144_06400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary06400 screenA114500Rows06144_06400 :=
  screenA114500Block06144_06272.append screenA114500Block06272_06400

def screenA114500Rows06400_06464 : List CellEndpoint := screenA114500Rows06400_06432++screenA114500Rows06432_06464
theorem screenA114500Block06400_06464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06400 screenA114500Boundary06464 screenA114500Rows06400_06464 :=
  screenA114500Block06400_06432.append screenA114500Block06432_06464

def screenA114500Rows06464_06528 : List CellEndpoint := screenA114500Rows06464_06496++screenA114500Rows06496_06528
theorem screenA114500Block06464_06528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06464 screenA114500Boundary06528 screenA114500Rows06464_06528 :=
  screenA114500Block06464_06496.append screenA114500Block06496_06528

def screenA114500Rows06400_06528 : List CellEndpoint := screenA114500Rows06400_06464++screenA114500Rows06464_06528
theorem screenA114500Block06400_06528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06400 screenA114500Boundary06528 screenA114500Rows06400_06528 :=
  screenA114500Block06400_06464.append screenA114500Block06464_06528

def screenA114500Rows06528_06592 : List CellEndpoint := screenA114500Rows06528_06560++screenA114500Rows06560_06592
theorem screenA114500Block06528_06592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06528 screenA114500Boundary06592 screenA114500Rows06528_06592 :=
  screenA114500Block06528_06560.append screenA114500Block06560_06592

def screenA114500Rows06592_06656 : List CellEndpoint := screenA114500Rows06592_06624++screenA114500Rows06624_06656
theorem screenA114500Block06592_06656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06592 screenA114500Boundary06656 screenA114500Rows06592_06656 :=
  screenA114500Block06592_06624.append screenA114500Block06624_06656

def screenA114500Rows06528_06656 : List CellEndpoint := screenA114500Rows06528_06592++screenA114500Rows06592_06656
theorem screenA114500Block06528_06656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06528 screenA114500Boundary06656 screenA114500Rows06528_06656 :=
  screenA114500Block06528_06592.append screenA114500Block06592_06656

def screenA114500Rows06400_06656 : List CellEndpoint := screenA114500Rows06400_06528++screenA114500Rows06528_06656
theorem screenA114500Block06400_06656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06400 screenA114500Boundary06656 screenA114500Rows06400_06656 :=
  screenA114500Block06400_06528.append screenA114500Block06528_06656

def screenA114500Rows06144_06656 : List CellEndpoint := screenA114500Rows06144_06400++screenA114500Rows06400_06656
theorem screenA114500Block06144_06656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary06144 screenA114500Boundary06656 screenA114500Rows06144_06656 :=
  screenA114500Block06144_06400.append screenA114500Block06400_06656

end V8.RealModel.ScreenGrid
