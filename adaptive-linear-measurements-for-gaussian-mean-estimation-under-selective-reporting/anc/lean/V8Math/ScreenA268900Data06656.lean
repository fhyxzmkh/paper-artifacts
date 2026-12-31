import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows06656_06688 : List CellEndpoint := [
  ⟨3758429,4025109⟩,
  ⟨3758353,4025038⟩,
  ⟨3758278,4024968⟩,
  ⟨3758203,4024897⟩,
  ⟨3758128,4024826⟩,
  ⟨3758052,4024756⟩,
  ⟨3757977,4024685⟩,
  ⟨3757902,4024614⟩,
  ⟨3757826,4024544⟩,
  ⟨3757751,4024473⟩,
  ⟨3757676,4024402⟩,
  ⟨3757601,4024332⟩,
  ⟨3757526,4024261⟩,
  ⟨3757450,4024191⟩,
  ⟨3757375,4024120⟩,
  ⟨3757300,4024049⟩,
  ⟨3757225,4023979⟩,
  ⟨3757150,4023908⟩,
  ⟨3757074,4023838⟩,
  ⟨3756999,4023767⟩,
  ⟨3756924,4023697⟩,
  ⟨3756849,4023626⟩,
  ⟨3756774,4023556⟩,
  ⟨3756699,4023485⟩,
  ⟨3756624,4023415⟩,
  ⟨3756549,4023344⟩,
  ⟨3756474,4023274⟩,
  ⟨3756398,4023203⟩,
  ⟨3756323,4023133⟩,
  ⟨3756248,4023062⟩,
  ⟨3756173,4022992⟩,
  ⟨3756098,4022922⟩
]

theorem screenA268900Block06656_06688 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06656 screenA268900Boundary06688 screenA268900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6656 screenA268900Rows06656_06688 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06688_06720 : List CellEndpoint := [
  ⟨3756023,4022851⟩,
  ⟨3755948,4022781⟩,
  ⟨3755873,4022710⟩,
  ⟨3755798,4022640⟩,
  ⟨3755723,4022570⟩,
  ⟨3755648,4022499⟩,
  ⟨3755573,4022429⟩,
  ⟨3755498,4022359⟩,
  ⟨3755424,4022288⟩,
  ⟨3755349,4022218⟩,
  ⟨3755274,4022148⟩,
  ⟨3755199,4022077⟩,
  ⟨3755124,4022007⟩,
  ⟨3755049,4021937⟩,
  ⟨3754974,4021866⟩,
  ⟨3754899,4021796⟩,
  ⟨3754824,4021726⟩,
  ⟨3754750,4021656⟩,
  ⟨3754675,4021585⟩,
  ⟨3754600,4021515⟩,
  ⟨3754525,4021445⟩,
  ⟨3754450,4021375⟩,
  ⟨3754375,4021304⟩,
  ⟨3754301,4021234⟩,
  ⟨3754226,4021164⟩,
  ⟨3754151,4021094⟩,
  ⟨3754076,4021024⟩,
  ⟨3754002,4020954⟩,
  ⟨3753927,4020883⟩,
  ⟨3753852,4020813⟩,
  ⟨3753777,4020743⟩,
  ⟨3753703,4020673⟩
]

theorem screenA268900Block06688_06720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06688 screenA268900Boundary06720 screenA268900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6688 screenA268900Rows06688_06720 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06720_06752 : List CellEndpoint := [
  ⟨3753628,4020603⟩,
  ⟨3753553,4020533⟩,
  ⟨3753479,4020463⟩,
  ⟨3753404,4020393⟩,
  ⟨3753329,4020323⟩,
  ⟨3753255,4020253⟩,
  ⟨3753180,4020182⟩,
  ⟨3753105,4020112⟩,
  ⟨3753031,4020042⟩,
  ⟨3752956,4019972⟩,
  ⟨3752881,4019902⟩,
  ⟨3752807,4019832⟩,
  ⟨3752732,4019762⟩,
  ⟨3752658,4019692⟩,
  ⟨3752583,4019622⟩,
  ⟨3752509,4019552⟩,
  ⟨3752434,4019482⟩,
  ⟨3752359,4019412⟩,
  ⟨3752285,4019343⟩,
  ⟨3752210,4019273⟩,
  ⟨3752136,4019203⟩,
  ⟨3752061,4019133⟩,
  ⟨3751987,4019063⟩,
  ⟨3751912,4018993⟩,
  ⟨3751838,4018923⟩,
  ⟨3751763,4018853⟩,
  ⟨3751689,4018783⟩,
  ⟨3751615,4018713⟩,
  ⟨3751540,4018644⟩,
  ⟨3751466,4018574⟩,
  ⟨3751391,4018504⟩,
  ⟨3751317,4018434⟩
]

theorem screenA268900Block06720_06752 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06720 screenA268900Boundary06752 screenA268900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6720 screenA268900Rows06720_06752 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06752_06784 : List CellEndpoint := [
  ⟨3751242,4018364⟩,
  ⟨3751168,4018295⟩,
  ⟨3751094,4018225⟩,
  ⟨3751019,4018155⟩,
  ⟨3750945,4018085⟩,
  ⟨3750871,4018015⟩,
  ⟨3750796,4017946⟩,
  ⟨3750722,4017876⟩,
  ⟨3750648,4017806⟩,
  ⟨3750573,4017736⟩,
  ⟨3750499,4017667⟩,
  ⟨3750425,4017597⟩,
  ⟨3750350,4017527⟩,
  ⟨3750276,4017458⟩,
  ⟨3750202,4017388⟩,
  ⟨3750128,4017318⟩,
  ⟨3750053,4017249⟩,
  ⟨3749979,4017179⟩,
  ⟨3749905,4017109⟩,
  ⟨3749831,4017040⟩,
  ⟨3749756,4016970⟩,
  ⟨3749682,4016900⟩,
  ⟨3749608,4016831⟩,
  ⟨3749534,4016761⟩,
  ⟨3749460,4016692⟩,
  ⟨3749386,4016622⟩,
  ⟨3749311,4016552⟩,
  ⟨3749237,4016483⟩,
  ⟨3749163,4016413⟩,
  ⟨3749089,4016344⟩,
  ⟨3749015,4016274⟩,
  ⟨3748941,4016205⟩
]

theorem screenA268900Block06752_06784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06752 screenA268900Boundary06784 screenA268900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6752 screenA268900Rows06752_06784 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06784_06816 : List CellEndpoint := [
  ⟨3748867,4016135⟩,
  ⟨3748793,4016066⟩,
  ⟨3748718,4015996⟩,
  ⟨3748644,4015927⟩,
  ⟨3748570,4015857⟩,
  ⟨3748496,4015788⟩,
  ⟨3748422,4015718⟩,
  ⟨3748348,4015649⟩,
  ⟨3748274,4015579⟩,
  ⟨3748200,4015510⟩,
  ⟨3748126,4015440⟩,
  ⟨3748052,4015371⟩,
  ⟨3747978,4015302⟩,
  ⟨3747904,4015232⟩,
  ⟨3747830,4015163⟩,
  ⟨3747756,4015093⟩,
  ⟨3747682,4015024⟩,
  ⟨3747608,4014955⟩,
  ⟨3747535,4014885⟩,
  ⟨3747461,4014816⟩,
  ⟨3747387,4014747⟩,
  ⟨3747313,4014677⟩,
  ⟨3747239,4014608⟩,
  ⟨3747165,4014539⟩,
  ⟨3747091,4014469⟩,
  ⟨3747017,4014400⟩,
  ⟨3746943,4014331⟩,
  ⟨3746870,4014262⟩,
  ⟨3746796,4014192⟩,
  ⟨3746722,4014123⟩,
  ⟨3746648,4014054⟩,
  ⟨3746574,4013985⟩
]

theorem screenA268900Block06784_06816 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06784 screenA268900Boundary06816 screenA268900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6784 screenA268900Rows06784_06816 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06816_06848 : List CellEndpoint := [
  ⟨3746501,4013915⟩,
  ⟨3746427,4013846⟩,
  ⟨3746353,4013777⟩,
  ⟨3746279,4013708⟩,
  ⟨3746205,4013639⟩,
  ⟨3746132,4013569⟩,
  ⟨3746058,4013500⟩,
  ⟨3745984,4013431⟩,
  ⟨3745911,4013362⟩,
  ⟨3745837,4013293⟩,
  ⟨3745763,4013224⟩,
  ⟨3745689,4013154⟩,
  ⟨3745616,4013085⟩,
  ⟨3745542,4013016⟩,
  ⟨3745468,4012947⟩,
  ⟨3745395,4012878⟩,
  ⟨3745321,4012809⟩,
  ⟨3745248,4012740⟩,
  ⟨3745174,4012671⟩,
  ⟨3745100,4012602⟩,
  ⟨3745027,4012533⟩,
  ⟨3744953,4012464⟩,
  ⟨3744880,4012395⟩,
  ⟨3744806,4012326⟩,
  ⟨3744732,4012257⟩,
  ⟨3744659,4012188⟩,
  ⟨3744585,4012119⟩,
  ⟨3744512,4012050⟩,
  ⟨3744438,4011981⟩,
  ⟨3744365,4011912⟩,
  ⟨3744291,4011843⟩,
  ⟨3744218,4011774⟩
]

theorem screenA268900Block06816_06848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06816 screenA268900Boundary06848 screenA268900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6816 screenA268900Rows06816_06848 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06848_06880 : List CellEndpoint := [
  ⟨3744144,4011705⟩,
  ⟨3744071,4011636⟩,
  ⟨3743997,4011567⟩,
  ⟨3743924,4011498⟩,
  ⟨3743850,4011429⟩,
  ⟨3743777,4011360⟩,
  ⟨3743703,4011291⟩,
  ⟨3743630,4011223⟩,
  ⟨3743557,4011154⟩,
  ⟨3743483,4011085⟩,
  ⟨3743410,4011016⟩,
  ⟨3743336,4010947⟩,
  ⟨3743263,4010878⟩,
  ⟨3743190,4010809⟩,
  ⟨3743116,4010741⟩,
  ⟨3743043,4010672⟩,
  ⟨3742970,4010603⟩,
  ⟨3742896,4010534⟩,
  ⟨3742823,4010465⟩,
  ⟨3742750,4010397⟩,
  ⟨3742676,4010328⟩,
  ⟨3742603,4010259⟩,
  ⟨3742530,4010190⟩,
  ⟨3742456,4010122⟩,
  ⟨3742383,4010053⟩,
  ⟨3742310,4009984⟩,
  ⟨3742237,4009916⟩,
  ⟨3742163,4009847⟩,
  ⟨3742090,4009778⟩,
  ⟨3742017,4009710⟩,
  ⟨3741944,4009641⟩,
  ⟨3741870,4009572⟩
]

theorem screenA268900Block06848_06880 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06848 screenA268900Boundary06880 screenA268900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6848 screenA268900Rows06848_06880 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06880_06912 : List CellEndpoint := [
  ⟨3741797,4009504⟩,
  ⟨3741724,4009435⟩,
  ⟨3741651,4009366⟩,
  ⟨3741578,4009298⟩,
  ⟨3741505,4009229⟩,
  ⟨3741431,4009160⟩,
  ⟨3741358,4009092⟩,
  ⟨3741285,4009023⟩,
  ⟨3741212,4008955⟩,
  ⟨3741139,4008886⟩,
  ⟨3741066,4008818⟩,
  ⟨3740993,4008749⟩,
  ⟨3740920,4008680⟩,
  ⟨3740846,4008612⟩,
  ⟨3740773,4008543⟩,
  ⟨3740700,4008475⟩,
  ⟨3740627,4008406⟩,
  ⟨3740554,4008338⟩,
  ⟨3740481,4008269⟩,
  ⟨3740408,4008201⟩,
  ⟨3740335,4008132⟩,
  ⟨3740262,4008064⟩,
  ⟨3740189,4007995⟩,
  ⟨3740116,4007927⟩,
  ⟨3740043,4007859⟩,
  ⟨3739970,4007790⟩,
  ⟨3739897,4007722⟩,
  ⟨3739824,4007653⟩,
  ⟨3739751,4007585⟩,
  ⟨3739678,4007517⟩,
  ⟨3739605,4007448⟩,
  ⟨3739533,4007380⟩
]

theorem screenA268900Block06880_06912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06880 screenA268900Boundary06912 screenA268900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6880 screenA268900Rows06880_06912 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06656_06720 : List CellEndpoint := screenA268900Rows06656_06688++screenA268900Rows06688_06720
theorem screenA268900Block06656_06720 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06656 screenA268900Boundary06720 screenA268900Rows06656_06720 :=
  screenA268900Block06656_06688.append screenA268900Block06688_06720

def screenA268900Rows06720_06784 : List CellEndpoint := screenA268900Rows06720_06752++screenA268900Rows06752_06784
theorem screenA268900Block06720_06784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06720 screenA268900Boundary06784 screenA268900Rows06720_06784 :=
  screenA268900Block06720_06752.append screenA268900Block06752_06784

def screenA268900Rows06656_06784 : List CellEndpoint := screenA268900Rows06656_06720++screenA268900Rows06720_06784
theorem screenA268900Block06656_06784 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06656 screenA268900Boundary06784 screenA268900Rows06656_06784 :=
  screenA268900Block06656_06720.append screenA268900Block06720_06784

def screenA268900Rows06784_06848 : List CellEndpoint := screenA268900Rows06784_06816++screenA268900Rows06816_06848
theorem screenA268900Block06784_06848 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06784 screenA268900Boundary06848 screenA268900Rows06784_06848 :=
  screenA268900Block06784_06816.append screenA268900Block06816_06848

def screenA268900Rows06848_06912 : List CellEndpoint := screenA268900Rows06848_06880++screenA268900Rows06880_06912
theorem screenA268900Block06848_06912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06848 screenA268900Boundary06912 screenA268900Rows06848_06912 :=
  screenA268900Block06848_06880.append screenA268900Block06880_06912

def screenA268900Rows06784_06912 : List CellEndpoint := screenA268900Rows06784_06848++screenA268900Rows06848_06912
theorem screenA268900Block06784_06912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06784 screenA268900Boundary06912 screenA268900Rows06784_06912 :=
  screenA268900Block06784_06848.append screenA268900Block06848_06912

def screenA268900Rows06656_06912 : List CellEndpoint := screenA268900Rows06656_06784++screenA268900Rows06784_06912
theorem screenA268900Block06656_06912 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06656 screenA268900Boundary06912 screenA268900Rows06656_06912 :=
  screenA268900Block06656_06784.append screenA268900Block06784_06912

end V8.RealModel.ScreenGrid
