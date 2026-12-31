import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows04608_04640 : List CellEndpoint := [
  ⟨3773771,4039480⟩,
  ⟨3773662,4039379⟩,
  ⟨3773554,4039277⟩,
  ⟨3773446,4039175⟩,
  ⟨3773338,4039073⟩,
  ⟨3773230,4038972⟩,
  ⟨3773122,4038870⟩,
  ⟨3773013,4038768⟩,
  ⟨3772905,4038667⟩,
  ⟨3772797,4038565⟩,
  ⟨3772689,4038463⟩,
  ⟨3772581,4038362⟩,
  ⟨3772473,4038260⟩,
  ⟨3772365,4038159⟩,
  ⟨3772257,4038057⟩,
  ⟨3772149,4037956⟩,
  ⟨3772041,4037854⟩,
  ⟨3771933,4037753⟩,
  ⟨3771826,4037651⟩,
  ⟨3771718,4037550⟩,
  ⟨3771610,4037448⟩,
  ⟨3771502,4037347⟩,
  ⟨3771394,4037246⟩,
  ⟨3771286,4037144⟩,
  ⟨3771179,4037043⟩,
  ⟨3771071,4036941⟩,
  ⟨3770963,4036840⟩,
  ⟨3770856,4036739⟩,
  ⟨3770748,4036638⟩,
  ⟨3770640,4036536⟩,
  ⟨3770533,4036435⟩,
  ⟨3770425,4036334⟩
]

theorem screenA142000Block04608_04640 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04608 screenA142000Boundary04640 screenA142000Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4608 screenA142000Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04640_04672 : List CellEndpoint := [
  ⟨3770317,4036233⟩,
  ⟨3770210,4036132⟩,
  ⟨3770102,4036030⟩,
  ⟨3769995,4035929⟩,
  ⟨3769887,4035828⟩,
  ⟨3769780,4035727⟩,
  ⟨3769672,4035626⟩,
  ⟨3769565,4035525⟩,
  ⟨3769457,4035424⟩,
  ⟨3769350,4035323⟩,
  ⟨3769242,4035222⟩,
  ⟨3769135,4035121⟩,
  ⟨3769028,4035020⟩,
  ⟨3768920,4034919⟩,
  ⟨3768813,4034818⟩,
  ⟨3768706,4034717⟩,
  ⟨3768599,4034616⟩,
  ⟨3768491,4034516⟩,
  ⟨3768384,4034415⟩,
  ⟨3768277,4034314⟩,
  ⟨3768170,4034213⟩,
  ⟨3768062,4034112⟩,
  ⟨3767955,4034012⟩,
  ⟨3767848,4033911⟩,
  ⟨3767741,4033810⟩,
  ⟨3767634,4033709⟩,
  ⟨3767527,4033609⟩,
  ⟨3767420,4033508⟩,
  ⟨3767313,4033407⟩,
  ⟨3767206,4033307⟩,
  ⟨3767099,4033206⟩,
  ⟨3766992,4033106⟩
]

theorem screenA142000Block04640_04672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04640 screenA142000Boundary04672 screenA142000Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4640 screenA142000Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04672_04704 : List CellEndpoint := [
  ⟨3766885,4033005⟩,
  ⟨3766778,4032904⟩,
  ⟨3766671,4032804⟩,
  ⟨3766564,4032703⟩,
  ⟨3766457,4032603⟩,
  ⟨3766350,4032502⟩,
  ⟨3766244,4032402⟩,
  ⟨3766137,4032302⟩,
  ⟨3766030,4032201⟩,
  ⟨3765923,4032101⟩,
  ⟨3765817,4032000⟩,
  ⟨3765710,4031900⟩,
  ⟨3765603,4031800⟩,
  ⟨3765496,4031699⟩,
  ⟨3765390,4031599⟩,
  ⟨3765283,4031499⟩,
  ⟨3765176,4031399⟩,
  ⟨3765070,4031298⟩,
  ⟨3764963,4031198⟩,
  ⟨3764857,4031098⟩,
  ⟨3764750,4030998⟩,
  ⟨3764644,4030898⟩,
  ⟨3764537,4030797⟩,
  ⟨3764431,4030697⟩,
  ⟨3764324,4030597⟩,
  ⟨3764218,4030497⟩,
  ⟨3764111,4030397⟩,
  ⟨3764005,4030297⟩,
  ⟨3763898,4030197⟩,
  ⟨3763792,4030097⟩,
  ⟨3763686,4029997⟩,
  ⟨3763579,4029897⟩
]

theorem screenA142000Block04672_04704 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04672 screenA142000Boundary04704 screenA142000Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4672 screenA142000Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04704_04736 : List CellEndpoint := [
  ⟨3763473,4029797⟩,
  ⟨3763367,4029697⟩,
  ⟨3763261,4029597⟩,
  ⟨3763154,4029497⟩,
  ⟨3763048,4029397⟩,
  ⟨3762942,4029297⟩,
  ⟨3762836,4029198⟩,
  ⟨3762729,4029098⟩,
  ⟨3762623,4028998⟩,
  ⟨3762517,4028898⟩,
  ⟨3762411,4028798⟩,
  ⟨3762305,4028699⟩,
  ⟨3762199,4028599⟩,
  ⟨3762093,4028499⟩,
  ⟨3761987,4028400⟩,
  ⟨3761881,4028300⟩,
  ⟨3761775,4028200⟩,
  ⟨3761669,4028101⟩,
  ⟨3761563,4028001⟩,
  ⟨3761457,4027901⟩,
  ⟨3761351,4027802⟩,
  ⟨3761245,4027702⟩,
  ⟨3761139,4027603⟩,
  ⟨3761033,4027503⟩,
  ⟨3760928,4027404⟩,
  ⟨3760822,4027304⟩,
  ⟨3760716,4027205⟩,
  ⟨3760610,4027105⟩,
  ⟨3760504,4027006⟩,
  ⟨3760399,4026907⟩,
  ⟨3760293,4026807⟩,
  ⟨3760187,4026708⟩
]

theorem screenA142000Block04704_04736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04704 screenA142000Boundary04736 screenA142000Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4704 screenA142000Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04736_04768 : List CellEndpoint := [
  ⟨3760082,4026608⟩,
  ⟨3759976,4026509⟩,
  ⟨3759870,4026410⟩,
  ⟨3759765,4026310⟩,
  ⟨3759659,4026211⟩,
  ⟨3759553,4026112⟩,
  ⟨3759448,4026013⟩,
  ⟨3759342,4025913⟩,
  ⟨3759237,4025814⟩,
  ⟨3759131,4025715⟩,
  ⟨3759026,4025616⟩,
  ⟨3758920,4025517⟩,
  ⟨3758815,4025418⟩,
  ⟨3758710,4025319⟩,
  ⟨3758604,4025219⟩,
  ⟨3758499,4025120⟩,
  ⟨3758393,4025021⟩,
  ⟨3758288,4024922⟩,
  ⟨3758183,4024823⟩,
  ⟨3758077,4024724⟩,
  ⟨3757972,4024625⟩,
  ⟨3757867,4024526⟩,
  ⟨3757762,4024427⟩,
  ⟨3757656,4024329⟩,
  ⟨3757551,4024230⟩,
  ⟨3757446,4024131⟩,
  ⟨3757341,4024032⟩,
  ⟨3757236,4023933⟩,
  ⟨3757130,4023834⟩,
  ⟨3757025,4023735⟩,
  ⟨3756920,4023637⟩,
  ⟨3756815,4023538⟩
]

theorem screenA142000Block04736_04768 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04736 screenA142000Boundary04768 screenA142000Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4736 screenA142000Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04768_04800 : List CellEndpoint := [
  ⟨3756710,4023439⟩,
  ⟨3756605,4023340⟩,
  ⟨3756500,4023242⟩,
  ⟨3756395,4023143⟩,
  ⟨3756290,4023044⟩,
  ⟨3756185,4022946⟩,
  ⟨3756080,4022847⟩,
  ⟨3755975,4022748⟩,
  ⟨3755870,4022650⟩,
  ⟨3755765,4022551⟩,
  ⟨3755661,4022453⟩,
  ⟨3755556,4022354⟩,
  ⟨3755451,4022255⟩,
  ⟨3755346,4022157⟩,
  ⟨3755241,4022058⟩,
  ⟨3755137,4021960⟩,
  ⟨3755032,4021862⟩,
  ⟨3754927,4021763⟩,
  ⟨3754822,4021665⟩,
  ⟨3754718,4021566⟩,
  ⟨3754613,4021468⟩,
  ⟨3754508,4021369⟩,
  ⟨3754404,4021271⟩,
  ⟨3754299,4021173⟩,
  ⟨3754195,4021074⟩,
  ⟨3754090,4020976⟩,
  ⟨3753985,4020878⟩,
  ⟨3753881,4020780⟩,
  ⟨3753776,4020681⟩,
  ⟨3753672,4020583⟩,
  ⟨3753567,4020485⟩,
  ⟨3753463,4020387⟩
]

theorem screenA142000Block04768_04800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04768 screenA142000Boundary04800 screenA142000Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4768 screenA142000Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04800_04832 : List CellEndpoint := [
  ⟨3753358,4020289⟩,
  ⟨3753254,4020191⟩,
  ⟨3753150,4020092⟩,
  ⟨3753045,4019994⟩,
  ⟨3752941,4019896⟩,
  ⟨3752837,4019798⟩,
  ⟨3752732,4019700⟩,
  ⟨3752628,4019602⟩,
  ⟨3752524,4019504⟩,
  ⟨3752419,4019406⟩,
  ⟨3752315,4019308⟩,
  ⟨3752211,4019210⟩,
  ⟨3752107,4019112⟩,
  ⟨3752002,4019014⟩,
  ⟨3751898,4018916⟩,
  ⟨3751794,4018818⟩,
  ⟨3751690,4018721⟩,
  ⟨3751586,4018623⟩,
  ⟨3751482,4018525⟩,
  ⟨3751378,4018427⟩,
  ⟨3751274,4018329⟩,
  ⟨3751170,4018231⟩,
  ⟨3751066,4018134⟩,
  ⟨3750962,4018036⟩,
  ⟨3750858,4017938⟩,
  ⟨3750754,4017840⟩,
  ⟨3750650,4017743⟩,
  ⟨3750546,4017645⟩,
  ⟨3750442,4017547⟩,
  ⟨3750338,4017450⟩,
  ⟨3750234,4017352⟩,
  ⟨3750130,4017255⟩
]

theorem screenA142000Block04800_04832 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04800 screenA142000Boundary04832 screenA142000Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4800 screenA142000Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04832_04864 : List CellEndpoint := [
  ⟨3750026,4017157⟩,
  ⟨3749923,4017059⟩,
  ⟨3749819,4016962⟩,
  ⟨3749715,4016864⟩,
  ⟨3749611,4016767⟩,
  ⟨3749508,4016669⟩,
  ⟨3749404,4016572⟩,
  ⟨3749300,4016474⟩,
  ⟨3749196,4016377⟩,
  ⟨3749093,4016280⟩,
  ⟨3748989,4016182⟩,
  ⟨3748885,4016085⟩,
  ⟨3748782,4015987⟩,
  ⟨3748678,4015890⟩,
  ⟨3748575,4015793⟩,
  ⟨3748471,4015695⟩,
  ⟨3748368,4015598⟩,
  ⟨3748264,4015501⟩,
  ⟨3748161,4015404⟩,
  ⟨3748057,4015306⟩,
  ⟨3747954,4015209⟩,
  ⟨3747850,4015112⟩,
  ⟨3747747,4015015⟩,
  ⟨3747643,4014918⟩,
  ⟨3747540,4014820⟩,
  ⟨3747437,4014723⟩,
  ⟨3747333,4014626⟩,
  ⟨3747230,4014529⟩,
  ⟨3747127,4014432⟩,
  ⟨3747023,4014335⟩,
  ⟨3746920,4014238⟩,
  ⟨3746817,4014141⟩
]

theorem screenA142000Block04832_04864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04832 screenA142000Boundary04864 screenA142000Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4832 screenA142000Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04864_04896 : List CellEndpoint := [
  ⟨3746714,4014044⟩,
  ⟨3746610,4013947⟩,
  ⟨3746507,4013850⟩,
  ⟨3746404,4013753⟩,
  ⟨3746301,4013656⟩,
  ⟨3746198,4013559⟩,
  ⟨3746095,4013462⟩,
  ⟨3745991,4013365⟩,
  ⟨3745888,4013268⟩,
  ⟨3745785,4013172⟩,
  ⟨3745682,4013075⟩,
  ⟨3745579,4012978⟩,
  ⟨3745476,4012881⟩,
  ⟨3745373,4012784⟩,
  ⟨3745270,4012688⟩,
  ⟨3745167,4012591⟩,
  ⟨3745064,4012494⟩,
  ⟨3744961,4012397⟩,
  ⟨3744858,4012301⟩,
  ⟨3744756,4012204⟩,
  ⟨3744653,4012107⟩,
  ⟨3744550,4012011⟩,
  ⟨3744447,4011914⟩,
  ⟨3744344,4011818⟩,
  ⟨3744241,4011721⟩,
  ⟨3744139,4011624⟩,
  ⟨3744036,4011528⟩,
  ⟨3743933,4011431⟩,
  ⟨3743831,4011335⟩,
  ⟨3743728,4011238⟩,
  ⟨3743625,4011142⟩,
  ⟨3743522,4011045⟩
]

theorem screenA142000Block04864_04896 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04864 screenA142000Boundary04896 screenA142000Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4864 screenA142000Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04896_04928 : List CellEndpoint := [
  ⟨3743420,4010949⟩,
  ⟨3743317,4010852⟩,
  ⟨3743215,4010756⟩,
  ⟨3743112,4010660⟩,
  ⟨3743009,4010563⟩,
  ⟨3742907,4010467⟩,
  ⟨3742804,4010371⟩,
  ⟨3742702,4010274⟩,
  ⟨3742599,4010178⟩,
  ⟨3742497,4010082⟩,
  ⟨3742394,4009985⟩,
  ⟨3742292,4009889⟩,
  ⟨3742190,4009793⟩,
  ⟨3742087,4009697⟩,
  ⟨3741985,4009601⟩,
  ⟨3741882,4009504⟩,
  ⟨3741780,4009408⟩,
  ⟨3741678,4009312⟩,
  ⟨3741575,4009216⟩,
  ⟨3741473,4009120⟩,
  ⟨3741371,4009024⟩,
  ⟨3741269,4008928⟩,
  ⟨3741166,4008832⟩,
  ⟨3741064,4008736⟩,
  ⟨3740962,4008640⟩,
  ⟨3740860,4008544⟩,
  ⟨3740758,4008448⟩,
  ⟨3740655,4008352⟩,
  ⟨3740553,4008256⟩,
  ⟨3740451,4008160⟩,
  ⟨3740349,4008064⟩,
  ⟨3740247,4007968⟩
]

theorem screenA142000Block04896_04928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04896 screenA142000Boundary04928 screenA142000Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4896 screenA142000Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04928_04960 : List CellEndpoint := [
  ⟨3740145,4007872⟩,
  ⟨3740043,4007776⟩,
  ⟨3739941,4007680⟩,
  ⟨3739839,4007584⟩,
  ⟨3739737,4007489⟩,
  ⟨3739635,4007393⟩,
  ⟨3739533,4007297⟩,
  ⟨3739431,4007201⟩,
  ⟨3739329,4007106⟩,
  ⟨3739227,4007010⟩,
  ⟨3739125,4006914⟩,
  ⟨3739023,4006818⟩,
  ⟨3738922,4006723⟩,
  ⟨3738820,4006627⟩,
  ⟨3738718,4006531⟩,
  ⟨3738616,4006436⟩,
  ⟨3738514,4006340⟩,
  ⟨3738413,4006245⟩,
  ⟨3738311,4006149⟩,
  ⟨3738209,4006054⟩,
  ⟨3738107,4005958⟩,
  ⟨3738006,4005862⟩,
  ⟨3737904,4005767⟩,
  ⟨3737802,4005671⟩,
  ⟨3737701,4005576⟩,
  ⟨3737599,4005481⟩,
  ⟨3737498,4005385⟩,
  ⟨3737396,4005290⟩,
  ⟨3737295,4005194⟩,
  ⟨3737193,4005099⟩,
  ⟨3737091,4005004⟩,
  ⟨3736990,4004908⟩
]

theorem screenA142000Block04928_04960 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04928 screenA142000Boundary04960 screenA142000Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4928 screenA142000Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04960_04992 : List CellEndpoint := [
  ⟨3736888,4004813⟩,
  ⟨3736787,4004718⟩,
  ⟨3736686,4004622⟩,
  ⟨3736584,4004527⟩,
  ⟨3736483,4004432⟩,
  ⟨3736381,4004337⟩,
  ⟨3736280,4004241⟩,
  ⟨3736179,4004146⟩,
  ⟨3736077,4004051⟩,
  ⟨3735976,4003956⟩,
  ⟨3735875,4003861⟩,
  ⟨3735773,4003765⟩,
  ⟨3735672,4003670⟩,
  ⟨3735571,4003575⟩,
  ⟨3735470,4003480⟩,
  ⟨3735368,4003385⟩,
  ⟨3735267,4003290⟩,
  ⟨3735166,4003195⟩,
  ⟨3735065,4003100⟩,
  ⟨3734964,4003005⟩,
  ⟨3734863,4002910⟩,
  ⟨3734761,4002815⟩,
  ⟨3734660,4002720⟩,
  ⟨3734559,4002625⟩,
  ⟨3734458,4002530⟩,
  ⟨3734357,4002435⟩,
  ⟨3734256,4002340⟩,
  ⟨3734155,4002245⟩,
  ⟨3734054,4002151⟩,
  ⟨3733953,4002056⟩,
  ⟨3733852,4001961⟩,
  ⟨3733751,4001866⟩
]

theorem screenA142000Block04960_04992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04960 screenA142000Boundary04992 screenA142000Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4960 screenA142000Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04992_05024 : List CellEndpoint := [
  ⟨3733650,4001771⟩,
  ⟨3733550,4001677⟩,
  ⟨3733449,4001582⟩,
  ⟨3733348,4001487⟩,
  ⟨3733247,4001392⟩,
  ⟨3733146,4001298⟩,
  ⟨3733045,4001203⟩,
  ⟨3732945,4001108⟩,
  ⟨3732844,4001014⟩,
  ⟨3732743,4000919⟩,
  ⟨3732642,4000824⟩,
  ⟨3732542,4000730⟩,
  ⟨3732441,4000635⟩,
  ⟨3732340,4000541⟩,
  ⟨3732240,4000446⟩,
  ⟨3732139,4000352⟩,
  ⟨3732038,4000257⟩,
  ⟨3731938,4000163⟩,
  ⟨3731837,4000068⟩,
  ⟨3731736,3999974⟩,
  ⟨3731636,3999879⟩,
  ⟨3731535,3999785⟩,
  ⟨3731435,3999690⟩,
  ⟨3731334,3999596⟩,
  ⟨3731234,3999502⟩,
  ⟨3731133,3999407⟩,
  ⟨3731033,3999313⟩,
  ⟨3730933,3999219⟩,
  ⟨3730832,3999124⟩,
  ⟨3730732,3999030⟩,
  ⟨3730631,3998936⟩,
  ⟨3730531,3998841⟩
]

theorem screenA142000Block04992_05024 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04992 screenA142000Boundary05024 screenA142000Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 4992 screenA142000Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05024_05056 : List CellEndpoint := [
  ⟨3730431,3998747⟩,
  ⟨3730330,3998653⟩,
  ⟨3730230,3998559⟩,
  ⟨3730130,3998465⟩,
  ⟨3730029,3998370⟩,
  ⟨3729929,3998276⟩,
  ⟨3729829,3998182⟩,
  ⟨3729729,3998088⟩,
  ⟨3729628,3997994⟩,
  ⟨3729528,3997900⟩,
  ⟨3729428,3997806⟩,
  ⟨3729328,3997712⟩,
  ⟨3729228,3997618⟩,
  ⟨3729128,3997524⟩,
  ⟨3729027,3997430⟩,
  ⟨3728927,3997336⟩,
  ⟨3728827,3997242⟩,
  ⟨3728727,3997148⟩,
  ⟨3728627,3997054⟩,
  ⟨3728527,3996960⟩,
  ⟨3728427,3996866⟩,
  ⟨3728327,3996772⟩,
  ⟨3728227,3996678⟩,
  ⟨3728127,3996584⟩,
  ⟨3728027,3996490⟩,
  ⟨3727927,3996397⟩,
  ⟨3727828,3996303⟩,
  ⟨3727728,3996209⟩,
  ⟨3727628,3996115⟩,
  ⟨3727528,3996021⟩,
  ⟨3727428,3995928⟩,
  ⟨3727328,3995834⟩
]

theorem screenA142000Block05024_05056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05024 screenA142000Boundary05056 screenA142000Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5024 screenA142000Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05056_05088 : List CellEndpoint := [
  ⟨3727228,3995740⟩,
  ⟨3727129,3995647⟩,
  ⟨3727029,3995553⟩,
  ⟨3726929,3995459⟩,
  ⟨3726829,3995366⟩,
  ⟨3726730,3995272⟩,
  ⟨3726630,3995178⟩,
  ⟨3726530,3995085⟩,
  ⟨3726431,3994991⟩,
  ⟨3726331,3994898⟩,
  ⟨3726231,3994804⟩,
  ⟨3726132,3994711⟩,
  ⟨3726032,3994617⟩,
  ⟨3725933,3994524⟩,
  ⟨3725833,3994430⟩,
  ⟨3725734,3994337⟩,
  ⟨3725634,3994243⟩,
  ⟨3725535,3994150⟩,
  ⟨3725435,3994056⟩,
  ⟨3725336,3993963⟩,
  ⟨3725236,3993870⟩,
  ⟨3725137,3993776⟩,
  ⟨3725037,3993683⟩,
  ⟨3724938,3993589⟩,
  ⟨3724839,3993496⟩,
  ⟨3724739,3993403⟩,
  ⟨3724640,3993310⟩,
  ⟨3724541,3993216⟩,
  ⟨3724441,3993123⟩,
  ⟨3724342,3993030⟩,
  ⟨3724243,3992937⟩,
  ⟨3724143,3992843⟩
]

theorem screenA142000Block05056_05088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05056 screenA142000Boundary05088 screenA142000Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5056 screenA142000Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows05088_05120 : List CellEndpoint := [
  ⟨3724044,3992750⟩,
  ⟨3723945,3992657⟩,
  ⟨3723846,3992564⟩,
  ⟨3723747,3992471⟩,
  ⟨3723647,3992378⟩,
  ⟨3723548,3992285⟩,
  ⟨3723449,3992191⟩,
  ⟨3723350,3992098⟩,
  ⟨3723251,3992005⟩,
  ⟨3723152,3991912⟩,
  ⟨3723053,3991819⟩,
  ⟨3722954,3991726⟩,
  ⟨3722855,3991633⟩,
  ⟨3722756,3991540⟩,
  ⟨3722657,3991447⟩,
  ⟨3722558,3991354⟩,
  ⟨3722459,3991261⟩,
  ⟨3722360,3991169⟩,
  ⟨3722261,3991076⟩,
  ⟨3722162,3990983⟩,
  ⟨3722063,3990890⟩,
  ⟨3721964,3990797⟩,
  ⟨3721865,3990704⟩,
  ⟨3721766,3990611⟩,
  ⟨3721667,3990519⟩,
  ⟨3721569,3990426⟩,
  ⟨3721470,3990333⟩,
  ⟨3721371,3990240⟩,
  ⟨3721272,3990148⟩,
  ⟨3721173,3990055⟩,
  ⟨3721075,3989962⟩,
  ⟨3720976,3989870⟩
]

theorem screenA142000Block05088_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05088 screenA142000Boundary05120 screenA142000Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 5088 screenA142000Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows04608_04672 : List CellEndpoint := screenA142000Rows04608_04640++screenA142000Rows04640_04672
theorem screenA142000Block04608_04672 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04608 screenA142000Boundary04672 screenA142000Rows04608_04672 :=
  screenA142000Block04608_04640.append screenA142000Block04640_04672

def screenA142000Rows04672_04736 : List CellEndpoint := screenA142000Rows04672_04704++screenA142000Rows04704_04736
theorem screenA142000Block04672_04736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04672 screenA142000Boundary04736 screenA142000Rows04672_04736 :=
  screenA142000Block04672_04704.append screenA142000Block04704_04736

def screenA142000Rows04608_04736 : List CellEndpoint := screenA142000Rows04608_04672++screenA142000Rows04672_04736
theorem screenA142000Block04608_04736 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04608 screenA142000Boundary04736 screenA142000Rows04608_04736 :=
  screenA142000Block04608_04672.append screenA142000Block04672_04736

def screenA142000Rows04736_04800 : List CellEndpoint := screenA142000Rows04736_04768++screenA142000Rows04768_04800
theorem screenA142000Block04736_04800 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04736 screenA142000Boundary04800 screenA142000Rows04736_04800 :=
  screenA142000Block04736_04768.append screenA142000Block04768_04800

def screenA142000Rows04800_04864 : List CellEndpoint := screenA142000Rows04800_04832++screenA142000Rows04832_04864
theorem screenA142000Block04800_04864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04800 screenA142000Boundary04864 screenA142000Rows04800_04864 :=
  screenA142000Block04800_04832.append screenA142000Block04832_04864

def screenA142000Rows04736_04864 : List CellEndpoint := screenA142000Rows04736_04800++screenA142000Rows04800_04864
theorem screenA142000Block04736_04864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04736 screenA142000Boundary04864 screenA142000Rows04736_04864 :=
  screenA142000Block04736_04800.append screenA142000Block04800_04864

def screenA142000Rows04608_04864 : List CellEndpoint := screenA142000Rows04608_04736++screenA142000Rows04736_04864
theorem screenA142000Block04608_04864 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04608 screenA142000Boundary04864 screenA142000Rows04608_04864 :=
  screenA142000Block04608_04736.append screenA142000Block04736_04864

def screenA142000Rows04864_04928 : List CellEndpoint := screenA142000Rows04864_04896++screenA142000Rows04896_04928
theorem screenA142000Block04864_04928 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04864 screenA142000Boundary04928 screenA142000Rows04864_04928 :=
  screenA142000Block04864_04896.append screenA142000Block04896_04928

def screenA142000Rows04928_04992 : List CellEndpoint := screenA142000Rows04928_04960++screenA142000Rows04960_04992
theorem screenA142000Block04928_04992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04928 screenA142000Boundary04992 screenA142000Rows04928_04992 :=
  screenA142000Block04928_04960.append screenA142000Block04960_04992

def screenA142000Rows04864_04992 : List CellEndpoint := screenA142000Rows04864_04928++screenA142000Rows04928_04992
theorem screenA142000Block04864_04992 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04864 screenA142000Boundary04992 screenA142000Rows04864_04992 :=
  screenA142000Block04864_04928.append screenA142000Block04928_04992

def screenA142000Rows04992_05056 : List CellEndpoint := screenA142000Rows04992_05024++screenA142000Rows05024_05056
theorem screenA142000Block04992_05056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04992 screenA142000Boundary05056 screenA142000Rows04992_05056 :=
  screenA142000Block04992_05024.append screenA142000Block05024_05056

def screenA142000Rows05056_05120 : List CellEndpoint := screenA142000Rows05056_05088++screenA142000Rows05088_05120
theorem screenA142000Block05056_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary05056 screenA142000Boundary05120 screenA142000Rows05056_05120 :=
  screenA142000Block05056_05088.append screenA142000Block05088_05120

def screenA142000Rows04992_05120 : List CellEndpoint := screenA142000Rows04992_05056++screenA142000Rows05056_05120
theorem screenA142000Block04992_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04992 screenA142000Boundary05120 screenA142000Rows04992_05120 :=
  screenA142000Block04992_05056.append screenA142000Block05056_05120

def screenA142000Rows04864_05120 : List CellEndpoint := screenA142000Rows04864_04992++screenA142000Rows04992_05120
theorem screenA142000Block04864_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04864 screenA142000Boundary05120 screenA142000Rows04864_05120 :=
  screenA142000Block04864_04992.append screenA142000Block04992_05120

def screenA142000Rows04608_05120 : List CellEndpoint := screenA142000Rows04608_04864++screenA142000Rows04864_05120
theorem screenA142000Block04608_05120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary04608 screenA142000Boundary05120 screenA142000Rows04608_05120 :=
  screenA142000Block04608_04864.append screenA142000Block04864_05120

end V8.RealModel.ScreenGrid
