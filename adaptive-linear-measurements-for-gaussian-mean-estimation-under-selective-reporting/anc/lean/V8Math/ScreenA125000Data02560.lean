import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows02560_02592 : List CellEndpoint := [
  ⟨4026944,4278444⟩,
  ⟨4026760,4278270⟩,
  ⟨4026576,4278096⟩,
  ⟨4026393,4277922⟩,
  ⟨4026209,4277748⟩,
  ⟨4026026,4277575⟩,
  ⟨4025843,4277401⟩,
  ⟨4025659,4277228⟩,
  ⟨4025476,4277054⟩,
  ⟨4025293,4276881⟩,
  ⟨4025110,4276707⟩,
  ⟨4024927,4276534⟩,
  ⟨4024744,4276361⟩,
  ⟨4024561,4276188⟩,
  ⟨4024378,4276015⟩,
  ⟨4024195,4275842⟩,
  ⟨4024013,4275669⟩,
  ⟨4023830,4275496⟩,
  ⟨4023648,4275323⟩,
  ⟨4023465,4275150⟩,
  ⟨4023283,4274977⟩,
  ⟨4023100,4274805⟩,
  ⟨4022918,4274632⟩,
  ⟨4022736,4274459⟩,
  ⟨4022553,4274287⟩,
  ⟨4022371,4274115⟩,
  ⟨4022189,4273942⟩,
  ⟨4022007,4273770⟩,
  ⟨4021825,4273598⟩,
  ⟨4021643,4273425⟩,
  ⟨4021461,4273253⟩,
  ⟨4021280,4273081⟩
]

theorem screenA125000Block02560_02592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02560 screenA125000Boundary02592 screenA125000Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2560 screenA125000Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02592_02624 : List CellEndpoint := [
  ⟨4021098,4272909⟩,
  ⟨4020916,4272737⟩,
  ⟨4020735,4272565⟩,
  ⟨4020553,4272393⟩,
  ⟨4020372,4272222⟩,
  ⟨4020190,4272050⟩,
  ⟨4020009,4271878⟩,
  ⟨4019828,4271707⟩,
  ⟨4019647,4271535⟩,
  ⟨4019466,4271364⟩,
  ⟨4019284,4271192⟩,
  ⟨4019103,4271021⟩,
  ⟨4018922,4270850⟩,
  ⟨4018742,4270678⟩,
  ⟨4018561,4270507⟩,
  ⟨4018380,4270336⟩,
  ⟨4018199,4270165⟩,
  ⟨4018019,4269994⟩,
  ⟨4017838,4269823⟩,
  ⟨4017658,4269652⟩,
  ⟨4017477,4269481⟩,
  ⟨4017297,4269311⟩,
  ⟨4017116,4269140⟩,
  ⟨4016936,4268969⟩,
  ⟨4016756,4268799⟩,
  ⟨4016576,4268628⟩,
  ⟨4016396,4268458⟩,
  ⟨4016216,4268287⟩,
  ⟨4016036,4268117⟩,
  ⟨4015856,4267947⟩,
  ⟨4015676,4267776⟩,
  ⟨4015496,4267606⟩
]

theorem screenA125000Block02592_02624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02592 screenA125000Boundary02624 screenA125000Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2592 screenA125000Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02624_02656 : List CellEndpoint := [
  ⟨4015316,4267436⟩,
  ⟨4015137,4267266⟩,
  ⟨4014957,4267096⟩,
  ⟨4014778,4266926⟩,
  ⟨4014598,4266756⟩,
  ⟨4014419,4266586⟩,
  ⟨4014239,4266417⟩,
  ⟨4014060,4266247⟩,
  ⟨4013881,4266077⟩,
  ⟨4013702,4265908⟩,
  ⟨4013523,4265738⟩,
  ⟨4013344,4265569⟩,
  ⟨4013165,4265399⟩,
  ⟨4012986,4265230⟩,
  ⟨4012807,4265061⟩,
  ⟨4012628,4264891⟩,
  ⟨4012449,4264722⟩,
  ⟨4012271,4264553⟩,
  ⟨4012092,4264384⟩,
  ⟨4011913,4264215⟩,
  ⟨4011735,4264046⟩,
  ⟨4011556,4263877⟩,
  ⟨4011378,4263708⟩,
  ⟨4011200,4263539⟩,
  ⟨4011021,4263371⟩,
  ⟨4010843,4263202⟩,
  ⟨4010665,4263033⟩,
  ⟨4010487,4262865⟩,
  ⟨4010309,4262696⟩,
  ⟨4010131,4262528⟩,
  ⟨4009953,4262360⟩,
  ⟨4009775,4262191⟩
]

theorem screenA125000Block02624_02656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02624 screenA125000Boundary02656 screenA125000Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2624 screenA125000Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02656_02688 : List CellEndpoint := [
  ⟨4009598,4262023⟩,
  ⟨4009420,4261855⟩,
  ⟨4009242,4261687⟩,
  ⟨4009065,4261519⟩,
  ⟨4008887,4261351⟩,
  ⟨4008710,4261183⟩,
  ⟨4008532,4261015⟩,
  ⟨4008355,4260847⟩,
  ⟨4008177,4260679⟩,
  ⟨4008000,4260511⟩,
  ⟨4007823,4260344⟩,
  ⟨4007646,4260176⟩,
  ⟨4007469,4260008⟩,
  ⟨4007292,4259841⟩,
  ⟨4007115,4259673⟩,
  ⟨4006938,4259506⟩,
  ⟨4006761,4259339⟩,
  ⟨4006584,4259171⟩,
  ⟨4006408,4259004⟩,
  ⟨4006231,4258837⟩,
  ⟨4006054,4258670⟩,
  ⟨4005878,4258503⟩,
  ⟨4005701,4258336⟩,
  ⟨4005525,4258169⟩,
  ⟨4005349,4258002⟩,
  ⟨4005172,4257835⟩,
  ⟨4004996,4257668⟩,
  ⟨4004820,4257501⟩,
  ⟨4004644,4257335⟩,
  ⟨4004468,4257168⟩,
  ⟨4004292,4257002⟩,
  ⟨4004116,4256835⟩
]

theorem screenA125000Block02656_02688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02656 screenA125000Boundary02688 screenA125000Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2656 screenA125000Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02688_02720 : List CellEndpoint := [
  ⟨4003940,4256669⟩,
  ⟨4003764,4256502⟩,
  ⟨4003588,4256336⟩,
  ⟨4003413,4256170⟩,
  ⟨4003237,4256003⟩,
  ⟨4003061,4255837⟩,
  ⟨4002886,4255671⟩,
  ⟨4002710,4255505⟩,
  ⟨4002535,4255339⟩,
  ⟨4002359,4255173⟩,
  ⟨4002184,4255007⟩,
  ⟨4002009,4254841⟩,
  ⟨4001834,4254676⟩,
  ⟨4001659,4254510⟩,
  ⟨4001484,4254344⟩,
  ⟨4001308,4254179⟩,
  ⟨4001134,4254013⟩,
  ⟨4000959,4253848⟩,
  ⟨4000784,4253682⟩,
  ⟨4000609,4253517⟩,
  ⟨4000434,4253351⟩,
  ⟨4000260,4253186⟩,
  ⟨4000085,4253021⟩,
  ⟨3999910,4252856⟩,
  ⟨3999736,4252691⟩,
  ⟨3999561,4252525⟩,
  ⟨3999387,4252360⟩,
  ⟨3999213,4252196⟩,
  ⟨3999039,4252031⟩,
  ⟨3998864,4251866⟩,
  ⟨3998690,4251701⟩,
  ⟨3998516,4251536⟩
]

theorem screenA125000Block02688_02720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02688 screenA125000Boundary02720 screenA125000Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2688 screenA125000Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02720_02752 : List CellEndpoint := [
  ⟨3998342,4251372⟩,
  ⟨3998168,4251207⟩,
  ⟨3997994,4251042⟩,
  ⟨3997820,4250878⟩,
  ⟨3997646,4250713⟩,
  ⟨3997473,4250549⟩,
  ⟨3997299,4250385⟩,
  ⟨3997125,4250220⟩,
  ⟨3996952,4250056⟩,
  ⟨3996778,4249892⟩,
  ⟨3996605,4249728⟩,
  ⟨3996431,4249564⟩,
  ⟨3996258,4249400⟩,
  ⟨3996085,4249236⟩,
  ⟨3995911,4249072⟩,
  ⟨3995738,4248908⟩,
  ⟨3995565,4248744⟩,
  ⟨3995392,4248580⟩,
  ⟨3995219,4248417⟩,
  ⟨3995046,4248253⟩,
  ⟨3994873,4248089⟩,
  ⟨3994700,4247926⟩,
  ⟨3994527,4247762⟩,
  ⟨3994355,4247599⟩,
  ⟨3994182,4247436⟩,
  ⟨3994009,4247272⟩,
  ⟨3993837,4247109⟩,
  ⟨3993664,4246946⟩,
  ⟨3993492,4246783⟩,
  ⟨3993320,4246620⟩,
  ⟨3993147,4246457⟩,
  ⟨3992975,4246294⟩
]

theorem screenA125000Block02720_02752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02720 screenA125000Boundary02752 screenA125000Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2720 screenA125000Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02752_02784 : List CellEndpoint := [
  ⟨3992803,4246131⟩,
  ⟨3992630,4245968⟩,
  ⟨3992458,4245805⟩,
  ⟨3992286,4245642⟩,
  ⟨3992114,4245479⟩,
  ⟨3991942,4245317⟩,
  ⟨3991770,4245154⟩,
  ⟨3991599,4244991⟩,
  ⟨3991427,4244829⟩,
  ⟨3991255,4244666⟩,
  ⟨3991083,4244504⟩,
  ⟨3990912,4244342⟩,
  ⟨3990740,4244179⟩,
  ⟨3990569,4244017⟩,
  ⟨3990397,4243855⟩,
  ⟨3990226,4243693⟩,
  ⟨3990054,4243531⟩,
  ⟨3989883,4243369⟩,
  ⟨3989712,4243207⟩,
  ⟨3989541,4243045⟩,
  ⟨3989370,4242883⟩,
  ⟨3989199,4242721⟩,
  ⟨3989028,4242559⟩,
  ⟨3988857,4242397⟩,
  ⟨3988686,4242236⟩,
  ⟨3988515,4242074⟩,
  ⟨3988344,4241913⟩,
  ⟨3988173,4241751⟩,
  ⟨3988003,4241590⟩,
  ⟨3987832,4241428⟩,
  ⟨3987661,4241267⟩,
  ⟨3987491,4241106⟩
]

theorem screenA125000Block02752_02784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02752 screenA125000Boundary02784 screenA125000Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2752 screenA125000Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02784_02816 : List CellEndpoint := [
  ⟨3987320,4240944⟩,
  ⟨3987150,4240783⟩,
  ⟨3986980,4240622⟩,
  ⟨3986809,4240461⟩,
  ⟨3986639,4240300⟩,
  ⟨3986469,4240139⟩,
  ⟨3986299,4239978⟩,
  ⟨3986129,4239817⟩,
  ⟨3985959,4239656⟩,
  ⟨3985789,4239495⟩,
  ⟨3985619,4239335⟩,
  ⟨3985449,4239174⟩,
  ⟨3985279,4239013⟩,
  ⟨3985109,4238853⟩,
  ⟨3984940,4238692⟩,
  ⟨3984770,4238532⟩,
  ⟨3984600,4238371⟩,
  ⟨3984431,4238211⟩,
  ⟨3984261,4238051⟩,
  ⟨3984092,4237890⟩,
  ⟨3983923,4237730⟩,
  ⟨3983753,4237570⟩,
  ⟨3983584,4237410⟩,
  ⟨3983415,4237250⟩,
  ⟨3983246,4237090⟩,
  ⟨3983077,4236930⟩,
  ⟨3982907,4236770⟩,
  ⟨3982738,4236610⟩,
  ⟨3982569,4236450⟩,
  ⟨3982401,4236291⟩,
  ⟨3982232,4236131⟩,
  ⟨3982063,4235971⟩
]

theorem screenA125000Block02784_02816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02784 screenA125000Boundary02816 screenA125000Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2784 screenA125000Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02816_02848 : List CellEndpoint := [
  ⟨3981894,4235812⟩,
  ⟨3981726,4235652⟩,
  ⟨3981557,4235493⟩,
  ⟨3981388,4235333⟩,
  ⟨3981220,4235174⟩,
  ⟨3981051,4235014⟩,
  ⟨3980883,4234855⟩,
  ⟨3980715,4234696⟩,
  ⟨3980546,4234537⟩,
  ⟨3980378,4234378⟩,
  ⟨3980210,4234219⟩,
  ⟨3980042,4234060⟩,
  ⟨3979874,4233901⟩,
  ⟨3979706,4233742⟩,
  ⟨3979538,4233583⟩,
  ⟨3979370,4233424⟩,
  ⟨3979202,4233265⟩,
  ⟨3979034,4233106⟩,
  ⟨3978866,4232948⟩,
  ⟨3978698,4232789⟩,
  ⟨3978531,4232630⟩,
  ⟨3978363,4232472⟩,
  ⟨3978196,4232313⟩,
  ⟨3978028,4232155⟩,
  ⟨3977861,4231997⟩,
  ⟨3977693,4231838⟩,
  ⟨3977526,4231680⟩,
  ⟨3977358,4231522⟩,
  ⟨3977191,4231364⟩,
  ⟨3977024,4231206⟩,
  ⟨3976857,4231047⟩,
  ⟨3976690,4230889⟩
]

theorem screenA125000Block02816_02848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02816 screenA125000Boundary02848 screenA125000Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2816 screenA125000Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02848_02880 : List CellEndpoint := [
  ⟨3976523,4230731⟩,
  ⟨3976356,4230574⟩,
  ⟨3976189,4230416⟩,
  ⟨3976022,4230258⟩,
  ⟨3975855,4230100⟩,
  ⟨3975688,4229942⟩,
  ⟨3975522,4229785⟩,
  ⟨3975355,4229627⟩,
  ⟨3975188,4229469⟩,
  ⟨3975022,4229312⟩,
  ⟨3974855,4229154⟩,
  ⟨3974689,4228997⟩,
  ⟨3974522,4228840⟩,
  ⟨3974356,4228682⟩,
  ⟨3974190,4228525⟩,
  ⟨3974023,4228368⟩,
  ⟨3973857,4228211⟩,
  ⟨3973691,4228054⟩,
  ⟨3973525,4227896⟩,
  ⟨3973359,4227739⟩,
  ⟨3973193,4227582⟩,
  ⟨3973027,4227426⟩,
  ⟨3972861,4227269⟩,
  ⟨3972695,4227112⟩,
  ⟨3972529,4226955⟩,
  ⟨3972364,4226798⟩,
  ⟨3972198,4226642⟩,
  ⟨3972032,4226485⟩,
  ⟨3971867,4226328⟩,
  ⟨3971701,4226172⟩,
  ⟨3971536,4226015⟩,
  ⟨3971370,4225859⟩
]

theorem screenA125000Block02848_02880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02848 screenA125000Boundary02880 screenA125000Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2848 screenA125000Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02880_02912 : List CellEndpoint := [
  ⟨3971205,4225703⟩,
  ⟨3971039,4225546⟩,
  ⟨3970874,4225390⟩,
  ⟨3970709,4225234⟩,
  ⟨3970544,4225078⟩,
  ⟨3970379,4224921⟩,
  ⟨3970214,4224765⟩,
  ⟨3970048,4224609⟩,
  ⟨3969883,4224453⟩,
  ⟨3969719,4224297⟩,
  ⟨3969554,4224141⟩,
  ⟨3969389,4223986⟩,
  ⟨3969224,4223830⟩,
  ⟨3969059,4223674⟩,
  ⟨3968895,4223518⟩,
  ⟨3968730,4223363⟩,
  ⟨3968565,4223207⟩,
  ⟨3968401,4223051⟩,
  ⟨3968236,4222896⟩,
  ⟨3968072,4222740⟩,
  ⟨3967908,4222585⟩,
  ⟨3967743,4222430⟩,
  ⟨3967579,4222274⟩,
  ⟨3967415,4222119⟩,
  ⟨3967251,4221964⟩,
  ⟨3967087,4221809⟩,
  ⟨3966923,4221654⟩,
  ⟨3966759,4221499⟩,
  ⟨3966595,4221343⟩,
  ⟨3966431,4221189⟩,
  ⟨3966267,4221034⟩,
  ⟨3966103,4220879⟩
]

theorem screenA125000Block02880_02912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02880 screenA125000Boundary02912 screenA125000Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2880 screenA125000Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02912_02944 : List CellEndpoint := [
  ⟨3965939,4220724⟩,
  ⟨3965775,4220569⟩,
  ⟨3965612,4220414⟩,
  ⟨3965448,4220260⟩,
  ⟨3965285,4220105⟩,
  ⟨3965121,4219950⟩,
  ⟨3964958,4219796⟩,
  ⟨3964794,4219641⟩,
  ⟨3964631,4219487⟩,
  ⟨3964468,4219332⟩,
  ⟨3964304,4219178⟩,
  ⟨3964141,4219024⟩,
  ⟨3963978,4218870⟩,
  ⟨3963815,4218715⟩,
  ⟨3963652,4218561⟩,
  ⟨3963489,4218407⟩,
  ⟨3963326,4218253⟩,
  ⟨3963163,4218099⟩,
  ⟨3963000,4217945⟩,
  ⟨3962837,4217791⟩,
  ⟨3962674,4217637⟩,
  ⟨3962512,4217483⟩,
  ⟨3962349,4217330⟩,
  ⟨3962186,4217176⟩,
  ⟨3962024,4217022⟩,
  ⟨3961861,4216868⟩,
  ⟨3961699,4216715⟩,
  ⟨3961536,4216561⟩,
  ⟨3961374,4216408⟩,
  ⟨3961212,4216254⟩,
  ⟨3961049,4216101⟩,
  ⟨3960887,4215948⟩
]

theorem screenA125000Block02912_02944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02912 screenA125000Boundary02944 screenA125000Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2912 screenA125000Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02944_02976 : List CellEndpoint := [
  ⟨3960725,4215794⟩,
  ⟨3960563,4215641⟩,
  ⟨3960401,4215488⟩,
  ⟨3960239,4215335⟩,
  ⟨3960077,4215181⟩,
  ⟨3959915,4215028⟩,
  ⟨3959753,4214875⟩,
  ⟨3959591,4214722⟩,
  ⟨3959429,4214569⟩,
  ⟨3959268,4214417⟩,
  ⟨3959106,4214264⟩,
  ⟨3958944,4214111⟩,
  ⟨3958783,4213958⟩,
  ⟨3958621,4213805⟩,
  ⟨3958460,4213653⟩,
  ⟨3958298,4213500⟩,
  ⟨3958137,4213348⟩,
  ⟨3957975,4213195⟩,
  ⟨3957814,4213043⟩,
  ⟨3957653,4212890⟩,
  ⟨3957492,4212738⟩,
  ⟨3957330,4212585⟩,
  ⟨3957169,4212433⟩,
  ⟨3957008,4212281⟩,
  ⟨3956847,4212129⟩,
  ⟨3956686,4211977⟩,
  ⟨3956525,4211824⟩,
  ⟨3956365,4211672⟩,
  ⟨3956204,4211520⟩,
  ⟨3956043,4211368⟩,
  ⟨3955882,4211217⟩,
  ⟨3955722,4211065⟩
]

theorem screenA125000Block02944_02976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02944 screenA125000Boundary02976 screenA125000Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2944 screenA125000Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02976_03008 : List CellEndpoint := [
  ⟨3955561,4210913⟩,
  ⟨3955400,4210761⟩,
  ⟨3955240,4210609⟩,
  ⟨3955079,4210458⟩,
  ⟨3954919,4210306⟩,
  ⟨3954759,4210154⟩,
  ⟨3954598,4210003⟩,
  ⟨3954438,4209851⟩,
  ⟨3954278,4209700⟩,
  ⟨3954118,4209548⟩,
  ⟨3953957,4209397⟩,
  ⟨3953797,4209246⟩,
  ⟨3953637,4209095⟩,
  ⟨3953477,4208943⟩,
  ⟨3953317,4208792⟩,
  ⟨3953157,4208641⟩,
  ⟨3952998,4208490⟩,
  ⟨3952838,4208339⟩,
  ⟨3952678,4208188⟩,
  ⟨3952518,4208037⟩,
  ⟨3952359,4207886⟩,
  ⟨3952199,4207735⟩,
  ⟨3952039,4207584⟩,
  ⟨3951880,4207433⟩,
  ⟨3951720,4207283⟩,
  ⟨3951561,4207132⟩,
  ⟨3951402,4206981⟩,
  ⟨3951242,4206831⟩,
  ⟨3951083,4206680⟩,
  ⟨3950924,4206530⟩,
  ⟨3950764,4206379⟩,
  ⟨3950605,4206229⟩
]

theorem screenA125000Block02976_03008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02976 screenA125000Boundary03008 screenA125000Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 2976 screenA125000Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03008_03040 : List CellEndpoint := [
  ⟨3950446,4206079⟩,
  ⟨3950287,4205928⟩,
  ⟨3950128,4205778⟩,
  ⟨3949969,4205628⟩,
  ⟨3949810,4205478⟩,
  ⟨3949651,4205327⟩,
  ⟨3949493,4205177⟩,
  ⟨3949334,4205027⟩,
  ⟨3949175,4204877⟩,
  ⟨3949016,4204727⟩,
  ⟨3948858,4204577⟩,
  ⟨3948699,4204427⟩,
  ⟨3948541,4204278⟩,
  ⟨3948382,4204128⟩,
  ⟨3948224,4203978⟩,
  ⟨3948065,4203828⟩,
  ⟨3947907,4203679⟩,
  ⟨3947749,4203529⟩,
  ⟨3947590,4203380⟩,
  ⟨3947432,4203230⟩,
  ⟨3947274,4203081⟩,
  ⟨3947116,4202931⟩,
  ⟨3946958,4202782⟩,
  ⟨3946800,4202632⟩,
  ⟨3946642,4202483⟩,
  ⟨3946484,4202334⟩,
  ⟨3946326,4202185⟩,
  ⟨3946168,4202036⟩,
  ⟨3946010,4201886⟩,
  ⟨3945853,4201737⟩,
  ⟨3945695,4201588⟩,
  ⟨3945537,4201439⟩
]

theorem screenA125000Block03008_03040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03008 screenA125000Boundary03040 screenA125000Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3008 screenA125000Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows03040_03072 : List CellEndpoint := [
  ⟨3945380,4201290⟩,
  ⟨3945222,4201142⟩,
  ⟨3945065,4200993⟩,
  ⟨3944907,4200844⟩,
  ⟨3944750,4200695⟩,
  ⟨3944592,4200546⟩,
  ⟨3944435,4200398⟩,
  ⟨3944278,4200249⟩,
  ⟨3944120,4200100⟩,
  ⟨3943963,4199952⟩,
  ⟨3943806,4199803⟩,
  ⟨3943649,4199655⟩,
  ⟨3943492,4199507⟩,
  ⟨3943335,4199358⟩,
  ⟨3943178,4199210⟩,
  ⟨3943021,4199062⟩,
  ⟨3942864,4198913⟩,
  ⟨3942707,4198765⟩,
  ⟨3942551,4198617⟩,
  ⟨3942394,4198469⟩,
  ⟨3942237,4198321⟩,
  ⟨3942080,4198173⟩,
  ⟨3941924,4198025⟩,
  ⟨3941767,4197877⟩,
  ⟨3941611,4197729⟩,
  ⟨3941454,4197581⟩,
  ⟨3941298,4197433⟩,
  ⟨3941142,4197286⟩,
  ⟨3940985,4197138⟩,
  ⟨3940829,4196990⟩,
  ⟨3940673,4196843⟩,
  ⟨3940517,4196695⟩
]

theorem screenA125000Block03040_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03040 screenA125000Boundary03072 screenA125000Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 3040 screenA125000Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows02560_02624 : List CellEndpoint := screenA125000Rows02560_02592++screenA125000Rows02592_02624
theorem screenA125000Block02560_02624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02560 screenA125000Boundary02624 screenA125000Rows02560_02624 :=
  screenA125000Block02560_02592.append screenA125000Block02592_02624

def screenA125000Rows02624_02688 : List CellEndpoint := screenA125000Rows02624_02656++screenA125000Rows02656_02688
theorem screenA125000Block02624_02688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02624 screenA125000Boundary02688 screenA125000Rows02624_02688 :=
  screenA125000Block02624_02656.append screenA125000Block02656_02688

def screenA125000Rows02560_02688 : List CellEndpoint := screenA125000Rows02560_02624++screenA125000Rows02624_02688
theorem screenA125000Block02560_02688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02560 screenA125000Boundary02688 screenA125000Rows02560_02688 :=
  screenA125000Block02560_02624.append screenA125000Block02624_02688

def screenA125000Rows02688_02752 : List CellEndpoint := screenA125000Rows02688_02720++screenA125000Rows02720_02752
theorem screenA125000Block02688_02752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02688 screenA125000Boundary02752 screenA125000Rows02688_02752 :=
  screenA125000Block02688_02720.append screenA125000Block02720_02752

def screenA125000Rows02752_02816 : List CellEndpoint := screenA125000Rows02752_02784++screenA125000Rows02784_02816
theorem screenA125000Block02752_02816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02752 screenA125000Boundary02816 screenA125000Rows02752_02816 :=
  screenA125000Block02752_02784.append screenA125000Block02784_02816

def screenA125000Rows02688_02816 : List CellEndpoint := screenA125000Rows02688_02752++screenA125000Rows02752_02816
theorem screenA125000Block02688_02816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02688 screenA125000Boundary02816 screenA125000Rows02688_02816 :=
  screenA125000Block02688_02752.append screenA125000Block02752_02816

def screenA125000Rows02560_02816 : List CellEndpoint := screenA125000Rows02560_02688++screenA125000Rows02688_02816
theorem screenA125000Block02560_02816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02560 screenA125000Boundary02816 screenA125000Rows02560_02816 :=
  screenA125000Block02560_02688.append screenA125000Block02688_02816

def screenA125000Rows02816_02880 : List CellEndpoint := screenA125000Rows02816_02848++screenA125000Rows02848_02880
theorem screenA125000Block02816_02880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02816 screenA125000Boundary02880 screenA125000Rows02816_02880 :=
  screenA125000Block02816_02848.append screenA125000Block02848_02880

def screenA125000Rows02880_02944 : List CellEndpoint := screenA125000Rows02880_02912++screenA125000Rows02912_02944
theorem screenA125000Block02880_02944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02880 screenA125000Boundary02944 screenA125000Rows02880_02944 :=
  screenA125000Block02880_02912.append screenA125000Block02912_02944

def screenA125000Rows02816_02944 : List CellEndpoint := screenA125000Rows02816_02880++screenA125000Rows02880_02944
theorem screenA125000Block02816_02944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02816 screenA125000Boundary02944 screenA125000Rows02816_02944 :=
  screenA125000Block02816_02880.append screenA125000Block02880_02944

def screenA125000Rows02944_03008 : List CellEndpoint := screenA125000Rows02944_02976++screenA125000Rows02976_03008
theorem screenA125000Block02944_03008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02944 screenA125000Boundary03008 screenA125000Rows02944_03008 :=
  screenA125000Block02944_02976.append screenA125000Block02976_03008

def screenA125000Rows03008_03072 : List CellEndpoint := screenA125000Rows03008_03040++screenA125000Rows03040_03072
theorem screenA125000Block03008_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary03008 screenA125000Boundary03072 screenA125000Rows03008_03072 :=
  screenA125000Block03008_03040.append screenA125000Block03040_03072

def screenA125000Rows02944_03072 : List CellEndpoint := screenA125000Rows02944_03008++screenA125000Rows03008_03072
theorem screenA125000Block02944_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02944 screenA125000Boundary03072 screenA125000Rows02944_03072 :=
  screenA125000Block02944_03008.append screenA125000Block03008_03072

def screenA125000Rows02816_03072 : List CellEndpoint := screenA125000Rows02816_02944++screenA125000Rows02944_03072
theorem screenA125000Block02816_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02816 screenA125000Boundary03072 screenA125000Rows02816_03072 :=
  screenA125000Block02816_02944.append screenA125000Block02944_03072

def screenA125000Rows02560_03072 : List CellEndpoint := screenA125000Rows02560_02816++screenA125000Rows02816_03072
theorem screenA125000Block02560_03072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary02560 screenA125000Boundary03072 screenA125000Rows02560_03072 :=
  screenA125000Block02560_02816.append screenA125000Block02816_03072

end V8.RealModel.ScreenGrid
