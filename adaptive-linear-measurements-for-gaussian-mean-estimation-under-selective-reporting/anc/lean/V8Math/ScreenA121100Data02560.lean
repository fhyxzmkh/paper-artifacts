import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows02560_02592 : List CellEndpoint := [
  ⟨4019308,4271217⟩,
  ⟨4019124,4271043⟩,
  ⟨4018940,4270869⟩,
  ⟨4018756,4270695⟩,
  ⟨4018572,4270521⟩,
  ⟨4018388,4270347⟩,
  ⟨4018205,4270173⟩,
  ⟨4018021,4269999⟩,
  ⟨4017838,4269825⟩,
  ⟨4017654,4269652⟩,
  ⟨4017471,4269478⟩,
  ⟨4017287,4269305⟩,
  ⟨4017104,4269131⟩,
  ⟨4016921,4268958⟩,
  ⟨4016738,4268784⟩,
  ⟨4016555,4268611⟩,
  ⟨4016372,4268438⟩,
  ⟨4016189,4268264⟩,
  ⟨4016006,4268091⟩,
  ⟨4015823,4267918⟩,
  ⟨4015640,4267745⟩,
  ⟨4015457,4267572⟩,
  ⟨4015275,4267399⟩,
  ⟨4015092,4267227⟩,
  ⟨4014910,4267054⟩,
  ⟨4014727,4266881⟩,
  ⟨4014545,4266708⟩,
  ⟨4014363,4266536⟩,
  ⟨4014180,4266363⟩,
  ⟨4013998,4266191⟩,
  ⟨4013816,4266018⟩,
  ⟨4013634,4265846⟩
]

theorem screenA121100Block02560_02592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02560 screenA121100Boundary02592 screenA121100Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2560 screenA121100Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02592_02624 : List CellEndpoint := [
  ⟨4013452,4265674⟩,
  ⟨4013270,4265502⟩,
  ⟨4013088,4265329⟩,
  ⟨4012906,4265157⟩,
  ⟨4012724,4264985⟩,
  ⟨4012543,4264813⟩,
  ⟨4012361,4264641⟩,
  ⟨4012180,4264470⟩,
  ⟨4011998,4264298⟩,
  ⟨4011817,4264126⟩,
  ⟨4011635,4263954⟩,
  ⟨4011454,4263783⟩,
  ⟨4011273,4263611⟩,
  ⟨4011091,4263440⟩,
  ⟨4010910,4263268⟩,
  ⟨4010729,4263097⟩,
  ⟨4010548,4262925⟩,
  ⟨4010367,4262754⟩,
  ⟨4010186,4262583⟩,
  ⟨4010005,4262412⟩,
  ⟨4009825,4262241⟩,
  ⟨4009644,4262070⟩,
  ⟨4009463,4261899⟩,
  ⟨4009283,4261728⟩,
  ⟨4009102,4261557⟩,
  ⟨4008922,4261386⟩,
  ⟨4008741,4261215⟩,
  ⟨4008561,4261045⟩,
  ⟨4008381,4260874⟩,
  ⟨4008201,4260704⟩,
  ⟨4008020,4260533⟩,
  ⟨4007840,4260363⟩
]

theorem screenA121100Block02592_02624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02592 screenA121100Boundary02624 screenA121100Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2592 screenA121100Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02624_02656 : List CellEndpoint := [
  ⟨4007660,4260192⟩,
  ⟨4007480,4260022⟩,
  ⟨4007300,4259852⟩,
  ⟨4007121,4259682⟩,
  ⟨4006941,4259511⟩,
  ⟨4006761,4259341⟩,
  ⟨4006581,4259171⟩,
  ⟨4006402,4259001⟩,
  ⟨4006222,4258831⟩,
  ⟨4006043,4258662⟩,
  ⟨4005863,4258492⟩,
  ⟨4005684,4258322⟩,
  ⟨4005505,4258152⟩,
  ⟨4005326,4257983⟩,
  ⟨4005146,4257813⟩,
  ⟨4004967,4257644⟩,
  ⟨4004788,4257474⟩,
  ⟨4004609,4257305⟩,
  ⟨4004430,4257135⟩,
  ⟨4004251,4256966⟩,
  ⟨4004073,4256797⟩,
  ⟨4003894,4256628⟩,
  ⟨4003715,4256459⟩,
  ⟨4003537,4256290⟩,
  ⟨4003358,4256121⟩,
  ⟨4003179,4255952⟩,
  ⟨4003001,4255783⟩,
  ⟨4002823,4255614⟩,
  ⟨4002644,4255445⟩,
  ⟨4002466,4255277⟩,
  ⟨4002288,4255108⟩,
  ⟨4002110,4254939⟩
]

theorem screenA121100Block02624_02656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02624 screenA121100Boundary02656 screenA121100Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2624 screenA121100Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02656_02688 : List CellEndpoint := [
  ⟨4001932,4254771⟩,
  ⟨4001754,4254602⟩,
  ⟨4001576,4254434⟩,
  ⟨4001398,4254266⟩,
  ⟨4001220,4254097⟩,
  ⟨4001042,4253929⟩,
  ⟨4000864,4253761⟩,
  ⟨4000687,4253593⟩,
  ⟨4000509,4253425⟩,
  ⟨4000331,4253257⟩,
  ⟨4000154,4253089⟩,
  ⟨3999977,4252921⟩,
  ⟨3999799,4252753⟩,
  ⟨3999622,4252585⟩,
  ⟨3999445,4252418⟩,
  ⟨3999267,4252250⟩,
  ⟨3999090,4252082⟩,
  ⟨3998913,4251915⟩,
  ⟨3998736,4251747⟩,
  ⟨3998559,4251580⟩,
  ⟨3998382,4251412⟩,
  ⟨3998205,4251245⟩,
  ⟨3998029,4251078⟩,
  ⟨3997852,4250911⟩,
  ⟨3997675,4250743⟩,
  ⟨3997499,4250576⟩,
  ⟨3997322,4250409⟩,
  ⟨3997146,4250242⟩,
  ⟨3996969,4250075⟩,
  ⟨3996793,4249908⟩,
  ⟨3996617,4249742⟩,
  ⟨3996440,4249575⟩
]

theorem screenA121100Block02656_02688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02656 screenA121100Boundary02688 screenA121100Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2656 screenA121100Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02688_02720 : List CellEndpoint := [
  ⟨3996264,4249408⟩,
  ⟨3996088,4249241⟩,
  ⟨3995912,4249075⟩,
  ⟨3995736,4248908⟩,
  ⟨3995560,4248742⟩,
  ⟨3995384,4248575⟩,
  ⟨3995208,4248409⟩,
  ⟨3995032,4248243⟩,
  ⟨3994857,4248076⟩,
  ⟨3994681,4247910⟩,
  ⟨3994505,4247744⟩,
  ⟨3994330,4247578⟩,
  ⟨3994154,4247412⟩,
  ⟨3993979,4247246⟩,
  ⟨3993803,4247080⟩,
  ⟨3993628,4246914⟩,
  ⟨3993453,4246748⟩,
  ⟨3993278,4246583⟩,
  ⟨3993103,4246417⟩,
  ⟨3992927,4246251⟩,
  ⟨3992752,4246086⟩,
  ⟨3992577,4245920⟩,
  ⟨3992403,4245755⟩,
  ⟨3992228,4245589⟩,
  ⟨3992053,4245424⟩,
  ⟨3991878,4245259⟩,
  ⟨3991703,4245093⟩,
  ⟨3991529,4244928⟩,
  ⟨3991354,4244763⟩,
  ⟨3991180,4244598⟩,
  ⟨3991005,4244433⟩,
  ⟨3990831,4244268⟩
]

theorem screenA121100Block02688_02720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02688 screenA121100Boundary02720 screenA121100Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2688 screenA121100Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02720_02752 : List CellEndpoint := [
  ⟨3990657,4244103⟩,
  ⟨3990482,4243938⟩,
  ⟨3990308,4243773⟩,
  ⟨3990134,4243608⟩,
  ⟨3989960,4243444⟩,
  ⟨3989786,4243279⟩,
  ⟨3989612,4243114⟩,
  ⟨3989438,4242950⟩,
  ⟨3989264,4242785⟩,
  ⟨3989090,4242621⟩,
  ⟨3988916,4242457⟩,
  ⟨3988742,4242292⟩,
  ⟨3988569,4242128⟩,
  ⟨3988395,4241964⟩,
  ⟨3988222,4241799⟩,
  ⟨3988048,4241635⟩,
  ⟨3987875,4241471⟩,
  ⟨3987701,4241307⟩,
  ⟨3987528,4241143⟩,
  ⟨3987355,4240979⟩,
  ⟨3987182,4240816⟩,
  ⟨3987008,4240652⟩,
  ⟨3986835,4240488⟩,
  ⟨3986662,4240324⟩,
  ⟨3986489,4240161⟩,
  ⟨3986316,4239997⟩,
  ⟨3986144,4239834⟩,
  ⟨3985971,4239670⟩,
  ⟨3985798,4239507⟩,
  ⟨3985625,4239343⟩,
  ⟨3985453,4239180⟩,
  ⟨3985280,4239017⟩
]

theorem screenA121100Block02720_02752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02720 screenA121100Boundary02752 screenA121100Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2720 screenA121100Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02752_02784 : List CellEndpoint := [
  ⟨3985107,4238854⟩,
  ⟨3984935,4238690⟩,
  ⟨3984763,4238527⟩,
  ⟨3984590,4238364⟩,
  ⟨3984418,4238201⟩,
  ⟨3984246,4238038⟩,
  ⟨3984073,4237876⟩,
  ⟨3983901,4237713⟩,
  ⟨3983729,4237550⟩,
  ⟨3983557,4237387⟩,
  ⟨3983385,4237225⟩,
  ⟨3983213,4237062⟩,
  ⟨3983041,4236899⟩,
  ⟨3982870,4236737⟩,
  ⟨3982698,4236574⟩,
  ⟨3982526,4236412⟩,
  ⟨3982355,4236250⟩,
  ⟨3982183,4236087⟩,
  ⟨3982011,4235925⟩,
  ⟨3981840,4235763⟩,
  ⟨3981669,4235601⟩,
  ⟨3981497,4235439⟩,
  ⟨3981326,4235277⟩,
  ⟨3981155,4235115⟩,
  ⟨3980983,4234953⟩,
  ⟨3980812,4234791⟩,
  ⟨3980641,4234629⟩,
  ⟨3980470,4234467⟩,
  ⟨3980299,4234306⟩,
  ⟨3980128,4234144⟩,
  ⟨3979957,4233982⟩,
  ⟨3979787,4233821⟩
]

theorem screenA121100Block02752_02784 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02752 screenA121100Boundary02784 screenA121100Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2752 screenA121100Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02784_02816 : List CellEndpoint := [
  ⟨3979616,4233659⟩,
  ⟨3979445,4233498⟩,
  ⟨3979274,4233336⟩,
  ⟨3979104,4233175⟩,
  ⟨3978933,4233014⟩,
  ⟨3978763,4232853⟩,
  ⟨3978592,4232691⟩,
  ⟨3978422,4232530⟩,
  ⟨3978252,4232369⟩,
  ⟨3978081,4232208⟩,
  ⟨3977911,4232047⟩,
  ⟨3977741,4231886⟩,
  ⟨3977571,4231725⟩,
  ⟨3977401,4231564⟩,
  ⟨3977231,4231404⟩,
  ⟨3977061,4231243⟩,
  ⟨3976891,4231082⟩,
  ⟨3976721,4230922⟩,
  ⟨3976551,4230761⟩,
  ⟨3976382,4230601⟩,
  ⟨3976212,4230440⟩,
  ⟨3976042,4230280⟩,
  ⟨3975873,4230119⟩,
  ⟨3975703,4229959⟩,
  ⟨3975534,4229799⟩,
  ⟨3975364,4229639⟩,
  ⟨3975195,4229478⟩,
  ⟨3975026,4229318⟩,
  ⟨3974856,4229158⟩,
  ⟨3974687,4228998⟩,
  ⟨3974518,4228838⟩,
  ⟨3974349,4228678⟩
]

theorem screenA121100Block02784_02816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02784 screenA121100Boundary02816 screenA121100Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2784 screenA121100Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02816_02848 : List CellEndpoint := [
  ⟨3974180,4228519⟩,
  ⟨3974011,4228359⟩,
  ⟨3973842,4228199⟩,
  ⟨3973673,4228039⟩,
  ⟨3973504,4227880⟩,
  ⟨3973336,4227720⟩,
  ⟨3973167,4227561⟩,
  ⟨3972998,4227401⟩,
  ⟨3972830,4227242⟩,
  ⟨3972661,4227082⟩,
  ⟨3972493,4226923⟩,
  ⟨3972324,4226764⟩,
  ⟨3972156,4226604⟩,
  ⟨3971987,4226445⟩,
  ⟨3971819,4226286⟩,
  ⟨3971651,4226127⟩,
  ⟨3971483,4225968⟩,
  ⟨3971315,4225809⟩,
  ⟨3971147,4225650⟩,
  ⟨3970979,4225491⟩,
  ⟨3970811,4225332⟩,
  ⟨3970643,4225174⟩,
  ⟨3970475,4225015⟩,
  ⟨3970307,4224856⟩,
  ⟨3970139,4224698⟩,
  ⟨3969972,4224539⟩,
  ⟨3969804,4224381⟩,
  ⟨3969636,4224222⟩,
  ⟨3969469,4224064⟩,
  ⟨3969301,4223905⟩,
  ⟨3969134,4223747⟩,
  ⟨3968966,4223589⟩
]

theorem screenA121100Block02816_02848 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02816 screenA121100Boundary02848 screenA121100Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2816 screenA121100Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02848_02880 : List CellEndpoint := [
  ⟨3968799,4223430⟩,
  ⟨3968632,4223272⟩,
  ⟨3968465,4223114⟩,
  ⟨3968297,4222956⟩,
  ⟨3968130,4222798⟩,
  ⟨3967963,4222640⟩,
  ⟨3967796,4222482⟩,
  ⟨3967629,4222324⟩,
  ⟨3967462,4222166⟩,
  ⟨3967295,4222009⟩,
  ⟨3967129,4221851⟩,
  ⟨3966962,4221693⟩,
  ⟨3966795,4221536⟩,
  ⟨3966628,4221378⟩,
  ⟨3966462,4221221⟩,
  ⟨3966295,4221063⟩,
  ⟨3966129,4220906⟩,
  ⟨3965962,4220748⟩,
  ⟨3965796,4220591⟩,
  ⟨3965630,4220434⟩,
  ⟨3965463,4220276⟩,
  ⟨3965297,4220119⟩,
  ⟨3965131,4219962⟩,
  ⟨3964965,4219805⟩,
  ⟨3964799,4219648⟩,
  ⟨3964633,4219491⟩,
  ⟨3964467,4219334⟩,
  ⟨3964301,4219177⟩,
  ⟨3964135,4219020⟩,
  ⟨3963969,4218864⟩,
  ⟨3963803,4218707⟩,
  ⟨3963637,4218550⟩
]

theorem screenA121100Block02848_02880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02848 screenA121100Boundary02880 screenA121100Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2848 screenA121100Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02880_02912 : List CellEndpoint := [
  ⟨3963472,4218394⟩,
  ⟨3963306,4218237⟩,
  ⟨3963141,4218080⟩,
  ⟨3962975,4217924⟩,
  ⟨3962810,4217768⟩,
  ⟨3962644,4217611⟩,
  ⟨3962479,4217455⟩,
  ⟨3962313,4217298⟩,
  ⟨3962148,4217142⟩,
  ⟨3961983,4216986⟩,
  ⟨3961818,4216830⟩,
  ⟨3961653,4216674⟩,
  ⟨3961488,4216518⟩,
  ⟨3961323,4216362⟩,
  ⟨3961158,4216206⟩,
  ⟨3960993,4216050⟩,
  ⟨3960828,4215894⟩,
  ⟨3960663,4215738⟩,
  ⟨3960498,4215582⟩,
  ⟨3960334,4215427⟩,
  ⟨3960169,4215271⟩,
  ⟨3960004,4215116⟩,
  ⟨3959840,4214960⟩,
  ⟨3959675,4214804⟩,
  ⟨3959511,4214649⟩,
  ⟨3959346,4214494⟩,
  ⟨3959182,4214338⟩,
  ⟨3959018,4214183⟩,
  ⟨3958853,4214028⟩,
  ⟨3958689,4213872⟩,
  ⟨3958525,4213717⟩,
  ⟨3958361,4213562⟩
]

theorem screenA121100Block02880_02912 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02880 screenA121100Boundary02912 screenA121100Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2880 screenA121100Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02912_02944 : List CellEndpoint := [
  ⟨3958197,4213407⟩,
  ⟨3958033,4213252⟩,
  ⟨3957869,4213097⟩,
  ⟨3957705,4212942⟩,
  ⟨3957541,4212787⟩,
  ⟨3957377,4212632⟩,
  ⟨3957214,4212478⟩,
  ⟨3957050,4212323⟩,
  ⟨3956886,4212168⟩,
  ⟨3956723,4212013⟩,
  ⟨3956559,4211859⟩,
  ⟨3956396,4211704⟩,
  ⟨3956232,4211550⟩,
  ⟨3956069,4211395⟩,
  ⟨3955905,4211241⟩,
  ⟨3955742,4211087⟩,
  ⟨3955579,4210932⟩,
  ⟨3955416,4210778⟩,
  ⟨3955252,4210624⟩,
  ⟨3955089,4210470⟩,
  ⟨3954926,4210315⟩,
  ⟨3954763,4210161⟩,
  ⟨3954600,4210007⟩,
  ⟨3954437,4209853⟩,
  ⟨3954275,4209699⟩,
  ⟨3954112,4209546⟩,
  ⟨3953949,4209392⟩,
  ⟨3953786,4209238⟩,
  ⟨3953624,4209084⟩,
  ⟨3953461,4208930⟩,
  ⟨3953298,4208777⟩,
  ⟨3953136,4208623⟩
]

theorem screenA121100Block02912_02944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02912 screenA121100Boundary02944 screenA121100Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2912 screenA121100Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02944_02976 : List CellEndpoint := [
  ⟨3952973,4208470⟩,
  ⟨3952811,4208316⟩,
  ⟨3952649,4208163⟩,
  ⟨3952486,4208009⟩,
  ⟨3952324,4207856⟩,
  ⟨3952162,4207703⟩,
  ⟨3952000,4207549⟩,
  ⟨3951838,4207396⟩,
  ⟨3951676,4207243⟩,
  ⟨3951513,4207090⟩,
  ⟨3951352,4206937⟩,
  ⟨3951190,4206784⟩,
  ⟨3951028,4206631⟩,
  ⟨3950866,4206478⟩,
  ⟨3950704,4206325⟩,
  ⟨3950542,4206172⟩,
  ⟨3950381,4206019⟩,
  ⟨3950219,4205866⟩,
  ⟨3950057,4205714⟩,
  ⟨3949896,4205561⟩,
  ⟨3949734,4205408⟩,
  ⟨3949573,4205256⟩,
  ⟨3949412,4205103⟩,
  ⟨3949250,4204951⟩,
  ⟨3949089,4204798⟩,
  ⟨3948928,4204646⟩,
  ⟨3948767,4204494⟩,
  ⟨3948605,4204341⟩,
  ⟨3948444,4204189⟩,
  ⟨3948283,4204037⟩,
  ⟨3948122,4203885⟩,
  ⟨3947961,4203732⟩
]

theorem screenA121100Block02944_02976 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02944 screenA121100Boundary02976 screenA121100Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2944 screenA121100Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02976_03008 : List CellEndpoint := [
  ⟨3947800,4203580⟩,
  ⟨3947639,4203428⟩,
  ⟨3947479,4203276⟩,
  ⟨3947318,4203125⟩,
  ⟨3947157,4202973⟩,
  ⟨3946997,4202821⟩,
  ⟨3946836,4202669⟩,
  ⟨3946675,4202517⟩,
  ⟨3946515,4202366⟩,
  ⟨3946354,4202214⟩,
  ⟨3946194,4202062⟩,
  ⟨3946034,4201911⟩,
  ⟨3945873,4201759⟩,
  ⟨3945713,4201608⟩,
  ⟨3945553,4201456⟩,
  ⟨3945392,4201305⟩,
  ⟨3945232,4201154⟩,
  ⟨3945072,4201002⟩,
  ⟨3944912,4200851⟩,
  ⟨3944752,4200700⟩,
  ⟨3944592,4200549⟩,
  ⟨3944432,4200398⟩,
  ⟨3944272,4200247⟩,
  ⟨3944113,4200096⟩,
  ⟨3943953,4199945⟩,
  ⟨3943793,4199794⟩,
  ⟨3943634,4199643⟩,
  ⟨3943474,4199492⟩,
  ⟨3943314,4199341⟩,
  ⟨3943155,4199190⟩,
  ⟨3942995,4199040⟩,
  ⟨3942836,4198889⟩
]

theorem screenA121100Block02976_03008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02976 screenA121100Boundary03008 screenA121100Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 2976 screenA121100Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03008_03040 : List CellEndpoint := [
  ⟨3942676,4198738⟩,
  ⟨3942517,4198588⟩,
  ⟨3942358,4198437⟩,
  ⟨3942199,4198287⟩,
  ⟨3942039,4198136⟩,
  ⟨3941880,4197986⟩,
  ⟨3941721,4197836⟩,
  ⟨3941562,4197685⟩,
  ⟨3941403,4197535⟩,
  ⟨3941244,4197385⟩,
  ⟨3941085,4197235⟩,
  ⟨3940926,4197085⟩,
  ⟨3940768,4196935⟩,
  ⟨3940609,4196785⟩,
  ⟨3940450,4196635⟩,
  ⟨3940291,4196485⟩,
  ⟨3940133,4196335⟩,
  ⟨3939974,4196185⟩,
  ⟨3939816,4196035⟩,
  ⟨3939657,4195885⟩,
  ⟨3939499,4195736⟩,
  ⟨3939340,4195586⟩,
  ⟨3939182,4195436⟩,
  ⟨3939024,4195287⟩,
  ⟨3938865,4195137⟩,
  ⟨3938707,4194988⟩,
  ⟨3938549,4194838⟩,
  ⟨3938391,4194689⟩,
  ⟨3938233,4194540⟩,
  ⟨3938075,4194390⟩,
  ⟨3937917,4194241⟩,
  ⟨3937759,4194092⟩
]

theorem screenA121100Block03008_03040 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03008 screenA121100Boundary03040 screenA121100Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3008 screenA121100Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows03040_03072 : List CellEndpoint := [
  ⟨3937601,4193943⟩,
  ⟨3937443,4193794⟩,
  ⟨3937285,4193644⟩,
  ⟨3937128,4193495⟩,
  ⟨3936970,4193346⟩,
  ⟨3936812,4193197⟩,
  ⟨3936655,4193049⟩,
  ⟨3936497,4192900⟩,
  ⟨3936339,4192751⟩,
  ⟨3936182,4192602⟩,
  ⟨3936025,4192453⟩,
  ⟨3935867,4192305⟩,
  ⟨3935710,4192156⟩,
  ⟨3935553,4192007⟩,
  ⟨3935395,4191859⟩,
  ⟨3935238,4191710⟩,
  ⟨3935081,4191562⟩,
  ⟨3934924,4191413⟩,
  ⟨3934767,4191265⟩,
  ⟨3934610,4191117⟩,
  ⟨3934453,4190968⟩,
  ⟨3934296,4190820⟩,
  ⟨3934139,4190672⟩,
  ⟨3933982,4190524⟩,
  ⟨3933825,4190376⟩,
  ⟨3933669,4190228⟩,
  ⟨3933512,4190080⟩,
  ⟨3933355,4189932⟩,
  ⟨3933199,4189784⟩,
  ⟨3933042,4189636⟩,
  ⟨3932886,4189488⟩,
  ⟨3932729,4189340⟩
]

theorem screenA121100Block03040_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03040 screenA121100Boundary03072 screenA121100Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 3040 screenA121100Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows02560_02624 : List CellEndpoint := screenA121100Rows02560_02592++screenA121100Rows02592_02624
theorem screenA121100Block02560_02624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02560 screenA121100Boundary02624 screenA121100Rows02560_02624 :=
  screenA121100Block02560_02592.append screenA121100Block02592_02624

def screenA121100Rows02624_02688 : List CellEndpoint := screenA121100Rows02624_02656++screenA121100Rows02656_02688
theorem screenA121100Block02624_02688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02624 screenA121100Boundary02688 screenA121100Rows02624_02688 :=
  screenA121100Block02624_02656.append screenA121100Block02656_02688

def screenA121100Rows02560_02688 : List CellEndpoint := screenA121100Rows02560_02624++screenA121100Rows02624_02688
theorem screenA121100Block02560_02688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02560 screenA121100Boundary02688 screenA121100Rows02560_02688 :=
  screenA121100Block02560_02624.append screenA121100Block02624_02688

def screenA121100Rows02688_02752 : List CellEndpoint := screenA121100Rows02688_02720++screenA121100Rows02720_02752
theorem screenA121100Block02688_02752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02688 screenA121100Boundary02752 screenA121100Rows02688_02752 :=
  screenA121100Block02688_02720.append screenA121100Block02720_02752

def screenA121100Rows02752_02816 : List CellEndpoint := screenA121100Rows02752_02784++screenA121100Rows02784_02816
theorem screenA121100Block02752_02816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02752 screenA121100Boundary02816 screenA121100Rows02752_02816 :=
  screenA121100Block02752_02784.append screenA121100Block02784_02816

def screenA121100Rows02688_02816 : List CellEndpoint := screenA121100Rows02688_02752++screenA121100Rows02752_02816
theorem screenA121100Block02688_02816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02688 screenA121100Boundary02816 screenA121100Rows02688_02816 :=
  screenA121100Block02688_02752.append screenA121100Block02752_02816

def screenA121100Rows02560_02816 : List CellEndpoint := screenA121100Rows02560_02688++screenA121100Rows02688_02816
theorem screenA121100Block02560_02816 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02560 screenA121100Boundary02816 screenA121100Rows02560_02816 :=
  screenA121100Block02560_02688.append screenA121100Block02688_02816

def screenA121100Rows02816_02880 : List CellEndpoint := screenA121100Rows02816_02848++screenA121100Rows02848_02880
theorem screenA121100Block02816_02880 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02816 screenA121100Boundary02880 screenA121100Rows02816_02880 :=
  screenA121100Block02816_02848.append screenA121100Block02848_02880

def screenA121100Rows02880_02944 : List CellEndpoint := screenA121100Rows02880_02912++screenA121100Rows02912_02944
theorem screenA121100Block02880_02944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02880 screenA121100Boundary02944 screenA121100Rows02880_02944 :=
  screenA121100Block02880_02912.append screenA121100Block02912_02944

def screenA121100Rows02816_02944 : List CellEndpoint := screenA121100Rows02816_02880++screenA121100Rows02880_02944
theorem screenA121100Block02816_02944 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02816 screenA121100Boundary02944 screenA121100Rows02816_02944 :=
  screenA121100Block02816_02880.append screenA121100Block02880_02944

def screenA121100Rows02944_03008 : List CellEndpoint := screenA121100Rows02944_02976++screenA121100Rows02976_03008
theorem screenA121100Block02944_03008 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02944 screenA121100Boundary03008 screenA121100Rows02944_03008 :=
  screenA121100Block02944_02976.append screenA121100Block02976_03008

def screenA121100Rows03008_03072 : List CellEndpoint := screenA121100Rows03008_03040++screenA121100Rows03040_03072
theorem screenA121100Block03008_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary03008 screenA121100Boundary03072 screenA121100Rows03008_03072 :=
  screenA121100Block03008_03040.append screenA121100Block03040_03072

def screenA121100Rows02944_03072 : List CellEndpoint := screenA121100Rows02944_03008++screenA121100Rows03008_03072
theorem screenA121100Block02944_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02944 screenA121100Boundary03072 screenA121100Rows02944_03072 :=
  screenA121100Block02944_03008.append screenA121100Block03008_03072

def screenA121100Rows02816_03072 : List CellEndpoint := screenA121100Rows02816_02944++screenA121100Rows02944_03072
theorem screenA121100Block02816_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02816 screenA121100Boundary03072 screenA121100Rows02816_03072 :=
  screenA121100Block02816_02944.append screenA121100Block02944_03072

def screenA121100Rows02560_03072 : List CellEndpoint := screenA121100Rows02560_02816++screenA121100Rows02816_03072
theorem screenA121100Block02560_03072 : GridCertificateBlock screenA121100Parameters screenA121100Boundary02560 screenA121100Boundary03072 screenA121100Rows02560_03072 :=
  screenA121100Block02560_02816.append screenA121100Block02816_03072

end V8.RealModel.ScreenGrid
