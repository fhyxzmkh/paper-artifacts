import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows06656_06688 : List CellEndpoint := [
  ⟨3829851,4092299⟩,
  ⟨3829777,4092230⟩,
  ⟨3829703,4092160⟩,
  ⟨3829629,4092090⟩,
  ⟨3829555,4092021⟩,
  ⟨3829481,4091951⟩,
  ⟨3829407,4091881⟩,
  ⟨3829333,4091812⟩,
  ⟨3829259,4091742⟩,
  ⟨3829185,4091673⟩,
  ⟨3829111,4091603⟩,
  ⟨3829037,4091534⟩,
  ⟨3828964,4091464⟩,
  ⟨3828890,4091394⟩,
  ⟨3828816,4091325⟩,
  ⟨3828742,4091255⟩,
  ⟨3828668,4091186⟩,
  ⟨3828594,4091116⟩,
  ⟨3828520,4091047⟩,
  ⟨3828446,4090977⟩,
  ⟨3828372,4090908⟩,
  ⟨3828299,4090839⟩,
  ⟨3828225,4090769⟩,
  ⟨3828151,4090700⟩,
  ⟨3828077,4090630⟩,
  ⟨3828003,4090561⟩,
  ⟨3827930,4090491⟩,
  ⟨3827856,4090422⟩,
  ⟨3827782,4090353⟩,
  ⟨3827708,4090283⟩,
  ⟨3827635,4090214⟩,
  ⟨3827561,4090144⟩
]

theorem screenA353500Block06656_06688 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06656 screenA353500Boundary06688 screenA353500Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6656 screenA353500Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06688_06720 : List CellEndpoint := [
  ⟨3827487,4090075⟩,
  ⟨3827413,4090006⟩,
  ⟨3827340,4089936⟩,
  ⟨3827266,4089867⟩,
  ⟨3827192,4089798⟩,
  ⟨3827119,4089728⟩,
  ⟨3827045,4089659⟩,
  ⟨3826971,4089590⟩,
  ⟨3826898,4089520⟩,
  ⟨3826824,4089451⟩,
  ⟨3826750,4089382⟩,
  ⟨3826677,4089313⟩,
  ⟨3826603,4089243⟩,
  ⟨3826530,4089174⟩,
  ⟨3826456,4089105⟩,
  ⟨3826382,4089036⟩,
  ⟨3826309,4088966⟩,
  ⟨3826235,4088897⟩,
  ⟨3826162,4088828⟩,
  ⟨3826088,4088759⟩,
  ⟨3826015,4088690⟩,
  ⟨3825941,4088621⟩,
  ⟨3825868,4088551⟩,
  ⟨3825794,4088482⟩,
  ⟨3825721,4088413⟩,
  ⟨3825647,4088344⟩,
  ⟨3825574,4088275⟩,
  ⟨3825500,4088206⟩,
  ⟨3825427,4088137⟩,
  ⟨3825353,4088067⟩,
  ⟨3825280,4087998⟩,
  ⟨3825206,4087929⟩
]

theorem screenA353500Block06688_06720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06688 screenA353500Boundary06720 screenA353500Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6688 screenA353500Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06720_06752 : List CellEndpoint := [
  ⟨3825133,4087860⟩,
  ⟨3825060,4087791⟩,
  ⟨3824986,4087722⟩,
  ⟨3824913,4087653⟩,
  ⟨3824839,4087584⟩,
  ⟨3824766,4087515⟩,
  ⟨3824693,4087446⟩,
  ⟨3824619,4087377⟩,
  ⟨3824546,4087308⟩,
  ⟨3824473,4087239⟩,
  ⟨3824399,4087170⟩,
  ⟨3824326,4087101⟩,
  ⟨3824253,4087032⟩,
  ⟨3824179,4086963⟩,
  ⟨3824106,4086894⟩,
  ⟨3824033,4086825⟩,
  ⟨3823960,4086756⟩,
  ⟨3823886,4086688⟩,
  ⟨3823813,4086619⟩,
  ⟨3823740,4086550⟩,
  ⟨3823667,4086481⟩,
  ⟨3823593,4086412⟩,
  ⟨3823520,4086343⟩,
  ⟨3823447,4086274⟩,
  ⟨3823374,4086205⟩,
  ⟨3823301,4086137⟩,
  ⟨3823227,4086068⟩,
  ⟨3823154,4085999⟩,
  ⟨3823081,4085930⟩,
  ⟨3823008,4085861⟩,
  ⟨3822935,4085793⟩,
  ⟨3822862,4085724⟩
]

theorem screenA353500Block06720_06752 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06720 screenA353500Boundary06752 screenA353500Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6720 screenA353500Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06752_06784 : List CellEndpoint := [
  ⟨3822789,4085655⟩,
  ⟨3822715,4085586⟩,
  ⟨3822642,4085517⟩,
  ⟨3822569,4085449⟩,
  ⟨3822496,4085380⟩,
  ⟨3822423,4085311⟩,
  ⟨3822350,4085243⟩,
  ⟨3822277,4085174⟩,
  ⟨3822204,4085105⟩,
  ⟨3822131,4085036⟩,
  ⟨3822058,4084968⟩,
  ⟨3821985,4084899⟩,
  ⟨3821912,4084830⟩,
  ⟨3821839,4084762⟩,
  ⟨3821766,4084693⟩,
  ⟨3821693,4084624⟩,
  ⟨3821620,4084556⟩,
  ⟨3821547,4084487⟩,
  ⟨3821474,4084419⟩,
  ⟨3821401,4084350⟩,
  ⟨3821328,4084281⟩,
  ⟨3821255,4084213⟩,
  ⟨3821182,4084144⟩,
  ⟨3821109,4084076⟩,
  ⟨3821037,4084007⟩,
  ⟨3820964,4083939⟩,
  ⟨3820891,4083870⟩,
  ⟨3820818,4083802⟩,
  ⟨3820745,4083733⟩,
  ⟨3820672,4083665⟩,
  ⟨3820599,4083596⟩,
  ⟨3820527,4083528⟩
]

theorem screenA353500Block06752_06784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06752 screenA353500Boundary06784 screenA353500Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6752 screenA353500Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06784_06816 : List CellEndpoint := [
  ⟨3820454,4083459⟩,
  ⟨3820381,4083391⟩,
  ⟨3820308,4083322⟩,
  ⟨3820235,4083254⟩,
  ⟨3820163,4083185⟩,
  ⟨3820090,4083117⟩,
  ⟨3820017,4083048⟩,
  ⟨3819944,4082980⟩,
  ⟨3819872,4082912⟩,
  ⟨3819799,4082843⟩,
  ⟨3819726,4082775⟩,
  ⟨3819653,4082706⟩,
  ⟨3819581,4082638⟩,
  ⟨3819508,4082570⟩,
  ⟨3819435,4082501⟩,
  ⟨3819363,4082433⟩,
  ⟨3819290,4082365⟩,
  ⟨3819217,4082296⟩,
  ⟨3819145,4082228⟩,
  ⟨3819072,4082160⟩,
  ⟨3818999,4082091⟩,
  ⟨3818927,4082023⟩,
  ⟨3818854,4081955⟩,
  ⟨3818782,4081886⟩,
  ⟨3818709,4081818⟩,
  ⟨3818636,4081750⟩,
  ⟨3818564,4081682⟩,
  ⟨3818491,4081613⟩,
  ⟨3818419,4081545⟩,
  ⟨3818346,4081477⟩,
  ⟨3818274,4081409⟩,
  ⟨3818201,4081341⟩
]

theorem screenA353500Block06784_06816 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06784 screenA353500Boundary06816 screenA353500Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6784 screenA353500Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06816_06848 : List CellEndpoint := [
  ⟨3818129,4081272⟩,
  ⟨3818056,4081204⟩,
  ⟨3817984,4081136⟩,
  ⟨3817911,4081068⟩,
  ⟨3817839,4081000⟩,
  ⟨3817766,4080932⟩,
  ⟨3817694,4080863⟩,
  ⟨3817621,4080795⟩,
  ⟨3817549,4080727⟩,
  ⟨3817476,4080659⟩,
  ⟨3817404,4080591⟩,
  ⟨3817332,4080523⟩,
  ⟨3817259,4080455⟩,
  ⟨3817187,4080387⟩,
  ⟨3817114,4080319⟩,
  ⟨3817042,4080251⟩,
  ⟨3816970,4080183⟩,
  ⟨3816897,4080114⟩,
  ⟨3816825,4080046⟩,
  ⟨3816753,4079978⟩,
  ⟨3816680,4079910⟩,
  ⟨3816608,4079842⟩,
  ⟨3816536,4079774⟩,
  ⟨3816463,4079706⟩,
  ⟨3816391,4079638⟩,
  ⟨3816319,4079570⟩,
  ⟨3816247,4079503⟩,
  ⟨3816174,4079435⟩,
  ⟨3816102,4079367⟩,
  ⟨3816030,4079299⟩,
  ⟨3815957,4079231⟩,
  ⟨3815885,4079163⟩
]

theorem screenA353500Block06816_06848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06816 screenA353500Boundary06848 screenA353500Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6816 screenA353500Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06848_06880 : List CellEndpoint := [
  ⟨3815813,4079095⟩,
  ⟨3815741,4079027⟩,
  ⟨3815669,4078959⟩,
  ⟨3815596,4078891⟩,
  ⟨3815524,4078823⟩,
  ⟨3815452,4078756⟩,
  ⟨3815380,4078688⟩,
  ⟨3815308,4078620⟩,
  ⟨3815236,4078552⟩,
  ⟨3815163,4078484⟩,
  ⟨3815091,4078416⟩,
  ⟨3815019,4078349⟩,
  ⟨3814947,4078281⟩,
  ⟨3814875,4078213⟩,
  ⟨3814803,4078145⟩,
  ⟨3814731,4078077⟩,
  ⟨3814659,4078010⟩,
  ⟨3814587,4077942⟩,
  ⟨3814515,4077874⟩,
  ⟨3814443,4077806⟩,
  ⟨3814371,4077739⟩,
  ⟨3814299,4077671⟩,
  ⟨3814226,4077603⟩,
  ⟨3814154,4077536⟩,
  ⟨3814082,4077468⟩,
  ⟨3814010,4077400⟩,
  ⟨3813939,4077332⟩,
  ⟨3813867,4077265⟩,
  ⟨3813795,4077197⟩,
  ⟨3813723,4077129⟩,
  ⟨3813651,4077062⟩,
  ⟨3813579,4076994⟩
]

theorem screenA353500Block06848_06880 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06848 screenA353500Boundary06880 screenA353500Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6848 screenA353500Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06880_06912 : List CellEndpoint := [
  ⟨3813507,4076927⟩,
  ⟨3813435,4076859⟩,
  ⟨3813363,4076791⟩,
  ⟨3813291,4076724⟩,
  ⟨3813219,4076656⟩,
  ⟨3813147,4076589⟩,
  ⟨3813075,4076521⟩,
  ⟨3813004,4076453⟩,
  ⟨3812932,4076386⟩,
  ⟨3812860,4076318⟩,
  ⟨3812788,4076251⟩,
  ⟨3812716,4076183⟩,
  ⟨3812644,4076116⟩,
  ⟨3812573,4076048⟩,
  ⟨3812501,4075981⟩,
  ⟨3812429,4075913⟩,
  ⟨3812357,4075846⟩,
  ⟨3812285,4075778⟩,
  ⟨3812214,4075711⟩,
  ⟨3812142,4075643⟩,
  ⟨3812070,4075576⟩,
  ⟨3811998,4075508⟩,
  ⟨3811927,4075441⟩,
  ⟨3811855,4075374⟩,
  ⟨3811783,4075306⟩,
  ⟨3811712,4075239⟩,
  ⟨3811640,4075171⟩,
  ⟨3811568,4075104⟩,
  ⟨3811497,4075037⟩,
  ⟨3811425,4074969⟩,
  ⟨3811353,4074902⟩,
  ⟨3811282,4074835⟩
]

theorem screenA353500Block06880_06912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06880 screenA353500Boundary06912 screenA353500Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6880 screenA353500Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06912_06944 : List CellEndpoint := [
  ⟨3811210,4074767⟩,
  ⟨3811138,4074700⟩,
  ⟨3811067,4074633⟩,
  ⟨3810995,4074565⟩,
  ⟨3810924,4074498⟩,
  ⟨3810852,4074431⟩,
  ⟨3810780,4074363⟩,
  ⟨3810709,4074296⟩,
  ⟨3810637,4074229⟩,
  ⟨3810566,4074162⟩,
  ⟨3810494,4074094⟩,
  ⟨3810423,4074027⟩,
  ⟨3810351,4073960⟩,
  ⟨3810280,4073893⟩,
  ⟨3810208,4073825⟩,
  ⟨3810137,4073758⟩,
  ⟨3810065,4073691⟩,
  ⟨3809994,4073624⟩,
  ⟨3809922,4073557⟩,
  ⟨3809851,4073489⟩,
  ⟨3809779,4073422⟩,
  ⟨3809708,4073355⟩,
  ⟨3809636,4073288⟩,
  ⟨3809565,4073221⟩,
  ⟨3809493,4073154⟩,
  ⟨3809422,4073086⟩,
  ⟨3809351,4073019⟩,
  ⟨3809279,4072952⟩,
  ⟨3809208,4072885⟩,
  ⟨3809136,4072818⟩,
  ⟨3809065,4072751⟩,
  ⟨3808994,4072684⟩
]

theorem screenA353500Block06912_06944 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06912 screenA353500Boundary06944 screenA353500Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6912 screenA353500Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06944_06976 : List CellEndpoint := [
  ⟨3808922,4072617⟩,
  ⟨3808851,4072550⟩,
  ⟨3808780,4072483⟩,
  ⟨3808708,4072416⟩,
  ⟨3808637,4072349⟩,
  ⟨3808566,4072282⟩,
  ⟨3808495,4072215⟩,
  ⟨3808423,4072148⟩,
  ⟨3808352,4072081⟩,
  ⟨3808281,4072014⟩,
  ⟨3808209,4071947⟩,
  ⟨3808138,4071880⟩,
  ⟨3808067,4071813⟩,
  ⟨3807996,4071746⟩,
  ⟨3807924,4071679⟩,
  ⟨3807853,4071612⟩,
  ⟨3807782,4071545⟩,
  ⟨3807711,4071478⟩,
  ⟨3807640,4071411⟩,
  ⟨3807568,4071344⟩,
  ⟨3807497,4071277⟩,
  ⟨3807426,4071210⟩,
  ⟨3807355,4071144⟩,
  ⟨3807284,4071077⟩,
  ⟨3807213,4071010⟩,
  ⟨3807142,4070943⟩,
  ⟨3807070,4070876⟩,
  ⟨3806999,4070809⟩,
  ⟨3806928,4070743⟩,
  ⟨3806857,4070676⟩,
  ⟨3806786,4070609⟩,
  ⟨3806715,4070542⟩
]

theorem screenA353500Block06944_06976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06944 screenA353500Boundary06976 screenA353500Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6944 screenA353500Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06976_07008 : List CellEndpoint := [
  ⟨3806644,4070475⟩,
  ⟨3806573,4070409⟩,
  ⟨3806502,4070342⟩,
  ⟨3806431,4070275⟩,
  ⟨3806360,4070208⟩,
  ⟨3806289,4070141⟩,
  ⟨3806218,4070075⟩,
  ⟨3806147,4070008⟩,
  ⟨3806076,4069941⟩,
  ⟨3806005,4069875⟩,
  ⟨3805934,4069808⟩,
  ⟨3805863,4069741⟩,
  ⟨3805792,4069674⟩,
  ⟨3805721,4069608⟩,
  ⟨3805650,4069541⟩,
  ⟨3805579,4069474⟩,
  ⟨3805508,4069408⟩,
  ⟨3805437,4069341⟩,
  ⟨3805366,4069275⟩,
  ⟨3805295,4069208⟩,
  ⟨3805224,4069141⟩,
  ⟨3805154,4069075⟩,
  ⟨3805083,4069008⟩,
  ⟨3805012,4068942⟩,
  ⟨3804941,4068875⟩,
  ⟨3804870,4068808⟩,
  ⟨3804799,4068742⟩,
  ⟨3804729,4068675⟩,
  ⟨3804658,4068609⟩,
  ⟨3804587,4068542⟩,
  ⟨3804516,4068476⟩,
  ⟨3804445,4068409⟩
]

theorem screenA353500Block06976_07008 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06976 screenA353500Boundary07008 screenA353500Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 6976 screenA353500Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07008_07040 : List CellEndpoint := [
  ⟨3804375,4068343⟩,
  ⟨3804304,4068276⟩,
  ⟨3804233,4068210⟩,
  ⟨3804162,4068143⟩,
  ⟨3804092,4068077⟩,
  ⟨3804021,4068010⟩,
  ⟨3803950,4067944⟩,
  ⟨3803879,4067877⟩,
  ⟨3803809,4067811⟩,
  ⟨3803738,4067744⟩,
  ⟨3803667,4067678⟩,
  ⟨3803597,4067611⟩,
  ⟨3803526,4067545⟩,
  ⟨3803455,4067479⟩,
  ⟨3803385,4067412⟩,
  ⟨3803314,4067346⟩,
  ⟨3803243,4067279⟩,
  ⟨3803173,4067213⟩,
  ⟨3803102,4067147⟩,
  ⟨3803031,4067080⟩,
  ⟨3802961,4067014⟩,
  ⟨3802890,4066948⟩,
  ⟨3802820,4066881⟩,
  ⟨3802749,4066815⟩,
  ⟨3802678,4066749⟩,
  ⟨3802608,4066682⟩,
  ⟨3802537,4066616⟩,
  ⟨3802467,4066550⟩,
  ⟨3802396,4066484⟩,
  ⟨3802326,4066417⟩,
  ⟨3802255,4066351⟩,
  ⟨3802185,4066285⟩
]

theorem screenA353500Block07008_07040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07008 screenA353500Boundary07040 screenA353500Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7008 screenA353500Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07040_07072 : List CellEndpoint := [
  ⟨3802114,4066219⟩,
  ⟨3802044,4066152⟩,
  ⟨3801973,4066086⟩,
  ⟨3801903,4066020⟩,
  ⟨3801832,4065954⟩,
  ⟨3801762,4065887⟩,
  ⟨3801691,4065821⟩,
  ⟨3801621,4065755⟩,
  ⟨3801551,4065689⟩,
  ⟨3801480,4065623⟩,
  ⟨3801410,4065557⟩,
  ⟨3801339,4065490⟩,
  ⟨3801269,4065424⟩,
  ⟨3801199,4065358⟩,
  ⟨3801128,4065292⟩,
  ⟨3801058,4065226⟩,
  ⟨3800987,4065160⟩,
  ⟨3800917,4065094⟩,
  ⟨3800847,4065028⟩,
  ⟨3800776,4064961⟩,
  ⟨3800706,4064895⟩,
  ⟨3800636,4064829⟩,
  ⟨3800565,4064763⟩,
  ⟨3800495,4064697⟩,
  ⟨3800425,4064631⟩,
  ⟨3800355,4064565⟩,
  ⟨3800284,4064499⟩,
  ⟨3800214,4064433⟩,
  ⟨3800144,4064367⟩,
  ⟨3800074,4064301⟩,
  ⟨3800003,4064235⟩,
  ⟨3799933,4064169⟩
]

theorem screenA353500Block07040_07072 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07040 screenA353500Boundary07072 screenA353500Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7040 screenA353500Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07072_07104 : List CellEndpoint := [
  ⟨3799863,4064103⟩,
  ⟨3799793,4064037⟩,
  ⟨3799722,4063971⟩,
  ⟨3799652,4063905⟩,
  ⟨3799582,4063839⟩,
  ⟨3799512,4063773⟩,
  ⟨3799442,4063707⟩,
  ⟨3799371,4063642⟩,
  ⟨3799301,4063576⟩,
  ⟨3799231,4063510⟩,
  ⟨3799161,4063444⟩,
  ⟨3799091,4063378⟩,
  ⟨3799021,4063312⟩,
  ⟨3798951,4063246⟩,
  ⟨3798881,4063180⟩,
  ⟨3798810,4063114⟩,
  ⟨3798740,4063049⟩,
  ⟨3798670,4062983⟩,
  ⟨3798600,4062917⟩,
  ⟨3798530,4062851⟩,
  ⟨3798460,4062785⟩,
  ⟨3798390,4062720⟩,
  ⟨3798320,4062654⟩,
  ⟨3798250,4062588⟩,
  ⟨3798180,4062522⟩,
  ⟨3798110,4062456⟩,
  ⟨3798040,4062391⟩,
  ⟨3797970,4062325⟩,
  ⟨3797900,4062259⟩,
  ⟨3797830,4062193⟩,
  ⟨3797760,4062128⟩,
  ⟨3797690,4062062⟩
]

theorem screenA353500Block07072_07104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07072 screenA353500Boundary07104 screenA353500Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7072 screenA353500Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07104_07136 : List CellEndpoint := [
  ⟨3797620,4061996⟩,
  ⟨3797550,4061931⟩,
  ⟨3797480,4061865⟩,
  ⟨3797410,4061799⟩,
  ⟨3797340,4061734⟩,
  ⟨3797271,4061668⟩,
  ⟨3797201,4061602⟩,
  ⟨3797131,4061537⟩,
  ⟨3797061,4061471⟩,
  ⟨3796991,4061405⟩,
  ⟨3796921,4061340⟩,
  ⟨3796851,4061274⟩,
  ⟨3796781,4061208⟩,
  ⟨3796712,4061143⟩,
  ⟨3796642,4061077⟩,
  ⟨3796572,4061012⟩,
  ⟨3796502,4060946⟩,
  ⟨3796432,4060881⟩,
  ⟨3796363,4060815⟩,
  ⟨3796293,4060749⟩,
  ⟨3796223,4060684⟩,
  ⟨3796153,4060618⟩,
  ⟨3796083,4060553⟩,
  ⟨3796014,4060487⟩,
  ⟨3795944,4060422⟩,
  ⟨3795874,4060356⟩,
  ⟨3795805,4060291⟩,
  ⟨3795735,4060225⟩,
  ⟨3795665,4060160⟩,
  ⟨3795595,4060094⟩,
  ⟨3795526,4060029⟩,
  ⟨3795456,4059963⟩
]

theorem screenA353500Block07104_07136 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07104 screenA353500Boundary07136 screenA353500Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7104 screenA353500Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows07136_07168 : List CellEndpoint := [
  ⟨3795386,4059898⟩,
  ⟨3795317,4059833⟩,
  ⟨3795247,4059767⟩,
  ⟨3795177,4059702⟩,
  ⟨3795108,4059636⟩,
  ⟨3795038,4059571⟩,
  ⟨3794968,4059505⟩,
  ⟨3794899,4059440⟩,
  ⟨3794829,4059375⟩,
  ⟨3794760,4059309⟩,
  ⟨3794690,4059244⟩,
  ⟨3794621,4059179⟩,
  ⟨3794551,4059113⟩,
  ⟨3794481,4059048⟩,
  ⟨3794412,4058983⟩,
  ⟨3794342,4058917⟩,
  ⟨3794273,4058852⟩,
  ⟨3794203,4058787⟩,
  ⟨3794134,4058721⟩,
  ⟨3794064,4058656⟩,
  ⟨3793995,4058591⟩,
  ⟨3793925,4058525⟩,
  ⟨3793856,4058460⟩,
  ⟨3793786,4058395⟩,
  ⟨3793717,4058330⟩,
  ⟨3793647,4058264⟩,
  ⟨3793578,4058199⟩,
  ⟨3793508,4058134⟩,
  ⟨3793439,4058069⟩,
  ⟨3793370,4058004⟩,
  ⟨3793300,4057938⟩,
  ⟨3793231,4057873⟩
]

theorem screenA353500Block07136_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07136 screenA353500Boundary07168 screenA353500Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 7136 screenA353500Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows06656_06720 : List CellEndpoint := screenA353500Rows06656_06688++screenA353500Rows06688_06720
theorem screenA353500Block06656_06720 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06656 screenA353500Boundary06720 screenA353500Rows06656_06720 :=
  screenA353500Block06656_06688.append screenA353500Block06688_06720

def screenA353500Rows06720_06784 : List CellEndpoint := screenA353500Rows06720_06752++screenA353500Rows06752_06784
theorem screenA353500Block06720_06784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06720 screenA353500Boundary06784 screenA353500Rows06720_06784 :=
  screenA353500Block06720_06752.append screenA353500Block06752_06784

def screenA353500Rows06656_06784 : List CellEndpoint := screenA353500Rows06656_06720++screenA353500Rows06720_06784
theorem screenA353500Block06656_06784 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06656 screenA353500Boundary06784 screenA353500Rows06656_06784 :=
  screenA353500Block06656_06720.append screenA353500Block06720_06784

def screenA353500Rows06784_06848 : List CellEndpoint := screenA353500Rows06784_06816++screenA353500Rows06816_06848
theorem screenA353500Block06784_06848 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06784 screenA353500Boundary06848 screenA353500Rows06784_06848 :=
  screenA353500Block06784_06816.append screenA353500Block06816_06848

def screenA353500Rows06848_06912 : List CellEndpoint := screenA353500Rows06848_06880++screenA353500Rows06880_06912
theorem screenA353500Block06848_06912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06848 screenA353500Boundary06912 screenA353500Rows06848_06912 :=
  screenA353500Block06848_06880.append screenA353500Block06880_06912

def screenA353500Rows06784_06912 : List CellEndpoint := screenA353500Rows06784_06848++screenA353500Rows06848_06912
theorem screenA353500Block06784_06912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06784 screenA353500Boundary06912 screenA353500Rows06784_06912 :=
  screenA353500Block06784_06848.append screenA353500Block06848_06912

def screenA353500Rows06656_06912 : List CellEndpoint := screenA353500Rows06656_06784++screenA353500Rows06784_06912
theorem screenA353500Block06656_06912 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06656 screenA353500Boundary06912 screenA353500Rows06656_06912 :=
  screenA353500Block06656_06784.append screenA353500Block06784_06912

def screenA353500Rows06912_06976 : List CellEndpoint := screenA353500Rows06912_06944++screenA353500Rows06944_06976
theorem screenA353500Block06912_06976 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06912 screenA353500Boundary06976 screenA353500Rows06912_06976 :=
  screenA353500Block06912_06944.append screenA353500Block06944_06976

def screenA353500Rows06976_07040 : List CellEndpoint := screenA353500Rows06976_07008++screenA353500Rows07008_07040
theorem screenA353500Block06976_07040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06976 screenA353500Boundary07040 screenA353500Rows06976_07040 :=
  screenA353500Block06976_07008.append screenA353500Block07008_07040

def screenA353500Rows06912_07040 : List CellEndpoint := screenA353500Rows06912_06976++screenA353500Rows06976_07040
theorem screenA353500Block06912_07040 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06912 screenA353500Boundary07040 screenA353500Rows06912_07040 :=
  screenA353500Block06912_06976.append screenA353500Block06976_07040

def screenA353500Rows07040_07104 : List CellEndpoint := screenA353500Rows07040_07072++screenA353500Rows07072_07104
theorem screenA353500Block07040_07104 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07040 screenA353500Boundary07104 screenA353500Rows07040_07104 :=
  screenA353500Block07040_07072.append screenA353500Block07072_07104

def screenA353500Rows07104_07168 : List CellEndpoint := screenA353500Rows07104_07136++screenA353500Rows07136_07168
theorem screenA353500Block07104_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07104 screenA353500Boundary07168 screenA353500Rows07104_07168 :=
  screenA353500Block07104_07136.append screenA353500Block07136_07168

def screenA353500Rows07040_07168 : List CellEndpoint := screenA353500Rows07040_07104++screenA353500Rows07104_07168
theorem screenA353500Block07040_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary07040 screenA353500Boundary07168 screenA353500Rows07040_07168 :=
  screenA353500Block07040_07104.append screenA353500Block07104_07168

def screenA353500Rows06912_07168 : List CellEndpoint := screenA353500Rows06912_07040++screenA353500Rows07040_07168
theorem screenA353500Block06912_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06912 screenA353500Boundary07168 screenA353500Rows06912_07168 :=
  screenA353500Block06912_07040.append screenA353500Block07040_07168

def screenA353500Rows06656_07168 : List CellEndpoint := screenA353500Rows06656_06912++screenA353500Rows06912_07168
theorem screenA353500Block06656_07168 : GridCertificateBlock screenA353500Parameters screenA353500Boundary06656 screenA353500Boundary07168 screenA353500Rows06656_07168 :=
  screenA353500Block06656_06912.append screenA353500Block06912_07168

end V8.RealModel.ScreenGrid
