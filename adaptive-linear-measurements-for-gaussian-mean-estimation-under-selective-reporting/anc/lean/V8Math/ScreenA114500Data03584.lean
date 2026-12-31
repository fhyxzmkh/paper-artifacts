import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows03584_03616 : List CellEndpoint := [
  ⟨3841160,4102937⟩,
  ⟨3841023,4102808⟩,
  ⟨3840887,4102679⟩,
  ⟨3840750,4102550⟩,
  ⟨3840613,4102421⟩,
  ⟨3840476,4102292⟩,
  ⟨3840339,4102163⟩,
  ⟨3840203,4102034⟩,
  ⟨3840066,4101905⟩,
  ⟨3839929,4101776⟩,
  ⟨3839793,4101648⟩,
  ⟨3839656,4101519⟩,
  ⟨3839520,4101390⟩,
  ⟨3839383,4101262⟩,
  ⟨3839247,4101133⟩,
  ⟨3839110,4101004⟩,
  ⟨3838974,4100876⟩,
  ⟨3838837,4100747⟩,
  ⟨3838701,4100619⟩,
  ⟨3838565,4100490⟩,
  ⟨3838428,4100362⟩,
  ⟨3838292,4100233⟩,
  ⟨3838156,4100105⟩,
  ⟨3838020,4099977⟩,
  ⟨3837884,4099848⟩,
  ⟨3837748,4099720⟩,
  ⟨3837612,4099592⟩,
  ⟨3837475,4099464⟩,
  ⟨3837339,4099336⟩,
  ⟨3837203,4099207⟩,
  ⟨3837068,4099079⟩,
  ⟨3836932,4098951⟩
]

theorem screenA114500Block03584_03616 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03584 screenA114500Boundary03616 screenA114500Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3584 screenA114500Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03616_03648 : List CellEndpoint := [
  ⟨3836796,4098823⟩,
  ⟨3836660,4098695⟩,
  ⟨3836524,4098567⟩,
  ⟨3836388,4098439⟩,
  ⟨3836253,4098311⟩,
  ⟨3836117,4098183⟩,
  ⟨3835981,4098055⟩,
  ⟨3835846,4097928⟩,
  ⟨3835710,4097800⟩,
  ⟨3835574,4097672⟩,
  ⟨3835439,4097544⟩,
  ⟨3835303,4097417⟩,
  ⟨3835168,4097289⟩,
  ⟨3835032,4097161⟩,
  ⟨3834897,4097034⟩,
  ⟨3834762,4096906⟩,
  ⟨3834626,4096779⟩,
  ⟨3834491,4096651⟩,
  ⟨3834356,4096524⟩,
  ⟨3834220,4096396⟩,
  ⟨3834085,4096269⟩,
  ⟨3833950,4096141⟩,
  ⟨3833815,4096014⟩,
  ⟨3833680,4095887⟩,
  ⟨3833545,4095759⟩,
  ⟨3833410,4095632⟩,
  ⟨3833275,4095505⟩,
  ⟨3833140,4095378⟩,
  ⟨3833005,4095251⟩,
  ⟨3832870,4095123⟩,
  ⟨3832735,4094996⟩,
  ⟨3832600,4094869⟩
]

theorem screenA114500Block03616_03648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03616 screenA114500Boundary03648 screenA114500Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3616 screenA114500Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03648_03680 : List CellEndpoint := [
  ⟨3832465,4094742⟩,
  ⟨3832330,4094615⟩,
  ⟨3832196,4094488⟩,
  ⟨3832061,4094361⟩,
  ⟨3831926,4094234⟩,
  ⟨3831792,4094107⟩,
  ⟨3831657,4093981⟩,
  ⟨3831522,4093854⟩,
  ⟨3831388,4093727⟩,
  ⟨3831253,4093600⟩,
  ⟨3831119,4093473⟩,
  ⟨3830984,4093347⟩,
  ⟨3830850,4093220⟩,
  ⟨3830715,4093093⟩,
  ⟨3830581,4092967⟩,
  ⟨3830447,4092840⟩,
  ⟨3830312,4092714⟩,
  ⟨3830178,4092587⟩,
  ⟨3830044,4092461⟩,
  ⟨3829910,4092334⟩,
  ⟨3829776,4092208⟩,
  ⟨3829641,4092082⟩,
  ⟨3829507,4091955⟩,
  ⟨3829373,4091829⟩,
  ⟨3829239,4091703⟩,
  ⟨3829105,4091576⟩,
  ⟨3828971,4091450⟩,
  ⟨3828837,4091324⟩,
  ⟨3828703,4091198⟩,
  ⟨3828569,4091072⟩,
  ⟨3828436,4090945⟩,
  ⟨3828302,4090819⟩
]

theorem screenA114500Block03648_03680 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03648 screenA114500Boundary03680 screenA114500Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3648 screenA114500Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03680_03712 : List CellEndpoint := [
  ⟨3828168,4090693⟩,
  ⟨3828034,4090567⟩,
  ⟨3827901,4090441⟩,
  ⟨3827767,4090315⟩,
  ⟨3827633,4090189⟩,
  ⟨3827500,4090063⟩,
  ⟨3827366,4089938⟩,
  ⟨3827232,4089812⟩,
  ⟨3827099,4089686⟩,
  ⟨3826965,4089560⟩,
  ⟨3826832,4089434⟩,
  ⟨3826699,4089309⟩,
  ⟨3826565,4089183⟩,
  ⟨3826432,4089057⟩,
  ⟨3826298,4088932⟩,
  ⟨3826165,4088806⟩,
  ⟨3826032,4088681⟩,
  ⟨3825899,4088555⟩,
  ⟨3825765,4088430⟩,
  ⟨3825632,4088304⟩,
  ⟨3825499,4088179⟩,
  ⟨3825366,4088053⟩,
  ⟨3825233,4087928⟩,
  ⟨3825100,4087803⟩,
  ⟨3824967,4087677⟩,
  ⟨3824834,4087552⟩,
  ⟨3824701,4087427⟩,
  ⟨3824568,4087301⟩,
  ⟨3824435,4087176⟩,
  ⟨3824302,4087051⟩,
  ⟨3824169,4086926⟩,
  ⟨3824037,4086801⟩
]

theorem screenA114500Block03680_03712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03680 screenA114500Boundary03712 screenA114500Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3680 screenA114500Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03712_03744 : List CellEndpoint := [
  ⟨3823904,4086676⟩,
  ⟨3823771,4086551⟩,
  ⟨3823638,4086426⟩,
  ⟨3823506,4086301⟩,
  ⟨3823373,4086176⟩,
  ⟨3823240,4086051⟩,
  ⟨3823108,4085926⟩,
  ⟨3822975,4085801⟩,
  ⟨3822843,4085676⟩,
  ⟨3822710,4085552⟩,
  ⟨3822578,4085427⟩,
  ⟨3822445,4085302⟩,
  ⟨3822313,4085177⟩,
  ⟨3822181,4085053⟩,
  ⟨3822048,4084928⟩,
  ⟨3821916,4084803⟩,
  ⟨3821784,4084679⟩,
  ⟨3821652,4084554⟩,
  ⟨3821519,4084430⟩,
  ⟨3821387,4084305⟩,
  ⟨3821255,4084181⟩,
  ⟨3821123,4084056⟩,
  ⟨3820991,4083932⟩,
  ⟨3820859,4083807⟩,
  ⟨3820727,4083683⟩,
  ⟨3820595,4083559⟩,
  ⟨3820463,4083434⟩,
  ⟨3820331,4083310⟩,
  ⟨3820199,4083186⟩,
  ⟨3820067,4083062⟩,
  ⟨3819935,4082938⟩,
  ⟨3819804,4082813⟩
]

theorem screenA114500Block03712_03744 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03712 screenA114500Boundary03744 screenA114500Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3712 screenA114500Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03744_03776 : List CellEndpoint := [
  ⟨3819672,4082689⟩,
  ⟨3819540,4082565⟩,
  ⟨3819409,4082441⟩,
  ⟨3819277,4082317⟩,
  ⟨3819145,4082193⟩,
  ⟨3819014,4082069⟩,
  ⟨3818882,4081945⟩,
  ⟨3818750,4081821⟩,
  ⟨3818619,4081697⟩,
  ⟨3818487,4081574⟩,
  ⟨3818356,4081450⟩,
  ⟨3818225,4081326⟩,
  ⟨3818093,4081202⟩,
  ⟨3817962,4081079⟩,
  ⟨3817831,4080955⟩,
  ⟨3817699,4080831⟩,
  ⟨3817568,4080707⟩,
  ⟨3817437,4080584⟩,
  ⟨3817306,4080460⟩,
  ⟨3817174,4080337⟩,
  ⟨3817043,4080213⟩,
  ⟨3816912,4080090⟩,
  ⟨3816781,4079966⟩,
  ⟨3816650,4079843⟩,
  ⟨3816519,4079719⟩,
  ⟨3816388,4079596⟩,
  ⟨3816257,4079473⟩,
  ⟨3816126,4079349⟩,
  ⟨3815995,4079226⟩,
  ⟨3815864,4079103⟩,
  ⟨3815733,4078980⟩,
  ⟨3815603,4078856⟩
]

theorem screenA114500Block03744_03776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03744 screenA114500Boundary03776 screenA114500Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3744 screenA114500Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03776_03808 : List CellEndpoint := [
  ⟨3815472,4078733⟩,
  ⟨3815341,4078610⟩,
  ⟨3815210,4078487⟩,
  ⟨3815080,4078364⟩,
  ⟨3814949,4078241⟩,
  ⟨3814819,4078118⟩,
  ⟨3814688,4077995⟩,
  ⟨3814557,4077872⟩,
  ⟨3814427,4077749⟩,
  ⟨3814296,4077626⟩,
  ⟨3814166,4077503⟩,
  ⟨3814035,4077380⟩,
  ⟨3813905,4077257⟩,
  ⟨3813775,4077135⟩,
  ⟨3813644,4077012⟩,
  ⟨3813514,4076889⟩,
  ⟨3813384,4076766⟩,
  ⟨3813253,4076644⟩,
  ⟨3813123,4076521⟩,
  ⟨3812993,4076399⟩,
  ⟨3812863,4076276⟩,
  ⟨3812733,4076153⟩,
  ⟨3812603,4076031⟩,
  ⟨3812473,4075908⟩,
  ⟨3812342,4075786⟩,
  ⟨3812212,4075663⟩,
  ⟨3812082,4075541⟩,
  ⟨3811953,4075419⟩,
  ⟨3811823,4075296⟩,
  ⟨3811693,4075174⟩,
  ⟨3811563,4075052⟩,
  ⟨3811433,4074929⟩
]

theorem screenA114500Block03776_03808 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03776 screenA114500Boundary03808 screenA114500Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3776 screenA114500Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03808_03840 : List CellEndpoint := [
  ⟨3811303,4074807⟩,
  ⟨3811173,4074685⟩,
  ⟨3811044,4074563⟩,
  ⟨3810914,4074441⟩,
  ⟨3810784,4074318⟩,
  ⟨3810655,4074196⟩,
  ⟨3810525,4074074⟩,
  ⟨3810395,4073952⟩,
  ⟨3810266,4073830⟩,
  ⟨3810136,4073708⟩,
  ⟨3810007,4073586⟩,
  ⟨3809877,4073464⟩,
  ⟨3809748,4073342⟩,
  ⟨3809618,4073221⟩,
  ⟨3809489,4073099⟩,
  ⟨3809360,4072977⟩,
  ⟨3809230,4072855⟩,
  ⟨3809101,4072733⟩,
  ⟨3808972,4072612⟩,
  ⟨3808843,4072490⟩,
  ⟨3808713,4072368⟩,
  ⟨3808584,4072247⟩,
  ⟨3808455,4072125⟩,
  ⟨3808326,4072003⟩,
  ⟨3808197,4071882⟩,
  ⟨3808068,4071760⟩,
  ⟨3807939,4071639⟩,
  ⟨3807810,4071517⟩,
  ⟨3807681,4071396⟩,
  ⟨3807552,4071275⟩,
  ⟨3807423,4071153⟩,
  ⟨3807294,4071032⟩
]

theorem screenA114500Block03808_03840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03808 screenA114500Boundary03840 screenA114500Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3808 screenA114500Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03840_03872 : List CellEndpoint := [
  ⟨3807165,4070910⟩,
  ⟨3807036,4070789⟩,
  ⟨3806908,4070668⟩,
  ⟨3806779,4070547⟩,
  ⟨3806650,4070425⟩,
  ⟨3806522,4070304⟩,
  ⟨3806393,4070183⟩,
  ⟨3806264,4070062⟩,
  ⟨3806136,4069941⟩,
  ⟨3806007,4069820⟩,
  ⟨3805878,4069699⟩,
  ⟨3805750,4069578⟩,
  ⟨3805621,4069457⟩,
  ⟨3805493,4069336⟩,
  ⟨3805365,4069215⟩,
  ⟨3805236,4069094⟩,
  ⟨3805108,4068973⟩,
  ⟨3804979,4068852⟩,
  ⟨3804851,4068731⟩,
  ⟨3804723,4068611⟩,
  ⟨3804595,4068490⟩,
  ⟨3804466,4068369⟩,
  ⟨3804338,4068248⟩,
  ⟨3804210,4068128⟩,
  ⟨3804082,4068007⟩,
  ⟨3803954,4067886⟩,
  ⟨3803826,4067766⟩,
  ⟨3803698,4067645⟩,
  ⟨3803570,4067525⟩,
  ⟨3803442,4067404⟩,
  ⟨3803314,4067284⟩,
  ⟨3803186,4067163⟩
]

theorem screenA114500Block03840_03872 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03840 screenA114500Boundary03872 screenA114500Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3840 screenA114500Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03872_03904 : List CellEndpoint := [
  ⟨3803058,4067043⟩,
  ⟨3802930,4066922⟩,
  ⟨3802802,4066802⟩,
  ⟨3802674,4066682⟩,
  ⟨3802546,4066561⟩,
  ⟨3802419,4066441⟩,
  ⟨3802291,4066321⟩,
  ⟨3802163,4066201⟩,
  ⟨3802036,4066080⟩,
  ⟨3801908,4065960⟩,
  ⟨3801780,4065840⟩,
  ⟨3801653,4065720⟩,
  ⟨3801525,4065600⟩,
  ⟨3801398,4065480⟩,
  ⟨3801270,4065360⟩,
  ⟨3801143,4065240⟩,
  ⟨3801015,4065120⟩,
  ⟨3800888,4065000⟩,
  ⟨3800760,4064880⟩,
  ⟨3800633,4064760⟩,
  ⟨3800506,4064640⟩,
  ⟨3800378,4064520⟩,
  ⟨3800251,4064400⟩,
  ⟨3800124,4064281⟩,
  ⟨3799997,4064161⟩,
  ⟨3799869,4064041⟩,
  ⟨3799742,4063921⟩,
  ⟨3799615,4063802⟩,
  ⟨3799488,4063682⟩,
  ⟨3799361,4063562⟩,
  ⟨3799234,4063443⟩,
  ⟨3799107,4063323⟩
]

theorem screenA114500Block03872_03904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03872 screenA114500Boundary03904 screenA114500Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3872 screenA114500Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03904_03936 : List CellEndpoint := [
  ⟨3798980,4063204⟩,
  ⟨3798853,4063084⟩,
  ⟨3798726,4062965⟩,
  ⟨3798599,4062845⟩,
  ⟨3798472,4062726⟩,
  ⟨3798346,4062606⟩,
  ⟨3798219,4062487⟩,
  ⟨3798092,4062368⟩,
  ⟨3797965,4062248⟩,
  ⟨3797838,4062129⟩,
  ⟨3797712,4062010⟩,
  ⟨3797585,4061891⟩,
  ⟨3797458,4061771⟩,
  ⟨3797332,4061652⟩,
  ⟨3797205,4061533⟩,
  ⟨3797079,4061414⟩,
  ⟨3796952,4061295⟩,
  ⟨3796826,4061176⟩,
  ⟨3796699,4061057⟩,
  ⟨3796573,4060938⟩,
  ⟨3796446,4060819⟩,
  ⟨3796320,4060700⟩,
  ⟨3796194,4060581⟩,
  ⟨3796067,4060462⟩,
  ⟨3795941,4060343⟩,
  ⟨3795815,4060224⟩,
  ⟨3795688,4060105⟩,
  ⟨3795562,4059986⟩,
  ⟨3795436,4059868⟩,
  ⟨3795310,4059749⟩,
  ⟨3795184,4059630⟩,
  ⟨3795058,4059511⟩
]

theorem screenA114500Block03904_03936 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03904 screenA114500Boundary03936 screenA114500Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3904 screenA114500Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03936_03968 : List CellEndpoint := [
  ⟨3794932,4059393⟩,
  ⟨3794806,4059274⟩,
  ⟨3794680,4059155⟩,
  ⟨3794554,4059037⟩,
  ⟨3794428,4058918⟩,
  ⟨3794302,4058800⟩,
  ⟨3794176,4058681⟩,
  ⟨3794050,4058563⟩,
  ⟨3793924,4058444⟩,
  ⟨3793798,4058326⟩,
  ⟨3793672,4058208⟩,
  ⟨3793547,4058089⟩,
  ⟨3793421,4057971⟩,
  ⟨3793295,4057852⟩,
  ⟨3793170,4057734⟩,
  ⟨3793044,4057616⟩,
  ⟨3792918,4057498⟩,
  ⟨3792793,4057379⟩,
  ⟨3792667,4057261⟩,
  ⟨3792542,4057143⟩,
  ⟨3792416,4057025⟩,
  ⟨3792291,4056907⟩,
  ⟨3792165,4056789⟩,
  ⟨3792040,4056671⟩,
  ⟨3791914,4056553⟩,
  ⟨3791789,4056435⟩,
  ⟨3791664,4056317⟩,
  ⟨3791538,4056199⟩,
  ⟨3791413,4056081⟩,
  ⟨3791288,4055963⟩,
  ⟨3791163,4055845⟩,
  ⟨3791037,4055727⟩
]

theorem screenA114500Block03936_03968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03936 screenA114500Boundary03968 screenA114500Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3936 screenA114500Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03968_04000 : List CellEndpoint := [
  ⟨3790912,4055609⟩,
  ⟨3790787,4055492⟩,
  ⟨3790662,4055374⟩,
  ⟨3790537,4055256⟩,
  ⟨3790412,4055138⟩,
  ⟨3790287,4055021⟩,
  ⟨3790162,4054903⟩,
  ⟨3790037,4054785⟩,
  ⟨3789912,4054668⟩,
  ⟨3789787,4054550⟩,
  ⟨3789662,4054433⟩,
  ⟨3789537,4054315⟩,
  ⟨3789412,4054198⟩,
  ⟨3789287,4054080⟩,
  ⟨3789163,4053963⟩,
  ⟨3789038,4053845⟩,
  ⟨3788913,4053728⟩,
  ⟨3788789,4053611⟩,
  ⟨3788664,4053493⟩,
  ⟨3788539,4053376⟩,
  ⟨3788415,4053259⟩,
  ⟨3788290,4053141⟩,
  ⟨3788165,4053024⟩,
  ⟨3788041,4052907⟩,
  ⟨3787916,4052790⟩,
  ⟨3787792,4052673⟩,
  ⟨3787667,4052556⟩,
  ⟨3787543,4052438⟩,
  ⟨3787419,4052321⟩,
  ⟨3787294,4052204⟩,
  ⟨3787170,4052087⟩,
  ⟨3787046,4051970⟩
]

theorem screenA114500Block03968_04000 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03968 screenA114500Boundary04000 screenA114500Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3968 screenA114500Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04000_04032 : List CellEndpoint := [
  ⟨3786921,4051853⟩,
  ⟨3786797,4051736⟩,
  ⟨3786673,4051619⟩,
  ⟨3786549,4051503⟩,
  ⟨3786424,4051386⟩,
  ⟨3786300,4051269⟩,
  ⟨3786176,4051152⟩,
  ⟨3786052,4051035⟩,
  ⟨3785928,4050918⟩,
  ⟨3785804,4050802⟩,
  ⟨3785680,4050685⟩,
  ⟨3785556,4050568⟩,
  ⟨3785432,4050452⟩,
  ⟨3785308,4050335⟩,
  ⟨3785184,4050218⟩,
  ⟨3785060,4050102⟩,
  ⟨3784936,4049985⟩,
  ⟨3784812,4049869⟩,
  ⟨3784689,4049752⟩,
  ⟨3784565,4049636⟩,
  ⟨3784441,4049519⟩,
  ⟨3784317,4049403⟩,
  ⟨3784194,4049287⟩,
  ⟨3784070,4049170⟩,
  ⟨3783946,4049054⟩,
  ⟨3783823,4048938⟩,
  ⟨3783699,4048821⟩,
  ⟨3783576,4048705⟩,
  ⟨3783452,4048589⟩,
  ⟨3783329,4048472⟩,
  ⟨3783205,4048356⟩,
  ⟨3783082,4048240⟩
]

theorem screenA114500Block04000_04032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04000 screenA114500Boundary04032 screenA114500Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4000 screenA114500Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04032_04064 : List CellEndpoint := [
  ⟨3782958,4048124⟩,
  ⟨3782835,4048008⟩,
  ⟨3782712,4047892⟩,
  ⟨3782588,4047776⟩,
  ⟨3782465,4047660⟩,
  ⟨3782342,4047544⟩,
  ⟨3782218,4047428⟩,
  ⟨3782095,4047312⟩,
  ⟨3781972,4047196⟩,
  ⟨3781849,4047080⟩,
  ⟨3781726,4046964⟩,
  ⟨3781602,4046848⟩,
  ⟨3781479,4046732⟩,
  ⟨3781356,4046617⟩,
  ⟨3781233,4046501⟩,
  ⟨3781110,4046385⟩,
  ⟨3780987,4046269⟩,
  ⟨3780864,4046154⟩,
  ⟨3780741,4046038⟩,
  ⟨3780618,4045922⟩,
  ⟨3780496,4045807⟩,
  ⟨3780373,4045691⟩,
  ⟨3780250,4045575⟩,
  ⟨3780127,4045460⟩,
  ⟨3780004,4045344⟩,
  ⟨3779882,4045229⟩,
  ⟨3779759,4045113⟩,
  ⟨3779636,4044998⟩,
  ⟨3779513,4044883⟩,
  ⟨3779391,4044767⟩,
  ⟨3779268,4044652⟩,
  ⟨3779146,4044536⟩
]

theorem screenA114500Block04032_04064 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04032 screenA114500Boundary04064 screenA114500Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4032 screenA114500Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows04064_04096 : List CellEndpoint := [
  ⟨3779023,4044421⟩,
  ⟨3778900,4044306⟩,
  ⟨3778778,4044191⟩,
  ⟨3778656,4044075⟩,
  ⟨3778533,4043960⟩,
  ⟨3778411,4043845⟩,
  ⟨3778288,4043730⟩,
  ⟨3778166,4043615⟩,
  ⟨3778043,4043499⟩,
  ⟨3777921,4043384⟩,
  ⟨3777799,4043269⟩,
  ⟨3777677,4043154⟩,
  ⟨3777554,4043039⟩,
  ⟨3777432,4042924⟩,
  ⟨3777310,4042809⟩,
  ⟨3777188,4042694⟩,
  ⟨3777066,4042579⟩,
  ⟨3776944,4042465⟩,
  ⟨3776821,4042350⟩,
  ⟨3776699,4042235⟩,
  ⟨3776577,4042120⟩,
  ⟨3776455,4042005⟩,
  ⟨3776333,4041890⟩,
  ⟨3776211,4041776⟩,
  ⟨3776089,4041661⟩,
  ⟨3775968,4041546⟩,
  ⟨3775846,4041432⟩,
  ⟨3775724,4041317⟩,
  ⟨3775602,4041202⟩,
  ⟨3775480,4041088⟩,
  ⟨3775358,4040973⟩,
  ⟨3775237,4040859⟩
]

theorem screenA114500Block04064_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04064 screenA114500Boundary04096 screenA114500Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 4064 screenA114500Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03584_03648 : List CellEndpoint := screenA114500Rows03584_03616++screenA114500Rows03616_03648
theorem screenA114500Block03584_03648 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03584 screenA114500Boundary03648 screenA114500Rows03584_03648 :=
  screenA114500Block03584_03616.append screenA114500Block03616_03648

def screenA114500Rows03648_03712 : List CellEndpoint := screenA114500Rows03648_03680++screenA114500Rows03680_03712
theorem screenA114500Block03648_03712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03648 screenA114500Boundary03712 screenA114500Rows03648_03712 :=
  screenA114500Block03648_03680.append screenA114500Block03680_03712

def screenA114500Rows03584_03712 : List CellEndpoint := screenA114500Rows03584_03648++screenA114500Rows03648_03712
theorem screenA114500Block03584_03712 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03584 screenA114500Boundary03712 screenA114500Rows03584_03712 :=
  screenA114500Block03584_03648.append screenA114500Block03648_03712

def screenA114500Rows03712_03776 : List CellEndpoint := screenA114500Rows03712_03744++screenA114500Rows03744_03776
theorem screenA114500Block03712_03776 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03712 screenA114500Boundary03776 screenA114500Rows03712_03776 :=
  screenA114500Block03712_03744.append screenA114500Block03744_03776

def screenA114500Rows03776_03840 : List CellEndpoint := screenA114500Rows03776_03808++screenA114500Rows03808_03840
theorem screenA114500Block03776_03840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03776 screenA114500Boundary03840 screenA114500Rows03776_03840 :=
  screenA114500Block03776_03808.append screenA114500Block03808_03840

def screenA114500Rows03712_03840 : List CellEndpoint := screenA114500Rows03712_03776++screenA114500Rows03776_03840
theorem screenA114500Block03712_03840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03712 screenA114500Boundary03840 screenA114500Rows03712_03840 :=
  screenA114500Block03712_03776.append screenA114500Block03776_03840

def screenA114500Rows03584_03840 : List CellEndpoint := screenA114500Rows03584_03712++screenA114500Rows03712_03840
theorem screenA114500Block03584_03840 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03584 screenA114500Boundary03840 screenA114500Rows03584_03840 :=
  screenA114500Block03584_03712.append screenA114500Block03712_03840

def screenA114500Rows03840_03904 : List CellEndpoint := screenA114500Rows03840_03872++screenA114500Rows03872_03904
theorem screenA114500Block03840_03904 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03840 screenA114500Boundary03904 screenA114500Rows03840_03904 :=
  screenA114500Block03840_03872.append screenA114500Block03872_03904

def screenA114500Rows03904_03968 : List CellEndpoint := screenA114500Rows03904_03936++screenA114500Rows03936_03968
theorem screenA114500Block03904_03968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03904 screenA114500Boundary03968 screenA114500Rows03904_03968 :=
  screenA114500Block03904_03936.append screenA114500Block03936_03968

def screenA114500Rows03840_03968 : List CellEndpoint := screenA114500Rows03840_03904++screenA114500Rows03904_03968
theorem screenA114500Block03840_03968 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03840 screenA114500Boundary03968 screenA114500Rows03840_03968 :=
  screenA114500Block03840_03904.append screenA114500Block03904_03968

def screenA114500Rows03968_04032 : List CellEndpoint := screenA114500Rows03968_04000++screenA114500Rows04000_04032
theorem screenA114500Block03968_04032 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03968 screenA114500Boundary04032 screenA114500Rows03968_04032 :=
  screenA114500Block03968_04000.append screenA114500Block04000_04032

def screenA114500Rows04032_04096 : List CellEndpoint := screenA114500Rows04032_04064++screenA114500Rows04064_04096
theorem screenA114500Block04032_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary04032 screenA114500Boundary04096 screenA114500Rows04032_04096 :=
  screenA114500Block04032_04064.append screenA114500Block04064_04096

def screenA114500Rows03968_04096 : List CellEndpoint := screenA114500Rows03968_04032++screenA114500Rows04032_04096
theorem screenA114500Block03968_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03968 screenA114500Boundary04096 screenA114500Rows03968_04096 :=
  screenA114500Block03968_04032.append screenA114500Block04032_04096

def screenA114500Rows03840_04096 : List CellEndpoint := screenA114500Rows03840_03968++screenA114500Rows03968_04096
theorem screenA114500Block03840_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03840 screenA114500Boundary04096 screenA114500Rows03840_04096 :=
  screenA114500Block03840_03968.append screenA114500Block03968_04096

def screenA114500Rows03584_04096 : List CellEndpoint := screenA114500Rows03584_03840++screenA114500Rows03840_04096
theorem screenA114500Block03584_04096 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03584 screenA114500Boundary04096 screenA114500Rows03584_04096 :=
  screenA114500Block03584_03840.append screenA114500Block03840_04096

end V8.RealModel.ScreenGrid
