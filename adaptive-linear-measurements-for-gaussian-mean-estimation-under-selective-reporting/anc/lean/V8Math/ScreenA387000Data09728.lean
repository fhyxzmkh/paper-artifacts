import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows09728_09760 : List CellEndpoint := [
  ⟨3663659,3937290⟩,
  ⟨3663606,3937241⟩,
  ⟨3663553,3937191⟩,
  ⟨3663499,3937142⟩,
  ⟨3663446,3937093⟩,
  ⟨3663393,3937043⟩,
  ⟨3663339,3936994⟩,
  ⟨3663286,3936945⟩,
  ⟨3663233,3936896⟩,
  ⟨3663179,3936846⟩,
  ⟨3663126,3936797⟩,
  ⟨3663073,3936748⟩,
  ⟨3663019,3936698⟩,
  ⟨3662966,3936649⟩,
  ⟨3662913,3936600⟩,
  ⟨3662859,3936550⟩,
  ⟨3662806,3936501⟩,
  ⟨3662753,3936452⟩,
  ⟨3662700,3936403⟩,
  ⟨3662646,3936353⟩,
  ⟨3662593,3936304⟩,
  ⟨3662540,3936255⟩,
  ⟨3662486,3936206⟩,
  ⟨3662433,3936156⟩,
  ⟨3662380,3936107⟩,
  ⟨3662327,3936058⟩,
  ⟨3662273,3936009⟩,
  ⟨3662220,3935959⟩,
  ⟨3662167,3935910⟩,
  ⟨3662114,3935861⟩,
  ⟨3662061,3935812⟩,
  ⟨3662007,3935762⟩
]

theorem screenA387000Block09728_09760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09728 screenA387000Boundary09760 screenA387000Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9728 screenA387000Rows09728_09760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09760_09792 : List CellEndpoint := [
  ⟨3661954,3935713⟩,
  ⟨3661901,3935664⟩,
  ⟨3661848,3935615⟩,
  ⟨3661795,3935566⟩,
  ⟨3661741,3935516⟩,
  ⟨3661688,3935467⟩,
  ⟨3661635,3935418⟩,
  ⟨3661582,3935369⟩,
  ⟨3661529,3935320⟩,
  ⟨3661475,3935271⟩,
  ⟨3661422,3935221⟩,
  ⟨3661369,3935172⟩,
  ⟨3661316,3935123⟩,
  ⟨3661263,3935074⟩,
  ⟨3661210,3935025⟩,
  ⟨3661156,3934976⟩,
  ⟨3661103,3934926⟩,
  ⟨3661050,3934877⟩,
  ⟨3660997,3934828⟩,
  ⟨3660944,3934779⟩,
  ⟨3660891,3934730⟩,
  ⟨3660838,3934681⟩,
  ⟨3660784,3934632⟩,
  ⟨3660731,3934583⟩,
  ⟨3660678,3934534⟩,
  ⟨3660625,3934484⟩,
  ⟨3660572,3934435⟩,
  ⟨3660519,3934386⟩,
  ⟨3660466,3934337⟩,
  ⟨3660413,3934288⟩,
  ⟨3660360,3934239⟩,
  ⟨3660307,3934190⟩
]

theorem screenA387000Block09760_09792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09760 screenA387000Boundary09792 screenA387000Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9760 screenA387000Rows09760_09792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09792_09824 : List CellEndpoint := [
  ⟨3660253,3934141⟩,
  ⟨3660200,3934092⟩,
  ⟨3660147,3934043⟩,
  ⟨3660094,3933994⟩,
  ⟨3660041,3933945⟩,
  ⟨3659988,3933896⟩,
  ⟨3659935,3933847⟩,
  ⟨3659882,3933798⟩,
  ⟨3659829,3933749⟩,
  ⟨3659776,3933699⟩,
  ⟨3659723,3933650⟩,
  ⟨3659670,3933601⟩,
  ⟨3659617,3933552⟩,
  ⟨3659564,3933503⟩,
  ⟨3659511,3933454⟩,
  ⟨3659458,3933405⟩,
  ⟨3659405,3933356⟩,
  ⟨3659352,3933307⟩,
  ⟨3659299,3933258⟩,
  ⟨3659246,3933209⟩,
  ⟨3659193,3933160⟩,
  ⟨3659140,3933112⟩,
  ⟨3659087,3933063⟩,
  ⟨3659034,3933014⟩,
  ⟨3658981,3932965⟩,
  ⟨3658928,3932916⟩,
  ⟨3658875,3932867⟩,
  ⟨3658822,3932818⟩,
  ⟨3658769,3932769⟩,
  ⟨3658716,3932720⟩,
  ⟨3658663,3932671⟩,
  ⟨3658610,3932622⟩
]

theorem screenA387000Block09792_09824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09792 screenA387000Boundary09824 screenA387000Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9792 screenA387000Rows09792_09824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09824_09856 : List CellEndpoint := [
  ⟨3658557,3932573⟩,
  ⟨3658504,3932524⟩,
  ⟨3658451,3932475⟩,
  ⟨3658398,3932426⟩,
  ⟨3658345,3932377⟩,
  ⟨3658292,3932329⟩,
  ⟨3658239,3932280⟩,
  ⟨3658186,3932231⟩,
  ⟨3658134,3932182⟩,
  ⟨3658081,3932133⟩,
  ⟨3658028,3932084⟩,
  ⟨3657975,3932035⟩,
  ⟨3657922,3931986⟩,
  ⟨3657869,3931937⟩,
  ⟨3657816,3931889⟩,
  ⟨3657763,3931840⟩,
  ⟨3657711,3931791⟩,
  ⟨3657658,3931742⟩,
  ⟨3657605,3931693⟩,
  ⟨3657552,3931644⟩,
  ⟨3657499,3931596⟩,
  ⟨3657446,3931547⟩,
  ⟨3657393,3931498⟩,
  ⟨3657341,3931449⟩,
  ⟨3657288,3931400⟩,
  ⟨3657235,3931351⟩,
  ⟨3657182,3931303⟩,
  ⟨3657129,3931254⟩,
  ⟨3657076,3931205⟩,
  ⟨3657024,3931156⟩,
  ⟨3656971,3931107⟩,
  ⟨3656918,3931059⟩
]

theorem screenA387000Block09824_09856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09824 screenA387000Boundary09856 screenA387000Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9824 screenA387000Rows09824_09856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09856_09888 : List CellEndpoint := [
  ⟨3656865,3931010⟩,
  ⟨3656812,3930961⟩,
  ⟨3656760,3930912⟩,
  ⟨3656707,3930864⟩,
  ⟨3656654,3930815⟩,
  ⟨3656601,3930766⟩,
  ⟨3656549,3930717⟩,
  ⟨3656496,3930668⟩,
  ⟨3656443,3930620⟩,
  ⟨3656390,3930571⟩,
  ⟨3656338,3930522⟩,
  ⟨3656285,3930474⟩,
  ⟨3656232,3930425⟩,
  ⟨3656179,3930376⟩,
  ⟨3656127,3930327⟩,
  ⟨3656074,3930279⟩,
  ⟨3656021,3930230⟩,
  ⟨3655968,3930181⟩,
  ⟨3655916,3930133⟩,
  ⟨3655863,3930084⟩,
  ⟨3655810,3930035⟩,
  ⟨3655758,3929986⟩,
  ⟨3655705,3929938⟩,
  ⟨3655652,3929889⟩,
  ⟨3655600,3929840⟩,
  ⟨3655547,3929792⟩,
  ⟨3655494,3929743⟩,
  ⟨3655442,3929694⟩,
  ⟨3655389,3929646⟩,
  ⟨3655336,3929597⟩,
  ⟨3655284,3929548⟩,
  ⟨3655231,3929500⟩
]

theorem screenA387000Block09856_09888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09856 screenA387000Boundary09888 screenA387000Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9856 screenA387000Rows09856_09888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09888_09920 : List CellEndpoint := [
  ⟨3655178,3929451⟩,
  ⟨3655126,3929402⟩,
  ⟨3655073,3929354⟩,
  ⟨3655020,3929305⟩,
  ⟨3654968,3929257⟩,
  ⟨3654915,3929208⟩,
  ⟨3654862,3929159⟩,
  ⟨3654810,3929111⟩,
  ⟨3654757,3929062⟩,
  ⟨3654704,3929014⟩,
  ⟨3654652,3928965⟩,
  ⟨3654599,3928916⟩,
  ⟨3654547,3928868⟩,
  ⟨3654494,3928819⟩,
  ⟨3654441,3928771⟩,
  ⟨3654389,3928722⟩,
  ⟨3654336,3928673⟩,
  ⟨3654284,3928625⟩,
  ⟨3654231,3928576⟩,
  ⟨3654178,3928528⟩,
  ⟨3654126,3928479⟩,
  ⟨3654073,3928431⟩,
  ⟨3654021,3928382⟩,
  ⟨3653968,3928334⟩,
  ⟨3653916,3928285⟩,
  ⟨3653863,3928236⟩,
  ⟨3653810,3928188⟩,
  ⟨3653758,3928139⟩,
  ⟨3653705,3928091⟩,
  ⟨3653653,3928042⟩,
  ⟨3653600,3927994⟩,
  ⟨3653548,3927945⟩
]

theorem screenA387000Block09888_09920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09888 screenA387000Boundary09920 screenA387000Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9888 screenA387000Rows09888_09920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09920_09952 : List CellEndpoint := [
  ⟨3653495,3927897⟩,
  ⟨3653443,3927848⟩,
  ⟨3653390,3927800⟩,
  ⟨3653338,3927751⟩,
  ⟨3653285,3927703⟩,
  ⟨3653233,3927654⟩,
  ⟨3653180,3927606⟩,
  ⟨3653128,3927557⟩,
  ⟨3653075,3927509⟩,
  ⟨3653023,3927461⟩,
  ⟨3652970,3927412⟩,
  ⟨3652918,3927364⟩,
  ⟨3652865,3927315⟩,
  ⟨3652813,3927267⟩,
  ⟨3652760,3927218⟩,
  ⟨3652708,3927170⟩,
  ⟨3652655,3927121⟩,
  ⟨3652603,3927073⟩,
  ⟨3652551,3927025⟩,
  ⟨3652498,3926976⟩,
  ⟨3652446,3926928⟩,
  ⟨3652393,3926879⟩,
  ⟨3652341,3926831⟩,
  ⟨3652288,3926783⟩,
  ⟨3652236,3926734⟩,
  ⟨3652184,3926686⟩,
  ⟨3652131,3926637⟩,
  ⟨3652079,3926589⟩,
  ⟨3652026,3926541⟩,
  ⟨3651974,3926492⟩,
  ⟨3651922,3926444⟩,
  ⟨3651869,3926395⟩
]

theorem screenA387000Block09920_09952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09920 screenA387000Boundary09952 screenA387000Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9920 screenA387000Rows09920_09952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09952_09984 : List CellEndpoint := [
  ⟨3651817,3926347⟩,
  ⟨3651764,3926299⟩,
  ⟨3651712,3926250⟩,
  ⟨3651660,3926202⟩,
  ⟨3651607,3926154⟩,
  ⟨3651555,3926105⟩,
  ⟨3651503,3926057⟩,
  ⟨3651450,3926009⟩,
  ⟨3651398,3925960⟩,
  ⟨3651346,3925912⟩,
  ⟨3651293,3925864⟩,
  ⟨3651241,3925815⟩,
  ⟨3651189,3925767⟩,
  ⟨3651136,3925719⟩,
  ⟨3651084,3925670⟩,
  ⟨3651032,3925622⟩,
  ⟨3650979,3925574⟩,
  ⟨3650927,3925526⟩,
  ⟨3650875,3925477⟩,
  ⟨3650822,3925429⟩,
  ⟨3650770,3925381⟩,
  ⟨3650718,3925332⟩,
  ⟨3650665,3925284⟩,
  ⟨3650613,3925236⟩,
  ⟨3650561,3925188⟩,
  ⟨3650509,3925139⟩,
  ⟨3650456,3925091⟩,
  ⟨3650404,3925043⟩,
  ⟨3650352,3924995⟩,
  ⟨3650300,3924946⟩,
  ⟨3650247,3924898⟩,
  ⟨3650195,3924850⟩
]

theorem screenA387000Block09952_09984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09952 screenA387000Boundary09984 screenA387000Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9952 screenA387000Rows09952_09984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09984_10016 : List CellEndpoint := [
  ⟨3650143,3924802⟩,
  ⟨3650091,3924753⟩,
  ⟨3650038,3924705⟩,
  ⟨3649986,3924657⟩,
  ⟨3649934,3924609⟩,
  ⟨3649882,3924561⟩,
  ⟨3649830,3924512⟩,
  ⟨3649777,3924464⟩,
  ⟨3649725,3924416⟩,
  ⟨3649673,3924368⟩,
  ⟨3649621,3924320⟩,
  ⟨3649569,3924271⟩,
  ⟨3649516,3924223⟩,
  ⟨3649464,3924175⟩,
  ⟨3649412,3924127⟩,
  ⟨3649360,3924079⟩,
  ⟨3649308,3924031⟩,
  ⟨3649255,3923983⟩,
  ⟨3649203,3923934⟩,
  ⟨3649151,3923886⟩,
  ⟨3649099,3923838⟩,
  ⟨3649047,3923790⟩,
  ⟨3648995,3923742⟩,
  ⟨3648943,3923694⟩,
  ⟨3648890,3923646⟩,
  ⟨3648838,3923597⟩,
  ⟨3648786,3923549⟩,
  ⟨3648734,3923501⟩,
  ⟨3648682,3923453⟩,
  ⟨3648630,3923405⟩,
  ⟨3648578,3923357⟩,
  ⟨3648525,3923309⟩
]

theorem screenA387000Block09984_10016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09984 screenA387000Boundary10016 screenA387000Rows09984_10016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 9984 screenA387000Rows09984_10016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10016_10048 : List CellEndpoint := [
  ⟨3648473,3923261⟩,
  ⟨3648421,3923213⟩,
  ⟨3648369,3923165⟩,
  ⟨3648317,3923116⟩,
  ⟨3648265,3923068⟩,
  ⟨3648213,3923020⟩,
  ⟨3648161,3922972⟩,
  ⟨3648109,3922924⟩,
  ⟨3648057,3922876⟩,
  ⟨3648005,3922828⟩,
  ⟨3647952,3922780⟩,
  ⟨3647900,3922732⟩,
  ⟨3647848,3922684⟩,
  ⟨3647796,3922636⟩,
  ⟨3647744,3922588⟩,
  ⟨3647692,3922540⟩,
  ⟨3647640,3922492⟩,
  ⟨3647588,3922444⟩,
  ⟨3647536,3922396⟩,
  ⟨3647484,3922348⟩,
  ⟨3647432,3922300⟩,
  ⟨3647380,3922252⟩,
  ⟨3647328,3922204⟩,
  ⟨3647276,3922156⟩,
  ⟨3647224,3922108⟩,
  ⟨3647172,3922060⟩,
  ⟨3647120,3922012⟩,
  ⟨3647068,3921964⟩,
  ⟨3647016,3921916⟩,
  ⟨3646964,3921868⟩,
  ⟨3646912,3921820⟩,
  ⟨3646860,3921772⟩
]

theorem screenA387000Block10016_10048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10016 screenA387000Boundary10048 screenA387000Rows10016_10048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10016 screenA387000Rows10016_10048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10048_10080 : List CellEndpoint := [
  ⟨3646808,3921724⟩,
  ⟨3646756,3921676⟩,
  ⟨3646704,3921628⟩,
  ⟨3646652,3921580⟩,
  ⟨3646600,3921532⟩,
  ⟨3646548,3921484⟩,
  ⟨3646496,3921437⟩,
  ⟨3646444,3921389⟩,
  ⟨3646392,3921341⟩,
  ⟨3646340,3921293⟩,
  ⟨3646288,3921245⟩,
  ⟨3646237,3921197⟩,
  ⟨3646185,3921149⟩,
  ⟨3646133,3921101⟩,
  ⟨3646081,3921053⟩,
  ⟨3646029,3921005⟩,
  ⟨3645977,3920957⟩,
  ⟨3645925,3920910⟩,
  ⟨3645873,3920862⟩,
  ⟨3645821,3920814⟩,
  ⟨3645769,3920766⟩,
  ⟨3645717,3920718⟩,
  ⟨3645666,3920670⟩,
  ⟨3645614,3920622⟩,
  ⟨3645562,3920575⟩,
  ⟨3645510,3920527⟩,
  ⟨3645458,3920479⟩,
  ⟨3645406,3920431⟩,
  ⟨3645354,3920383⟩,
  ⟨3645303,3920335⟩,
  ⟨3645251,3920288⟩,
  ⟨3645199,3920240⟩
]

theorem screenA387000Block10048_10080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10048 screenA387000Boundary10080 screenA387000Rows10048_10080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10048 screenA387000Rows10048_10080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10080_10112 : List CellEndpoint := [
  ⟨3645147,3920192⟩,
  ⟨3645095,3920144⟩,
  ⟨3645043,3920096⟩,
  ⟨3644991,3920048⟩,
  ⟨3644940,3920001⟩,
  ⟨3644888,3919953⟩,
  ⟨3644836,3919905⟩,
  ⟨3644784,3919857⟩,
  ⟨3644732,3919810⟩,
  ⟨3644681,3919762⟩,
  ⟨3644629,3919714⟩,
  ⟨3644577,3919666⟩,
  ⟨3644525,3919618⟩,
  ⟨3644473,3919571⟩,
  ⟨3644422,3919523⟩,
  ⟨3644370,3919475⟩,
  ⟨3644318,3919427⟩,
  ⟨3644266,3919380⟩,
  ⟨3644215,3919332⟩,
  ⟨3644163,3919284⟩,
  ⟨3644111,3919236⟩,
  ⟨3644059,3919189⟩,
  ⟨3644008,3919141⟩,
  ⟨3643956,3919093⟩,
  ⟨3643904,3919046⟩,
  ⟨3643852,3918998⟩,
  ⟨3643801,3918950⟩,
  ⟨3643749,3918902⟩,
  ⟨3643697,3918855⟩,
  ⟨3643646,3918807⟩,
  ⟨3643594,3918759⟩,
  ⟨3643542,3918712⟩
]

theorem screenA387000Block10080_10112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10080 screenA387000Boundary10112 screenA387000Rows10080_10112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10080 screenA387000Rows10080_10112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10112_10144 : List CellEndpoint := [
  ⟨3643490,3918664⟩,
  ⟨3643439,3918616⟩,
  ⟨3643387,3918569⟩,
  ⟨3643335,3918521⟩,
  ⟨3643284,3918473⟩,
  ⟨3643232,3918426⟩,
  ⟨3643180,3918378⟩,
  ⟨3643129,3918330⟩,
  ⟨3643077,3918283⟩,
  ⟨3643025,3918235⟩,
  ⟨3642974,3918187⟩,
  ⟨3642922,3918140⟩,
  ⟨3642870,3918092⟩,
  ⟨3642819,3918044⟩,
  ⟨3642767,3917997⟩,
  ⟨3642715,3917949⟩,
  ⟨3642664,3917902⟩,
  ⟨3642612,3917854⟩,
  ⟨3642560,3917806⟩,
  ⟨3642509,3917759⟩,
  ⟨3642457,3917711⟩,
  ⟨3642405,3917664⟩,
  ⟨3642354,3917616⟩,
  ⟨3642302,3917568⟩,
  ⟨3642251,3917521⟩,
  ⟨3642199,3917473⟩,
  ⟨3642147,3917426⟩,
  ⟨3642096,3917378⟩,
  ⟨3642044,3917331⟩,
  ⟨3641993,3917283⟩,
  ⟨3641941,3917235⟩,
  ⟨3641889,3917188⟩
]

theorem screenA387000Block10112_10144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10112 screenA387000Boundary10144 screenA387000Rows10112_10144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10112 screenA387000Rows10112_10144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10144_10176 : List CellEndpoint := [
  ⟨3641838,3917140⟩,
  ⟨3641786,3917093⟩,
  ⟨3641735,3917045⟩,
  ⟨3641683,3916998⟩,
  ⟨3641632,3916950⟩,
  ⟨3641580,3916903⟩,
  ⟨3641529,3916855⟩,
  ⟨3641477,3916808⟩,
  ⟨3641425,3916760⟩,
  ⟨3641374,3916713⟩,
  ⟨3641322,3916665⟩,
  ⟨3641271,3916618⟩,
  ⟨3641219,3916570⟩,
  ⟨3641168,3916523⟩,
  ⟨3641116,3916475⟩,
  ⟨3641065,3916428⟩,
  ⟨3641013,3916380⟩,
  ⟨3640962,3916333⟩,
  ⟨3640910,3916285⟩,
  ⟨3640859,3916238⟩,
  ⟨3640807,3916190⟩,
  ⟨3640756,3916143⟩,
  ⟨3640704,3916095⟩,
  ⟨3640653,3916048⟩,
  ⟨3640601,3916000⟩,
  ⟨3640550,3915953⟩,
  ⟨3640498,3915906⟩,
  ⟨3640447,3915858⟩,
  ⟨3640395,3915811⟩,
  ⟨3640344,3915763⟩,
  ⟨3640293,3915716⟩,
  ⟨3640241,3915668⟩
]

theorem screenA387000Block10144_10176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10144 screenA387000Boundary10176 screenA387000Rows10144_10176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10144 screenA387000Rows10144_10176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10176_10208 : List CellEndpoint := [
  ⟨3640190,3915621⟩,
  ⟨3640138,3915574⟩,
  ⟨3640087,3915526⟩,
  ⟨3640035,3915479⟩,
  ⟨3639984,3915431⟩,
  ⟨3639933,3915384⟩,
  ⟨3639881,3915337⟩,
  ⟨3639830,3915289⟩,
  ⟨3639778,3915242⟩,
  ⟨3639727,3915194⟩,
  ⟨3639676,3915147⟩,
  ⟨3639624,3915100⟩,
  ⟨3639573,3915052⟩,
  ⟨3639521,3915005⟩,
  ⟨3639470,3914958⟩,
  ⟨3639419,3914910⟩,
  ⟨3639367,3914863⟩,
  ⟨3639316,3914816⟩,
  ⟨3639265,3914768⟩,
  ⟨3639213,3914721⟩,
  ⟨3639162,3914674⟩,
  ⟨3639110,3914626⟩,
  ⟨3639059,3914579⟩,
  ⟨3639008,3914532⟩,
  ⟨3638956,3914484⟩,
  ⟨3638905,3914437⟩,
  ⟨3638854,3914390⟩,
  ⟨3638802,3914342⟩,
  ⟨3638751,3914295⟩,
  ⟨3638700,3914248⟩,
  ⟨3638648,3914200⟩,
  ⟨3638597,3914153⟩
]

theorem screenA387000Block10176_10208 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10176 screenA387000Boundary10208 screenA387000Rows10176_10208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10176 screenA387000Rows10176_10208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows10208_10240 : List CellEndpoint := [
  ⟨3638546,3914106⟩,
  ⟨3638495,3914059⟩,
  ⟨3638443,3914011⟩,
  ⟨3638392,3913964⟩,
  ⟨3638341,3913917⟩,
  ⟨3638289,3913869⟩,
  ⟨3638238,3913822⟩,
  ⟨3638187,3913775⟩,
  ⟨3638135,3913728⟩,
  ⟨3638084,3913680⟩,
  ⟨3638033,3913633⟩,
  ⟨3637982,3913586⟩,
  ⟨3637930,3913539⟩,
  ⟨3637879,3913492⟩,
  ⟨3637828,3913444⟩,
  ⟨3637777,3913397⟩,
  ⟨3637725,3913350⟩,
  ⟨3637674,3913303⟩,
  ⟨3637623,3913255⟩,
  ⟨3637572,3913208⟩,
  ⟨3637520,3913161⟩,
  ⟨3637469,3913114⟩,
  ⟨3637418,3913067⟩,
  ⟨3637367,3913019⟩,
  ⟨3637316,3912972⟩,
  ⟨3637264,3912925⟩,
  ⟨3637213,3912878⟩,
  ⟨3637162,3912831⟩,
  ⟨3637111,3912784⟩,
  ⟨3637059,3912736⟩,
  ⟨3637008,3912689⟩,
  ⟨3636957,3912642⟩
]

theorem screenA387000Block10208_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10208 screenA387000Boundary10240 screenA387000Rows10208_10240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 10208 screenA387000Rows10208_10240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows09728_09792 : List CellEndpoint := screenA387000Rows09728_09760++screenA387000Rows09760_09792
theorem screenA387000Block09728_09792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09728 screenA387000Boundary09792 screenA387000Rows09728_09792 :=
  screenA387000Block09728_09760.append screenA387000Block09760_09792

def screenA387000Rows09792_09856 : List CellEndpoint := screenA387000Rows09792_09824++screenA387000Rows09824_09856
theorem screenA387000Block09792_09856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09792 screenA387000Boundary09856 screenA387000Rows09792_09856 :=
  screenA387000Block09792_09824.append screenA387000Block09824_09856

def screenA387000Rows09728_09856 : List CellEndpoint := screenA387000Rows09728_09792++screenA387000Rows09792_09856
theorem screenA387000Block09728_09856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09728 screenA387000Boundary09856 screenA387000Rows09728_09856 :=
  screenA387000Block09728_09792.append screenA387000Block09792_09856

def screenA387000Rows09856_09920 : List CellEndpoint := screenA387000Rows09856_09888++screenA387000Rows09888_09920
theorem screenA387000Block09856_09920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09856 screenA387000Boundary09920 screenA387000Rows09856_09920 :=
  screenA387000Block09856_09888.append screenA387000Block09888_09920

def screenA387000Rows09920_09984 : List CellEndpoint := screenA387000Rows09920_09952++screenA387000Rows09952_09984
theorem screenA387000Block09920_09984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09920 screenA387000Boundary09984 screenA387000Rows09920_09984 :=
  screenA387000Block09920_09952.append screenA387000Block09952_09984

def screenA387000Rows09856_09984 : List CellEndpoint := screenA387000Rows09856_09920++screenA387000Rows09920_09984
theorem screenA387000Block09856_09984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09856 screenA387000Boundary09984 screenA387000Rows09856_09984 :=
  screenA387000Block09856_09920.append screenA387000Block09920_09984

def screenA387000Rows09728_09984 : List CellEndpoint := screenA387000Rows09728_09856++screenA387000Rows09856_09984
theorem screenA387000Block09728_09984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09728 screenA387000Boundary09984 screenA387000Rows09728_09984 :=
  screenA387000Block09728_09856.append screenA387000Block09856_09984

def screenA387000Rows09984_10048 : List CellEndpoint := screenA387000Rows09984_10016++screenA387000Rows10016_10048
theorem screenA387000Block09984_10048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09984 screenA387000Boundary10048 screenA387000Rows09984_10048 :=
  screenA387000Block09984_10016.append screenA387000Block10016_10048

def screenA387000Rows10048_10112 : List CellEndpoint := screenA387000Rows10048_10080++screenA387000Rows10080_10112
theorem screenA387000Block10048_10112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10048 screenA387000Boundary10112 screenA387000Rows10048_10112 :=
  screenA387000Block10048_10080.append screenA387000Block10080_10112

def screenA387000Rows09984_10112 : List CellEndpoint := screenA387000Rows09984_10048++screenA387000Rows10048_10112
theorem screenA387000Block09984_10112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09984 screenA387000Boundary10112 screenA387000Rows09984_10112 :=
  screenA387000Block09984_10048.append screenA387000Block10048_10112

def screenA387000Rows10112_10176 : List CellEndpoint := screenA387000Rows10112_10144++screenA387000Rows10144_10176
theorem screenA387000Block10112_10176 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10112 screenA387000Boundary10176 screenA387000Rows10112_10176 :=
  screenA387000Block10112_10144.append screenA387000Block10144_10176

def screenA387000Rows10176_10240 : List CellEndpoint := screenA387000Rows10176_10208++screenA387000Rows10208_10240
theorem screenA387000Block10176_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10176 screenA387000Boundary10240 screenA387000Rows10176_10240 :=
  screenA387000Block10176_10208.append screenA387000Block10208_10240

def screenA387000Rows10112_10240 : List CellEndpoint := screenA387000Rows10112_10176++screenA387000Rows10176_10240
theorem screenA387000Block10112_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary10112 screenA387000Boundary10240 screenA387000Rows10112_10240 :=
  screenA387000Block10112_10176.append screenA387000Block10176_10240

def screenA387000Rows09984_10240 : List CellEndpoint := screenA387000Rows09984_10112++screenA387000Rows10112_10240
theorem screenA387000Block09984_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09984 screenA387000Boundary10240 screenA387000Rows09984_10240 :=
  screenA387000Block09984_10112.append screenA387000Block10112_10240

def screenA387000Rows09728_10240 : List CellEndpoint := screenA387000Rows09728_09984++screenA387000Rows09984_10240
theorem screenA387000Block09728_10240 : GridCertificateBlock screenA387000Parameters screenA387000Boundary09728 screenA387000Boundary10240 screenA387000Rows09728_10240 :=
  screenA387000Block09728_09984.append screenA387000Block09984_10240

end V8.RealModel.ScreenGrid
