import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows02560_02592 : List CellEndpoint := [
  ⟨4003207,4255983⟩,
  ⟨4003022,4255809⟩,
  ⟨4002838,4255634⟩,
  ⟨4002653,4255459⟩,
  ⟨4002469,4255285⟩,
  ⟨4002284,4255110⟩,
  ⟨4002100,4254936⟩,
  ⟨4001916,4254762⟩,
  ⟨4001732,4254587⟩,
  ⟨4001548,4254413⟩,
  ⟨4001363,4254239⟩,
  ⟨4001179,4254065⟩,
  ⟨4000996,4253891⟩,
  ⟨4000812,4253717⟩,
  ⟨4000628,4253543⟩,
  ⟨4000444,4253369⟩,
  ⟨4000260,4253195⟩,
  ⟨4000077,4253021⟩,
  ⟨3999893,4252848⟩,
  ⟨3999710,4252674⟩,
  ⟨3999526,4252500⟩,
  ⟨3999343,4252327⟩,
  ⟨3999160,4252153⟩,
  ⟨3998976,4251980⟩,
  ⟨3998793,4251807⟩,
  ⟨3998610,4251633⟩,
  ⟨3998427,4251460⟩,
  ⟨3998244,4251287⟩,
  ⟨3998061,4251114⟩,
  ⟨3997878,4250941⟩,
  ⟨3997695,4250768⟩,
  ⟨3997513,4250595⟩
]

theorem screenA114500Block02560_02592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02560 screenA114500Boundary02592 screenA114500Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2560 screenA114500Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02592_02624 : List CellEndpoint := [
  ⟨3997330,4250422⟩,
  ⟨3997147,4250249⟩,
  ⟨3996965,4250077⟩,
  ⟨3996782,4249904⟩,
  ⟨3996600,4249731⟩,
  ⟨3996418,4249559⟩,
  ⟨3996235,4249386⟩,
  ⟨3996053,4249214⟩,
  ⟨3995871,4249042⟩,
  ⟨3995689,4248869⟩,
  ⟨3995507,4248697⟩,
  ⟨3995325,4248525⟩,
  ⟨3995143,4248353⟩,
  ⟨3994961,4248181⟩,
  ⟨3994779,4248009⟩,
  ⟨3994597,4247837⟩,
  ⟨3994416,4247665⟩,
  ⟨3994234,4247493⟩,
  ⟨3994053,4247321⟩,
  ⟨3993871,4247149⟩,
  ⟨3993690,4246978⟩,
  ⟨3993508,4246806⟩,
  ⟨3993327,4246635⟩,
  ⟨3993146,4246463⟩,
  ⟨3992965,4246292⟩,
  ⟨3992784,4246120⟩,
  ⟨3992602,4245949⟩,
  ⟨3992421,4245778⟩,
  ⟨3992241,4245607⟩,
  ⟨3992060,4245436⟩,
  ⟨3991879,4245265⟩,
  ⟨3991698,4245094⟩
]

theorem screenA114500Block02592_02624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02592 screenA114500Boundary02624 screenA114500Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2592 screenA114500Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02624_02656 : List CellEndpoint := [
  ⟨3991517,4244923⟩,
  ⟨3991337,4244752⟩,
  ⟨3991156,4244581⟩,
  ⟨3990976,4244410⟩,
  ⟨3990795,4244239⟩,
  ⟨3990615,4244069⟩,
  ⟨3990435,4243898⟩,
  ⟨3990254,4243728⟩,
  ⟨3990074,4243557⟩,
  ⟨3989894,4243387⟩,
  ⟨3989714,4243216⟩,
  ⟨3989534,4243046⟩,
  ⟨3989354,4242876⟩,
  ⟨3989174,4242706⟩,
  ⟨3988994,4242536⟩,
  ⟨3988815,4242366⟩,
  ⟨3988635,4242196⟩,
  ⟨3988455,4242026⟩,
  ⟨3988276,4241856⟩,
  ⟨3988096,4241686⟩,
  ⟨3987917,4241516⟩,
  ⟨3987737,4241346⟩,
  ⟨3987558,4241177⟩,
  ⟨3987379,4241007⟩,
  ⟨3987199,4240838⟩,
  ⟨3987020,4240668⟩,
  ⟨3986841,4240499⟩,
  ⟨3986662,4240329⟩,
  ⟨3986483,4240160⟩,
  ⟨3986304,4239991⟩,
  ⟨3986125,4239822⟩,
  ⟨3985946,4239653⟩
]

theorem screenA114500Block02624_02656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02624 screenA114500Boundary02656 screenA114500Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2624 screenA114500Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02656_02688 : List CellEndpoint := [
  ⟨3985768,4239483⟩,
  ⟨3985589,4239314⟩,
  ⟨3985410,4239145⟩,
  ⟨3985232,4238977⟩,
  ⟨3985053,4238808⟩,
  ⟨3984875,4238639⟩,
  ⟨3984697,4238470⟩,
  ⟨3984518,4238301⟩,
  ⟨3984340,4238133⟩,
  ⟨3984162,4237964⟩,
  ⟨3983984,4237796⟩,
  ⟨3983806,4237627⟩,
  ⟨3983628,4237459⟩,
  ⟨3983450,4237291⟩,
  ⟨3983272,4237122⟩,
  ⟨3983094,4236954⟩,
  ⟨3982916,4236786⟩,
  ⟨3982738,4236618⟩,
  ⟨3982561,4236450⟩,
  ⟨3982383,4236282⟩,
  ⟨3982206,4236114⟩,
  ⟨3982028,4235946⟩,
  ⟨3981851,4235778⟩,
  ⟨3981673,4235610⟩,
  ⟨3981496,4235443⟩,
  ⟨3981319,4235275⟩,
  ⟨3981141,4235107⟩,
  ⟨3980964,4234940⟩,
  ⟨3980787,4234772⟩,
  ⟨3980610,4234605⟩,
  ⟨3980433,4234438⟩,
  ⟨3980256,4234270⟩
]

theorem screenA114500Block02656_02688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02656 screenA114500Boundary02688 screenA114500Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2656 screenA114500Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02688_02720 : List CellEndpoint := [
  ⟨3980080,4234103⟩,
  ⟨3979903,4233936⟩,
  ⟨3979726,4233769⟩,
  ⟨3979549,4233602⟩,
  ⟨3979373,4233435⟩,
  ⟨3979196,4233268⟩,
  ⟨3979020,4233101⟩,
  ⟨3978843,4232934⟩,
  ⟨3978667,4232767⟩,
  ⟨3978491,4232600⟩,
  ⟨3978314,4232434⟩,
  ⟨3978138,4232267⟩,
  ⟨3977962,4232100⟩,
  ⟨3977786,4231934⟩,
  ⟨3977610,4231767⟩,
  ⟨3977434,4231601⟩,
  ⟨3977258,4231435⟩,
  ⟨3977082,4231268⟩,
  ⟨3976906,4231102⟩,
  ⟨3976731,4230936⟩,
  ⟨3976555,4230770⟩,
  ⟨3976379,4230604⟩,
  ⟨3976204,4230438⟩,
  ⟨3976028,4230272⟩,
  ⟨3975853,4230106⟩,
  ⟨3975678,4229940⟩,
  ⟨3975502,4229774⟩,
  ⟨3975327,4229608⟩,
  ⟨3975152,4229443⟩,
  ⟨3974977,4229277⟩,
  ⟨3974801,4229111⟩,
  ⟨3974626,4228946⟩
]

theorem screenA114500Block02688_02720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02688 screenA114500Boundary02720 screenA114500Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2688 screenA114500Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02720_02752 : List CellEndpoint := [
  ⟨3974451,4228780⟩,
  ⟨3974276,4228615⟩,
  ⟨3974102,4228449⟩,
  ⟨3973927,4228284⟩,
  ⟨3973752,4228119⟩,
  ⟨3973577,4227954⟩,
  ⟨3973403,4227789⟩,
  ⟨3973228,4227623⟩,
  ⟨3973054,4227458⟩,
  ⟨3972879,4227293⟩,
  ⟨3972705,4227129⟩,
  ⟨3972530,4226964⟩,
  ⟨3972356,4226799⟩,
  ⟨3972182,4226634⟩,
  ⟨3972008,4226469⟩,
  ⟨3971834,4226305⟩,
  ⟨3971659,4226140⟩,
  ⟨3971485,4225976⟩,
  ⟨3971311,4225811⟩,
  ⟨3971138,4225647⟩,
  ⟨3970964,4225482⟩,
  ⟨3970790,4225318⟩,
  ⟨3970616,4225154⟩,
  ⟨3970443,4224989⟩,
  ⟨3970269,4224825⟩,
  ⟨3970095,4224661⟩,
  ⟨3969922,4224497⟩,
  ⟨3969748,4224333⟩,
  ⟨3969575,4224169⟩,
  ⟨3969402,4224005⟩,
  ⟨3969228,4223841⟩,
  ⟨3969055,4223677⟩
]

theorem screenA114500Block02720_02752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02720 screenA114500Boundary02752 screenA114500Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2720 screenA114500Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02752_02784 : List CellEndpoint := [
  ⟨3968882,4223514⟩,
  ⟨3968709,4223350⟩,
  ⟨3968536,4223186⟩,
  ⟨3968363,4223023⟩,
  ⟨3968190,4222859⟩,
  ⟨3968017,4222696⟩,
  ⟨3967844,4222532⟩,
  ⟨3967671,4222369⟩,
  ⟨3967499,4222206⟩,
  ⟨3967326,4222042⟩,
  ⟨3967153,4221879⟩,
  ⟨3966981,4221716⟩,
  ⟨3966808,4221553⟩,
  ⟨3966636,4221390⟩,
  ⟨3966464,4221227⟩,
  ⟨3966291,4221064⟩,
  ⟨3966119,4220901⟩,
  ⟨3965947,4220738⟩,
  ⟨3965775,4220576⟩,
  ⟨3965602,4220413⟩,
  ⟨3965430,4220250⟩,
  ⟨3965258,4220088⟩,
  ⟨3965086,4219925⟩,
  ⟨3964915,4219762⟩,
  ⟨3964743,4219600⟩,
  ⟨3964571,4219438⟩,
  ⟨3964399,4219275⟩,
  ⟨3964228,4219113⟩,
  ⟨3964056,4218951⟩,
  ⟨3963884,4218788⟩,
  ⟨3963713,4218626⟩,
  ⟨3963541,4218464⟩
]

theorem screenA114500Block02752_02784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02752 screenA114500Boundary02784 screenA114500Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2752 screenA114500Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02784_02816 : List CellEndpoint := [
  ⟨3963370,4218302⟩,
  ⟨3963199,4218140⟩,
  ⟨3963027,4217978⟩,
  ⟨3962856,4217816⟩,
  ⟨3962685,4217655⟩,
  ⟨3962514,4217493⟩,
  ⟨3962343,4217331⟩,
  ⟨3962172,4217169⟩,
  ⟨3962001,4217008⟩,
  ⟨3961830,4216846⟩,
  ⟨3961659,4216685⟩,
  ⟨3961488,4216523⟩,
  ⟨3961318,4216362⟩,
  ⟨3961147,4216200⟩,
  ⟨3960976,4216039⟩,
  ⟨3960806,4215878⟩,
  ⟨3960635,4215717⟩,
  ⟨3960465,4215556⟩,
  ⟨3960294,4215394⟩,
  ⟨3960124,4215233⟩,
  ⟨3959954,4215072⟩,
  ⟨3959783,4214911⟩,
  ⟨3959613,4214751⟩,
  ⟨3959443,4214590⟩,
  ⟨3959273,4214429⟩,
  ⟨3959103,4214268⟩,
  ⟨3958933,4214107⟩,
  ⟨3958763,4213947⟩,
  ⟨3958593,4213786⟩,
  ⟨3958423,4213626⟩,
  ⟨3958254,4213465⟩,
  ⟨3958084,4213305⟩
]

theorem screenA114500Block02784_02816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02784 screenA114500Boundary02816 screenA114500Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2784 screenA114500Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02816_02848 : List CellEndpoint := [
  ⟨3957914,4213144⟩,
  ⟨3957745,4212984⟩,
  ⟨3957575,4212824⟩,
  ⟨3957406,4212664⟩,
  ⟨3957236,4212503⟩,
  ⟨3957067,4212343⟩,
  ⟨3956897,4212183⟩,
  ⟨3956728,4212023⟩,
  ⟨3956559,4211863⟩,
  ⟨3956390,4211703⟩,
  ⟨3956221,4211543⟩,
  ⟨3956052,4211384⟩,
  ⟨3955883,4211224⟩,
  ⟨3955714,4211064⟩,
  ⟨3955545,4210905⟩,
  ⟨3955376,4210745⟩,
  ⟨3955207,4210585⟩,
  ⟨3955038,4210426⟩,
  ⟨3954870,4210266⟩,
  ⟨3954701,4210107⟩,
  ⟨3954532,4209948⟩,
  ⟨3954364,4209788⟩,
  ⟨3954195,4209629⟩,
  ⟨3954027,4209470⟩,
  ⟨3953859,4209311⟩,
  ⟨3953690,4209152⟩,
  ⟨3953522,4208993⟩,
  ⟨3953354,4208834⟩,
  ⟨3953186,4208675⟩,
  ⟨3953017,4208516⟩,
  ⟨3952849,4208357⟩,
  ⟨3952681,4208198⟩
]

theorem screenA114500Block02816_02848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02816 screenA114500Boundary02848 screenA114500Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2816 screenA114500Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02848_02880 : List CellEndpoint := [
  ⟨3952513,4208039⟩,
  ⟨3952346,4207881⟩,
  ⟨3952178,4207722⟩,
  ⟨3952010,4207563⟩,
  ⟨3951842,4207405⟩,
  ⟨3951674,4207246⟩,
  ⟨3951507,4207088⟩,
  ⟨3951339,4206929⟩,
  ⟨3951172,4206771⟩,
  ⟨3951004,4206613⟩,
  ⟨3950837,4206455⟩,
  ⟨3950669,4206296⟩,
  ⟨3950502,4206138⟩,
  ⟨3950335,4205980⟩,
  ⟨3950168,4205822⟩,
  ⟨3950000,4205664⟩,
  ⟨3949833,4205506⟩,
  ⟨3949666,4205348⟩,
  ⟨3949499,4205190⟩,
  ⟨3949332,4205033⟩,
  ⟨3949165,4204875⟩,
  ⟨3948998,4204717⟩,
  ⟨3948832,4204559⟩,
  ⟨3948665,4204402⟩,
  ⟨3948498,4204244⟩,
  ⟨3948331,4204087⟩,
  ⟨3948165,4203929⟩,
  ⟨3947998,4203772⟩,
  ⟨3947832,4203615⟩,
  ⟨3947665,4203457⟩,
  ⟨3947499,4203300⟩,
  ⟨3947333,4203143⟩
]

theorem screenA114500Block02848_02880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02848 screenA114500Boundary02880 screenA114500Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2848 screenA114500Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02880_02912 : List CellEndpoint := [
  ⟨3947166,4202986⟩,
  ⟨3947000,4202829⟩,
  ⟨3946834,4202672⟩,
  ⟨3946668,4202515⟩,
  ⟨3946502,4202358⟩,
  ⟨3946336,4202201⟩,
  ⟨3946170,4202044⟩,
  ⟨3946004,4201887⟩,
  ⟨3945838,4201730⟩,
  ⟨3945672,4201573⟩,
  ⟨3945506,4201417⟩,
  ⟨3945341,4201260⟩,
  ⟨3945175,4201104⟩,
  ⟨3945009,4200947⟩,
  ⟨3944844,4200791⟩,
  ⟨3944678,4200634⟩,
  ⟨3944513,4200478⟩,
  ⟨3944347,4200322⟩,
  ⟨3944182,4200165⟩,
  ⟨3944017,4200009⟩,
  ⟨3943851,4199853⟩,
  ⟨3943686,4199697⟩,
  ⟨3943521,4199541⟩,
  ⟨3943356,4199385⟩,
  ⟨3943191,4199229⟩,
  ⟨3943026,4199073⟩,
  ⟨3942861,4198917⟩,
  ⟨3942696,4198761⟩,
  ⟨3942531,4198605⟩,
  ⟨3942366,4198449⟩,
  ⟨3942201,4198294⟩,
  ⟨3942037,4198138⟩
]

theorem screenA114500Block02880_02912 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02880 screenA114500Boundary02912 screenA114500Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2880 screenA114500Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02912_02944 : List CellEndpoint := [
  ⟨3941872,4197982⟩,
  ⟨3941707,4197827⟩,
  ⟨3941543,4197671⟩,
  ⟨3941378,4197516⟩,
  ⟨3941214,4197361⟩,
  ⟨3941049,4197205⟩,
  ⟨3940885,4197050⟩,
  ⟨3940721,4196895⟩,
  ⟨3940556,4196739⟩,
  ⟨3940392,4196584⟩,
  ⟨3940228,4196429⟩,
  ⟨3940064,4196274⟩,
  ⟨3939900,4196119⟩,
  ⟨3939736,4195964⟩,
  ⟨3939572,4195809⟩,
  ⟨3939408,4195654⟩,
  ⟨3939244,4195499⟩,
  ⟨3939080,4195345⟩,
  ⟨3938917,4195190⟩,
  ⟨3938753,4195035⟩,
  ⟨3938589,4194881⟩,
  ⟨3938426,4194726⟩,
  ⟨3938262,4194571⟩,
  ⟨3938098,4194417⟩,
  ⟨3937935,4194262⟩,
  ⟨3937772,4194108⟩,
  ⟨3937608,4193954⟩,
  ⟨3937445,4193799⟩,
  ⟨3937282,4193645⟩,
  ⟨3937118,4193491⟩,
  ⟨3936955,4193337⟩,
  ⟨3936792,4193183⟩
]

theorem screenA114500Block02912_02944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02912 screenA114500Boundary02944 screenA114500Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2912 screenA114500Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02944_02976 : List CellEndpoint := [
  ⟨3936629,4193029⟩,
  ⟨3936466,4192875⟩,
  ⟨3936303,4192721⟩,
  ⟨3936140,4192567⟩,
  ⟨3935977,4192413⟩,
  ⟨3935814,4192259⟩,
  ⟨3935652,4192105⟩,
  ⟨3935489,4191951⟩,
  ⟨3935326,4191798⟩,
  ⟨3935164,4191644⟩,
  ⟨3935001,4191490⟩,
  ⟨3934838,4191337⟩,
  ⟨3934676,4191183⟩,
  ⟨3934514,4191030⟩,
  ⟨3934351,4190876⟩,
  ⟨3934189,4190723⟩,
  ⟨3934027,4190570⟩,
  ⟨3933864,4190417⟩,
  ⟨3933702,4190263⟩,
  ⟨3933540,4190110⟩,
  ⟨3933378,4189957⟩,
  ⟨3933216,4189804⟩,
  ⟨3933054,4189651⟩,
  ⟨3932892,4189498⟩,
  ⟨3932730,4189345⟩,
  ⟨3932568,4189192⟩,
  ⟨3932406,4189039⟩,
  ⟨3932245,4188886⟩,
  ⟨3932083,4188734⟩,
  ⟨3931921,4188581⟩,
  ⟨3931760,4188428⟩,
  ⟨3931598,4188276⟩
]

theorem screenA114500Block02944_02976 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02944 screenA114500Boundary02976 screenA114500Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2944 screenA114500Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02976_03008 : List CellEndpoint := [
  ⟨3931437,4188123⟩,
  ⟨3931275,4187970⟩,
  ⟨3931114,4187818⟩,
  ⟨3930952,4187666⟩,
  ⟨3930791,4187513⟩,
  ⟨3930630,4187361⟩,
  ⟨3930469,4187208⟩,
  ⟨3930307,4187056⟩,
  ⟨3930146,4186904⟩,
  ⟨3929985,4186752⟩,
  ⟨3929824,4186600⟩,
  ⟨3929663,4186448⟩,
  ⟨3929502,4186296⟩,
  ⟨3929341,4186144⟩,
  ⟨3929181,4185992⟩,
  ⟨3929020,4185840⟩,
  ⟨3928859,4185688⟩,
  ⟨3928698,4185536⟩,
  ⟨3928538,4185384⟩,
  ⟨3928377,4185233⟩,
  ⟨3928216,4185081⟩,
  ⟨3928056,4184929⟩,
  ⟨3927896,4184778⟩,
  ⟨3927735,4184626⟩,
  ⟨3927575,4184475⟩,
  ⟨3927414,4184323⟩,
  ⟨3927254,4184172⟩,
  ⟨3927094,4184021⟩,
  ⟨3926934,4183869⟩,
  ⟨3926774,4183718⟩,
  ⟨3926614,4183567⟩,
  ⟨3926454,4183416⟩
]

theorem screenA114500Block02976_03008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02976 screenA114500Boundary03008 screenA114500Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 2976 screenA114500Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03008_03040 : List CellEndpoint := [
  ⟨3926294,4183265⟩,
  ⟨3926134,4183114⟩,
  ⟨3925974,4182963⟩,
  ⟨3925814,4182812⟩,
  ⟨3925654,4182661⟩,
  ⟨3925494,4182510⟩,
  ⟨3925335,4182359⟩,
  ⟨3925175,4182208⟩,
  ⟨3925015,4182057⟩,
  ⟨3924856,4181907⟩,
  ⟨3924696,4181756⟩,
  ⟨3924537,4181605⟩,
  ⟨3924378,4181455⟩,
  ⟨3924218,4181304⟩,
  ⟨3924059,4181154⟩,
  ⟨3923900,4181003⟩,
  ⟨3923740,4180853⟩,
  ⟨3923581,4180703⟩,
  ⟨3923422,4180552⟩,
  ⟨3923263,4180402⟩,
  ⟨3923104,4180252⟩,
  ⟨3922945,4180102⟩,
  ⟨3922786,4179952⟩,
  ⟨3922627,4179802⟩,
  ⟨3922468,4179652⟩,
  ⟨3922309,4179502⟩,
  ⟨3922151,4179352⟩,
  ⟨3921992,4179202⟩,
  ⟨3921833,4179052⟩,
  ⟨3921675,4178902⟩,
  ⟨3921516,4178752⟩,
  ⟨3921358,4178603⟩
]

theorem screenA114500Block03008_03040 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03008 screenA114500Boundary03040 screenA114500Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3008 screenA114500Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows03040_03072 : List CellEndpoint := [
  ⟨3921199,4178453⟩,
  ⟨3921041,4178303⟩,
  ⟨3920882,4178154⟩,
  ⟨3920724,4178004⟩,
  ⟨3920566,4177855⟩,
  ⟨3920407,4177705⟩,
  ⟨3920249,4177556⟩,
  ⟨3920091,4177406⟩,
  ⟨3919933,4177257⟩,
  ⟨3919775,4177108⟩,
  ⟨3919617,4176958⟩,
  ⟨3919459,4176809⟩,
  ⟨3919301,4176660⟩,
  ⟨3919143,4176511⟩,
  ⟨3918985,4176362⟩,
  ⟨3918827,4176213⟩,
  ⟨3918670,4176064⟩,
  ⟨3918512,4175915⟩,
  ⟨3918354,4175766⟩,
  ⟨3918197,4175617⟩,
  ⟨3918039,4175469⟩,
  ⟨3917882,4175320⟩,
  ⟨3917724,4175171⟩,
  ⟨3917567,4175022⟩,
  ⟨3917409,4174874⟩,
  ⟨3917252,4174725⟩,
  ⟨3917095,4174577⟩,
  ⟨3916937,4174428⟩,
  ⟨3916780,4174280⟩,
  ⟨3916623,4174131⟩,
  ⟨3916466,4173983⟩,
  ⟨3916309,4173835⟩
]

theorem screenA114500Block03040_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03040 screenA114500Boundary03072 screenA114500Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 3040 screenA114500Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows02560_02624 : List CellEndpoint := screenA114500Rows02560_02592++screenA114500Rows02592_02624
theorem screenA114500Block02560_02624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02560 screenA114500Boundary02624 screenA114500Rows02560_02624 :=
  screenA114500Block02560_02592.append screenA114500Block02592_02624

def screenA114500Rows02624_02688 : List CellEndpoint := screenA114500Rows02624_02656++screenA114500Rows02656_02688
theorem screenA114500Block02624_02688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02624 screenA114500Boundary02688 screenA114500Rows02624_02688 :=
  screenA114500Block02624_02656.append screenA114500Block02656_02688

def screenA114500Rows02560_02688 : List CellEndpoint := screenA114500Rows02560_02624++screenA114500Rows02624_02688
theorem screenA114500Block02560_02688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02560 screenA114500Boundary02688 screenA114500Rows02560_02688 :=
  screenA114500Block02560_02624.append screenA114500Block02624_02688

def screenA114500Rows02688_02752 : List CellEndpoint := screenA114500Rows02688_02720++screenA114500Rows02720_02752
theorem screenA114500Block02688_02752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02688 screenA114500Boundary02752 screenA114500Rows02688_02752 :=
  screenA114500Block02688_02720.append screenA114500Block02720_02752

def screenA114500Rows02752_02816 : List CellEndpoint := screenA114500Rows02752_02784++screenA114500Rows02784_02816
theorem screenA114500Block02752_02816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02752 screenA114500Boundary02816 screenA114500Rows02752_02816 :=
  screenA114500Block02752_02784.append screenA114500Block02784_02816

def screenA114500Rows02688_02816 : List CellEndpoint := screenA114500Rows02688_02752++screenA114500Rows02752_02816
theorem screenA114500Block02688_02816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02688 screenA114500Boundary02816 screenA114500Rows02688_02816 :=
  screenA114500Block02688_02752.append screenA114500Block02752_02816

def screenA114500Rows02560_02816 : List CellEndpoint := screenA114500Rows02560_02688++screenA114500Rows02688_02816
theorem screenA114500Block02560_02816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02560 screenA114500Boundary02816 screenA114500Rows02560_02816 :=
  screenA114500Block02560_02688.append screenA114500Block02688_02816

def screenA114500Rows02816_02880 : List CellEndpoint := screenA114500Rows02816_02848++screenA114500Rows02848_02880
theorem screenA114500Block02816_02880 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02816 screenA114500Boundary02880 screenA114500Rows02816_02880 :=
  screenA114500Block02816_02848.append screenA114500Block02848_02880

def screenA114500Rows02880_02944 : List CellEndpoint := screenA114500Rows02880_02912++screenA114500Rows02912_02944
theorem screenA114500Block02880_02944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02880 screenA114500Boundary02944 screenA114500Rows02880_02944 :=
  screenA114500Block02880_02912.append screenA114500Block02912_02944

def screenA114500Rows02816_02944 : List CellEndpoint := screenA114500Rows02816_02880++screenA114500Rows02880_02944
theorem screenA114500Block02816_02944 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02816 screenA114500Boundary02944 screenA114500Rows02816_02944 :=
  screenA114500Block02816_02880.append screenA114500Block02880_02944

def screenA114500Rows02944_03008 : List CellEndpoint := screenA114500Rows02944_02976++screenA114500Rows02976_03008
theorem screenA114500Block02944_03008 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02944 screenA114500Boundary03008 screenA114500Rows02944_03008 :=
  screenA114500Block02944_02976.append screenA114500Block02976_03008

def screenA114500Rows03008_03072 : List CellEndpoint := screenA114500Rows03008_03040++screenA114500Rows03040_03072
theorem screenA114500Block03008_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary03008 screenA114500Boundary03072 screenA114500Rows03008_03072 :=
  screenA114500Block03008_03040.append screenA114500Block03040_03072

def screenA114500Rows02944_03072 : List CellEndpoint := screenA114500Rows02944_03008++screenA114500Rows03008_03072
theorem screenA114500Block02944_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02944 screenA114500Boundary03072 screenA114500Rows02944_03072 :=
  screenA114500Block02944_03008.append screenA114500Block03008_03072

def screenA114500Rows02816_03072 : List CellEndpoint := screenA114500Rows02816_02944++screenA114500Rows02944_03072
theorem screenA114500Block02816_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02816 screenA114500Boundary03072 screenA114500Rows02816_03072 :=
  screenA114500Block02816_02944.append screenA114500Block02944_03072

def screenA114500Rows02560_03072 : List CellEndpoint := screenA114500Rows02560_02816++screenA114500Rows02816_03072
theorem screenA114500Block02560_03072 : GridCertificateBlock screenA114500Parameters screenA114500Boundary02560 screenA114500Boundary03072 screenA114500Rows02560_03072 :=
  screenA114500Block02560_02816.append screenA114500Block02816_03072

end V8.RealModel.ScreenGrid
