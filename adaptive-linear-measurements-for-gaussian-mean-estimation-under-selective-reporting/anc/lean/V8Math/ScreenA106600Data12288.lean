import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows12288_12320 : List CellEndpoint := [
  ⟨3157783,3472332⟩,
  ⟨3157733,3472288⟩,
  ⟨3157684,3472245⟩,
  ⟨3157634,3472201⟩,
  ⟨3157584,3472157⟩,
  ⟨3157535,3472114⟩,
  ⟨3157485,3472070⟩,
  ⟨3157436,3472026⟩,
  ⟨3157386,3471983⟩,
  ⟨3157337,3471939⟩,
  ⟨3157287,3471895⟩,
  ⟨3157238,3471852⟩,
  ⟨3157188,3471808⟩,
  ⟨3157139,3471764⟩,
  ⟨3157089,3471721⟩,
  ⟨3157040,3471677⟩,
  ⟨3156990,3471634⟩,
  ⟨3156941,3471590⟩,
  ⟨3156891,3471546⟩,
  ⟨3156842,3471503⟩,
  ⟨3156793,3471459⟩,
  ⟨3156743,3471415⟩,
  ⟨3156694,3471372⟩,
  ⟨3156644,3471328⟩,
  ⟨3156595,3471284⟩,
  ⟨3156545,3471241⟩,
  ⟨3156496,3471197⟩,
  ⟨3156446,3471154⟩,
  ⟨3156397,3471110⟩,
  ⟨3156347,3471066⟩,
  ⟨3156298,3471023⟩,
  ⟨3156248,3470979⟩
]

theorem screenA106600Block12288_12320 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary12320 screenA106600Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12288 screenA106600Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12320_12352 : List CellEndpoint := [
  ⟨3156199,3470936⟩,
  ⟨3156150,3470892⟩,
  ⟨3156100,3470848⟩,
  ⟨3156051,3470805⟩,
  ⟨3156001,3470761⟩,
  ⟨3155952,3470718⟩,
  ⟨3155902,3470674⟩,
  ⟨3155853,3470631⟩,
  ⟨3155803,3470587⟩,
  ⟨3155754,3470543⟩,
  ⟨3155705,3470500⟩,
  ⟨3155655,3470456⟩,
  ⟨3155606,3470413⟩,
  ⟨3155556,3470369⟩,
  ⟨3155507,3470326⟩,
  ⟨3155458,3470282⟩,
  ⟨3155408,3470239⟩,
  ⟨3155359,3470195⟩,
  ⟨3155309,3470151⟩,
  ⟨3155260,3470108⟩,
  ⟨3155211,3470064⟩,
  ⟨3155161,3470021⟩,
  ⟨3155112,3469977⟩,
  ⟨3155063,3469934⟩,
  ⟨3155013,3469890⟩,
  ⟨3154964,3469847⟩,
  ⟨3154914,3469803⟩,
  ⟨3154865,3469760⟩,
  ⟨3154816,3469716⟩,
  ⟨3154766,3469673⟩,
  ⟨3154717,3469629⟩,
  ⟨3154668,3469586⟩
]

theorem screenA106600Block12320_12352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12320 screenA106600Boundary12352 screenA106600Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12320 screenA106600Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12352_12384 : List CellEndpoint := [
  ⟨3154618,3469542⟩,
  ⟨3154569,3469499⟩,
  ⟨3154520,3469455⟩,
  ⟨3154470,3469412⟩,
  ⟨3154421,3469368⟩,
  ⟨3154372,3469325⟩,
  ⟨3154322,3469281⟩,
  ⟨3154273,3469238⟩,
  ⟨3154224,3469194⟩,
  ⟨3154174,3469151⟩,
  ⟨3154125,3469107⟩,
  ⟨3154076,3469064⟩,
  ⟨3154026,3469021⟩,
  ⟨3153977,3468977⟩,
  ⟨3153928,3468934⟩,
  ⟨3153878,3468890⟩,
  ⟨3153829,3468847⟩,
  ⟨3153780,3468803⟩,
  ⟨3153731,3468760⟩,
  ⟨3153681,3468716⟩,
  ⟨3153632,3468673⟩,
  ⟨3153583,3468630⟩,
  ⟨3153533,3468586⟩,
  ⟨3153484,3468543⟩,
  ⟨3153435,3468499⟩,
  ⟨3153386,3468456⟩,
  ⟨3153336,3468412⟩,
  ⟨3153287,3468369⟩,
  ⟨3153238,3468326⟩,
  ⟨3153189,3468282⟩,
  ⟨3153139,3468239⟩,
  ⟨3153090,3468195⟩
]

theorem screenA106600Block12352_12384 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12352 screenA106600Boundary12384 screenA106600Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12352 screenA106600Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12384_12416 : List CellEndpoint := [
  ⟨3153041,3468152⟩,
  ⟨3152992,3468109⟩,
  ⟨3152942,3468065⟩,
  ⟨3152893,3468022⟩,
  ⟨3152844,3467978⟩,
  ⟨3152795,3467935⟩,
  ⟨3152745,3467892⟩,
  ⟨3152696,3467848⟩,
  ⟨3152647,3467805⟩,
  ⟨3152598,3467762⟩,
  ⟨3152548,3467718⟩,
  ⟨3152499,3467675⟩,
  ⟨3152450,3467631⟩,
  ⟨3152401,3467588⟩,
  ⟨3152352,3467545⟩,
  ⟨3152302,3467501⟩,
  ⟨3152253,3467458⟩,
  ⟨3152204,3467415⟩,
  ⟨3152155,3467371⟩,
  ⟨3152106,3467328⟩,
  ⟨3152056,3467285⟩,
  ⟨3152007,3467241⟩,
  ⟨3151958,3467198⟩,
  ⟨3151909,3467155⟩,
  ⟨3151860,3467111⟩,
  ⟨3151810,3467068⟩,
  ⟨3151761,3467025⟩,
  ⟨3151712,3466981⟩,
  ⟨3151663,3466938⟩,
  ⟨3151614,3466895⟩,
  ⟨3151565,3466851⟩,
  ⟨3151515,3466808⟩
]

theorem screenA106600Block12384_12416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12384 screenA106600Boundary12416 screenA106600Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12384 screenA106600Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12416_12448 : List CellEndpoint := [
  ⟨3151466,3466765⟩,
  ⟨3151417,3466722⟩,
  ⟨3151368,3466678⟩,
  ⟨3151319,3466635⟩,
  ⟨3151270,3466592⟩,
  ⟨3151220,3466548⟩,
  ⟨3151171,3466505⟩,
  ⟨3151122,3466462⟩,
  ⟨3151073,3466418⟩,
  ⟨3151024,3466375⟩,
  ⟨3150975,3466332⟩,
  ⟨3150926,3466289⟩,
  ⟨3150876,3466245⟩,
  ⟨3150827,3466202⟩,
  ⟨3150778,3466159⟩,
  ⟨3150729,3466116⟩,
  ⟨3150680,3466072⟩,
  ⟨3150631,3466029⟩,
  ⟨3150582,3465986⟩,
  ⟨3150533,3465943⟩,
  ⟨3150484,3465899⟩,
  ⟨3150434,3465856⟩,
  ⟨3150385,3465813⟩,
  ⟨3150336,3465770⟩,
  ⟨3150287,3465726⟩,
  ⟨3150238,3465683⟩,
  ⟨3150189,3465640⟩,
  ⟨3150140,3465597⟩,
  ⟨3150091,3465554⟩,
  ⟨3150042,3465510⟩,
  ⟨3149993,3465467⟩,
  ⟨3149944,3465424⟩
]

theorem screenA106600Block12416_12448 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12416 screenA106600Boundary12448 screenA106600Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12416 screenA106600Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12448_12480 : List CellEndpoint := [
  ⟨3149894,3465381⟩,
  ⟨3149845,3465338⟩,
  ⟨3149796,3465294⟩,
  ⟨3149747,3465251⟩,
  ⟨3149698,3465208⟩,
  ⟨3149649,3465165⟩,
  ⟨3149600,3465122⟩,
  ⟨3149551,3465078⟩,
  ⟨3149502,3465035⟩,
  ⟨3149453,3464992⟩,
  ⟨3149404,3464949⟩,
  ⟨3149355,3464906⟩,
  ⟨3149306,3464862⟩,
  ⟨3149257,3464819⟩,
  ⟨3149208,3464776⟩,
  ⟨3149159,3464733⟩,
  ⟨3149110,3464690⟩,
  ⟨3149061,3464647⟩,
  ⟨3149012,3464604⟩,
  ⟨3148963,3464560⟩,
  ⟨3148914,3464517⟩,
  ⟨3148865,3464474⟩,
  ⟨3148816,3464431⟩,
  ⟨3148767,3464388⟩,
  ⟨3148718,3464345⟩,
  ⟨3148669,3464302⟩,
  ⟨3148620,3464258⟩,
  ⟨3148571,3464215⟩,
  ⟨3148522,3464172⟩,
  ⟨3148473,3464129⟩,
  ⟨3148424,3464086⟩,
  ⟨3148375,3464043⟩
]

theorem screenA106600Block12448_12480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12448 screenA106600Boundary12480 screenA106600Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12448 screenA106600Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12480_12512 : List CellEndpoint := [
  ⟨3148326,3464000⟩,
  ⟨3148277,3463957⟩,
  ⟨3148228,3463913⟩,
  ⟨3148179,3463870⟩,
  ⟨3148130,3463827⟩,
  ⟨3148081,3463784⟩,
  ⟨3148032,3463741⟩,
  ⟨3147983,3463698⟩,
  ⟨3147934,3463655⟩,
  ⟨3147885,3463612⟩,
  ⟨3147836,3463569⟩,
  ⟨3147787,3463526⟩,
  ⟨3147738,3463483⟩,
  ⟨3147689,3463440⟩,
  ⟨3147640,3463396⟩,
  ⟨3147592,3463353⟩,
  ⟨3147543,3463310⟩,
  ⟨3147494,3463267⟩,
  ⟨3147445,3463224⟩,
  ⟨3147396,3463181⟩,
  ⟨3147347,3463138⟩,
  ⟨3147298,3463095⟩,
  ⟨3147249,3463052⟩,
  ⟨3147200,3463009⟩,
  ⟨3147151,3462966⟩,
  ⟨3147102,3462923⟩,
  ⟨3147053,3462880⟩,
  ⟨3147005,3462837⟩,
  ⟨3146956,3462794⟩,
  ⟨3146907,3462751⟩,
  ⟨3146858,3462708⟩,
  ⟨3146809,3462665⟩
]

theorem screenA106600Block12480_12512 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12480 screenA106600Boundary12512 screenA106600Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12480 screenA106600Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12512_12544 : List CellEndpoint := [
  ⟨3146760,3462622⟩,
  ⟨3146711,3462579⟩,
  ⟨3146662,3462536⟩,
  ⟨3146613,3462493⟩,
  ⟨3146565,3462450⟩,
  ⟨3146516,3462407⟩,
  ⟨3146467,3462364⟩,
  ⟨3146418,3462321⟩,
  ⟨3146369,3462278⟩,
  ⟨3146320,3462235⟩,
  ⟨3146271,3462192⟩,
  ⟨3146223,3462149⟩,
  ⟨3146174,3462106⟩,
  ⟨3146125,3462063⟩,
  ⟨3146076,3462020⟩,
  ⟨3146027,3461977⟩,
  ⟨3145978,3461934⟩,
  ⟨3145929,3461891⟩,
  ⟨3145881,3461848⟩,
  ⟨3145832,3461805⟩,
  ⟨3145783,3461762⟩,
  ⟨3145734,3461719⟩,
  ⟨3145685,3461676⟩,
  ⟨3145636,3461633⟩,
  ⟨3145588,3461590⟩,
  ⟨3145539,3461547⟩,
  ⟨3145490,3461504⟩,
  ⟨3145441,3461461⟩,
  ⟨3145392,3461418⟩,
  ⟨3145344,3461376⟩,
  ⟨3145295,3461333⟩,
  ⟨3145246,3461290⟩
]

theorem screenA106600Block12512_12544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12512 screenA106600Boundary12544 screenA106600Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12512 screenA106600Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12544_12576 : List CellEndpoint := [
  ⟨3145197,3461247⟩,
  ⟨3145148,3461204⟩,
  ⟨3145100,3461161⟩,
  ⟨3145051,3461118⟩,
  ⟨3145002,3461075⟩,
  ⟨3144953,3461032⟩,
  ⟨3144904,3460989⟩,
  ⟨3144856,3460946⟩,
  ⟨3144807,3460904⟩,
  ⟨3144758,3460861⟩,
  ⟨3144709,3460818⟩,
  ⟨3144661,3460775⟩,
  ⟨3144612,3460732⟩,
  ⟨3144563,3460689⟩,
  ⟨3144514,3460646⟩,
  ⟨3144466,3460603⟩,
  ⟨3144417,3460560⟩,
  ⟨3144368,3460518⟩,
  ⟨3144319,3460475⟩,
  ⟨3144271,3460432⟩,
  ⟨3144222,3460389⟩,
  ⟨3144173,3460346⟩,
  ⟨3144124,3460303⟩,
  ⟨3144076,3460260⟩,
  ⟨3144027,3460218⟩,
  ⟨3143978,3460175⟩,
  ⟨3143930,3460132⟩,
  ⟨3143881,3460089⟩,
  ⟨3143832,3460046⟩,
  ⟨3143783,3460003⟩,
  ⟨3143735,3459961⟩,
  ⟨3143686,3459918⟩
]

theorem screenA106600Block12544_12576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12544 screenA106600Boundary12576 screenA106600Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12544 screenA106600Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12576_12608 : List CellEndpoint := [
  ⟨3143637,3459875⟩,
  ⟨3143589,3459832⟩,
  ⟨3143540,3459789⟩,
  ⟨3143491,3459746⟩,
  ⟨3143443,3459704⟩,
  ⟨3143394,3459661⟩,
  ⟨3143345,3459618⟩,
  ⟨3143296,3459575⟩,
  ⟨3143248,3459532⟩,
  ⟨3143199,3459490⟩,
  ⟨3143150,3459447⟩,
  ⟨3143102,3459404⟩,
  ⟨3143053,3459361⟩,
  ⟨3143004,3459318⟩,
  ⟨3142956,3459276⟩,
  ⟨3142907,3459233⟩,
  ⟨3142859,3459190⟩,
  ⟨3142810,3459147⟩,
  ⟨3142761,3459105⟩,
  ⟨3142713,3459062⟩,
  ⟨3142664,3459019⟩,
  ⟨3142615,3458976⟩,
  ⟨3142567,3458933⟩,
  ⟨3142518,3458891⟩,
  ⟨3142469,3458848⟩,
  ⟨3142421,3458805⟩,
  ⟨3142372,3458762⟩,
  ⟨3142324,3458720⟩,
  ⟨3142275,3458677⟩,
  ⟨3142226,3458634⟩,
  ⟨3142178,3458591⟩,
  ⟨3142129,3458549⟩
]

theorem screenA106600Block12576_12608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12576 screenA106600Boundary12608 screenA106600Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12576 screenA106600Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12608_12640 : List CellEndpoint := [
  ⟨3142080,3458506⟩,
  ⟨3142032,3458463⟩,
  ⟨3141983,3458421⟩,
  ⟨3141935,3458378⟩,
  ⟨3141886,3458335⟩,
  ⟨3141837,3458292⟩,
  ⟨3141789,3458250⟩,
  ⟨3141740,3458207⟩,
  ⟨3141692,3458164⟩,
  ⟨3141643,3458122⟩,
  ⟨3141594,3458079⟩,
  ⟨3141546,3458036⟩,
  ⟨3141497,3457993⟩,
  ⟨3141449,3457951⟩,
  ⟨3141400,3457908⟩,
  ⟨3141352,3457865⟩,
  ⟨3141303,3457823⟩,
  ⟨3141254,3457780⟩,
  ⟨3141206,3457737⟩,
  ⟨3141157,3457695⟩,
  ⟨3141109,3457652⟩,
  ⟨3141060,3457609⟩,
  ⟨3141012,3457567⟩,
  ⟨3140963,3457524⟩,
  ⟨3140915,3457481⟩,
  ⟨3140866,3457439⟩,
  ⟨3140817,3457396⟩,
  ⟨3140769,3457353⟩,
  ⟨3140720,3457311⟩,
  ⟨3140672,3457268⟩,
  ⟨3140623,3457225⟩,
  ⟨3140575,3457183⟩
]

theorem screenA106600Block12608_12640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12608 screenA106600Boundary12640 screenA106600Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12608 screenA106600Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12640_12672 : List CellEndpoint := [
  ⟨3140526,3457140⟩,
  ⟨3140478,3457097⟩,
  ⟨3140429,3457055⟩,
  ⟨3140381,3457012⟩,
  ⟨3140332,3456970⟩,
  ⟨3140284,3456927⟩,
  ⟨3140235,3456884⟩,
  ⟨3140187,3456842⟩,
  ⟨3140138,3456799⟩,
  ⟨3140090,3456756⟩,
  ⟨3140041,3456714⟩,
  ⟨3139993,3456671⟩,
  ⟨3139944,3456629⟩,
  ⟨3139896,3456586⟩,
  ⟨3139847,3456543⟩,
  ⟨3139799,3456501⟩,
  ⟨3139750,3456458⟩,
  ⟨3139702,3456416⟩,
  ⟨3139653,3456373⟩,
  ⟨3139605,3456331⟩,
  ⟨3139556,3456288⟩,
  ⟨3139508,3456245⟩,
  ⟨3139459,3456203⟩,
  ⟨3139411,3456160⟩,
  ⟨3139362,3456118⟩,
  ⟨3139314,3456075⟩,
  ⟨3139266,3456032⟩,
  ⟨3139217,3455990⟩,
  ⟨3139169,3455947⟩,
  ⟨3139120,3455905⟩,
  ⟨3139072,3455862⟩,
  ⟨3139023,3455820⟩
]

theorem screenA106600Block12640_12672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12640 screenA106600Boundary12672 screenA106600Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12640 screenA106600Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12672_12704 : List CellEndpoint := [
  ⟨3138975,3455777⟩,
  ⟨3138926,3455735⟩,
  ⟨3138878,3455692⟩,
  ⟨3138830,3455650⟩,
  ⟨3138781,3455607⟩,
  ⟨3138733,3455564⟩,
  ⟨3138684,3455522⟩,
  ⟨3138636,3455479⟩,
  ⟨3138588,3455437⟩,
  ⟨3138539,3455394⟩,
  ⟨3138491,3455352⟩,
  ⟨3138442,3455309⟩,
  ⟨3138394,3455267⟩,
  ⟨3138345,3455224⟩,
  ⟨3138297,3455182⟩,
  ⟨3138249,3455139⟩,
  ⟨3138200,3455097⟩,
  ⟨3138152,3455054⟩,
  ⟨3138104,3455012⟩,
  ⟨3138055,3454969⟩,
  ⟨3138007,3454927⟩,
  ⟨3137958,3454884⟩,
  ⟨3137910,3454842⟩,
  ⟨3137862,3454799⟩,
  ⟨3137813,3454757⟩,
  ⟨3137765,3454714⟩,
  ⟨3137717,3454672⟩,
  ⟨3137668,3454630⟩,
  ⟨3137620,3454587⟩,
  ⟨3137572,3454545⟩,
  ⟨3137523,3454502⟩,
  ⟨3137475,3454460⟩
]

theorem screenA106600Block12672_12704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12672 screenA106600Boundary12704 screenA106600Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12672 screenA106600Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12704_12736 : List CellEndpoint := [
  ⟨3137426,3454417⟩,
  ⟨3137378,3454375⟩,
  ⟨3137330,3454332⟩,
  ⟨3137281,3454290⟩,
  ⟨3137233,3454247⟩,
  ⟨3137185,3454205⟩,
  ⟨3137137,3454163⟩,
  ⟨3137088,3454120⟩,
  ⟨3137040,3454078⟩,
  ⟨3136992,3454035⟩,
  ⟨3136943,3453993⟩,
  ⟨3136895,3453950⟩,
  ⟨3136847,3453908⟩,
  ⟨3136798,3453866⟩,
  ⟨3136750,3453823⟩,
  ⟨3136702,3453781⟩,
  ⟨3136653,3453738⟩,
  ⟨3136605,3453696⟩,
  ⟨3136557,3453654⟩,
  ⟨3136509,3453611⟩,
  ⟨3136460,3453569⟩,
  ⟨3136412,3453526⟩,
  ⟨3136364,3453484⟩,
  ⟨3136315,3453442⟩,
  ⟨3136267,3453399⟩,
  ⟨3136219,3453357⟩,
  ⟨3136171,3453314⟩,
  ⟨3136122,3453272⟩,
  ⟨3136074,3453230⟩,
  ⟨3136026,3453187⟩,
  ⟨3135978,3453145⟩,
  ⟨3135929,3453103⟩
]

theorem screenA106600Block12704_12736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12704 screenA106600Boundary12736 screenA106600Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12704 screenA106600Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12736_12768 : List CellEndpoint := [
  ⟨3135881,3453060⟩,
  ⟨3135833,3453018⟩,
  ⟨3135785,3452976⟩,
  ⟨3135736,3452933⟩,
  ⟨3135688,3452891⟩,
  ⟨3135640,3452848⟩,
  ⟨3135592,3452806⟩,
  ⟨3135543,3452764⟩,
  ⟨3135495,3452721⟩,
  ⟨3135447,3452679⟩,
  ⟨3135399,3452637⟩,
  ⟨3135350,3452594⟩,
  ⟨3135302,3452552⟩,
  ⟨3135254,3452510⟩,
  ⟨3135206,3452467⟩,
  ⟨3135158,3452425⟩,
  ⟨3135109,3452383⟩,
  ⟨3135061,3452341⟩,
  ⟨3135013,3452298⟩,
  ⟨3134965,3452256⟩,
  ⟨3134917,3452214⟩,
  ⟨3134868,3452171⟩,
  ⟨3134820,3452129⟩,
  ⟨3134772,3452087⟩,
  ⟨3134724,3452044⟩,
  ⟨3134676,3452002⟩,
  ⟨3134627,3451960⟩,
  ⟨3134579,3451918⟩,
  ⟨3134531,3451875⟩,
  ⟨3134483,3451833⟩,
  ⟨3134435,3451791⟩,
  ⟨3134387,3451748⟩
]

theorem screenA106600Block12736_12768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12736 screenA106600Boundary12768 screenA106600Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12736 screenA106600Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12768_12800 : List CellEndpoint := [
  ⟨3134338,3451706⟩,
  ⟨3134290,3451664⟩,
  ⟨3134242,3451622⟩,
  ⟨3134194,3451579⟩,
  ⟨3134146,3451537⟩,
  ⟨3134098,3451495⟩,
  ⟨3134049,3451453⟩,
  ⟨3134001,3451410⟩,
  ⟨3133953,3451368⟩,
  ⟨3133905,3451326⟩,
  ⟨3133857,3451284⟩,
  ⟨3133809,3451241⟩,
  ⟨3133760,3451199⟩,
  ⟨3133712,3451157⟩,
  ⟨3133664,3451115⟩,
  ⟨3133616,3451072⟩,
  ⟨3133568,3451030⟩,
  ⟨3133520,3450988⟩,
  ⟨3133472,3450946⟩,
  ⟨3133424,3450904⟩,
  ⟨3133375,3450861⟩,
  ⟨3133327,3450819⟩,
  ⟨3133279,3450777⟩,
  ⟨3133231,3450735⟩,
  ⟨3133183,3450693⟩,
  ⟨3133135,3450650⟩,
  ⟨3133087,3450608⟩,
  ⟨3133039,3450566⟩,
  ⟨3132991,3450524⟩,
  ⟨3132943,3450482⟩,
  ⟨3132894,3450439⟩,
  ⟨3132846,3450397⟩
]

theorem screenA106600Block12768_12800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12768 screenA106600Boundary12800 screenA106600Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12768 screenA106600Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12288_12352 : List CellEndpoint := screenA106600Rows12288_12320++screenA106600Rows12320_12352
theorem screenA106600Block12288_12352 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary12352 screenA106600Rows12288_12352 :=
  screenA106600Block12288_12320.append screenA106600Block12320_12352

def screenA106600Rows12352_12416 : List CellEndpoint := screenA106600Rows12352_12384++screenA106600Rows12384_12416
theorem screenA106600Block12352_12416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12352 screenA106600Boundary12416 screenA106600Rows12352_12416 :=
  screenA106600Block12352_12384.append screenA106600Block12384_12416

def screenA106600Rows12288_12416 : List CellEndpoint := screenA106600Rows12288_12352++screenA106600Rows12352_12416
theorem screenA106600Block12288_12416 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary12416 screenA106600Rows12288_12416 :=
  screenA106600Block12288_12352.append screenA106600Block12352_12416

def screenA106600Rows12416_12480 : List CellEndpoint := screenA106600Rows12416_12448++screenA106600Rows12448_12480
theorem screenA106600Block12416_12480 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12416 screenA106600Boundary12480 screenA106600Rows12416_12480 :=
  screenA106600Block12416_12448.append screenA106600Block12448_12480

def screenA106600Rows12480_12544 : List CellEndpoint := screenA106600Rows12480_12512++screenA106600Rows12512_12544
theorem screenA106600Block12480_12544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12480 screenA106600Boundary12544 screenA106600Rows12480_12544 :=
  screenA106600Block12480_12512.append screenA106600Block12512_12544

def screenA106600Rows12416_12544 : List CellEndpoint := screenA106600Rows12416_12480++screenA106600Rows12480_12544
theorem screenA106600Block12416_12544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12416 screenA106600Boundary12544 screenA106600Rows12416_12544 :=
  screenA106600Block12416_12480.append screenA106600Block12480_12544

def screenA106600Rows12288_12544 : List CellEndpoint := screenA106600Rows12288_12416++screenA106600Rows12416_12544
theorem screenA106600Block12288_12544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary12544 screenA106600Rows12288_12544 :=
  screenA106600Block12288_12416.append screenA106600Block12416_12544

def screenA106600Rows12544_12608 : List CellEndpoint := screenA106600Rows12544_12576++screenA106600Rows12576_12608
theorem screenA106600Block12544_12608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12544 screenA106600Boundary12608 screenA106600Rows12544_12608 :=
  screenA106600Block12544_12576.append screenA106600Block12576_12608

def screenA106600Rows12608_12672 : List CellEndpoint := screenA106600Rows12608_12640++screenA106600Rows12640_12672
theorem screenA106600Block12608_12672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12608 screenA106600Boundary12672 screenA106600Rows12608_12672 :=
  screenA106600Block12608_12640.append screenA106600Block12640_12672

def screenA106600Rows12544_12672 : List CellEndpoint := screenA106600Rows12544_12608++screenA106600Rows12608_12672
theorem screenA106600Block12544_12672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12544 screenA106600Boundary12672 screenA106600Rows12544_12672 :=
  screenA106600Block12544_12608.append screenA106600Block12608_12672

def screenA106600Rows12672_12736 : List CellEndpoint := screenA106600Rows12672_12704++screenA106600Rows12704_12736
theorem screenA106600Block12672_12736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12672 screenA106600Boundary12736 screenA106600Rows12672_12736 :=
  screenA106600Block12672_12704.append screenA106600Block12704_12736

def screenA106600Rows12736_12800 : List CellEndpoint := screenA106600Rows12736_12768++screenA106600Rows12768_12800
theorem screenA106600Block12736_12800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12736 screenA106600Boundary12800 screenA106600Rows12736_12800 :=
  screenA106600Block12736_12768.append screenA106600Block12768_12800

def screenA106600Rows12672_12800 : List CellEndpoint := screenA106600Rows12672_12736++screenA106600Rows12736_12800
theorem screenA106600Block12672_12800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12672 screenA106600Boundary12800 screenA106600Rows12672_12800 :=
  screenA106600Block12672_12736.append screenA106600Block12736_12800

def screenA106600Rows12544_12800 : List CellEndpoint := screenA106600Rows12544_12672++screenA106600Rows12672_12800
theorem screenA106600Block12544_12800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12544 screenA106600Boundary12800 screenA106600Rows12544_12800 :=
  screenA106600Block12544_12672.append screenA106600Block12672_12800

def screenA106600Rows12288_12800 : List CellEndpoint := screenA106600Rows12288_12544++screenA106600Rows12544_12800
theorem screenA106600Block12288_12800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12288 screenA106600Boundary12800 screenA106600Rows12288_12800 :=
  screenA106600Block12288_12544.append screenA106600Block12544_12800

end V8.RealModel.ScreenGrid
