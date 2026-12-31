import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows12288_12320 : List CellEndpoint := [
  ⟨3149964,3465443⟩,
  ⟨3149915,3465399⟩,
  ⟨3149865,3465355⟩,
  ⟨3149815,3465312⟩,
  ⟨3149766,3465268⟩,
  ⟨3149716,3465224⟩,
  ⟨3149666,3465180⟩,
  ⟨3149617,3465137⟩,
  ⟨3149567,3465093⟩,
  ⟨3149517,3465049⟩,
  ⟨3149468,3465005⟩,
  ⟨3149418,3464962⟩,
  ⟨3149368,3464918⟩,
  ⟨3149318,3464874⟩,
  ⟨3149269,3464830⟩,
  ⟨3149219,3464787⟩,
  ⟨3149170,3464743⟩,
  ⟨3149120,3464699⟩,
  ⟨3149070,3464656⟩,
  ⟨3149021,3464612⟩,
  ⟨3148971,3464568⟩,
  ⟨3148921,3464524⟩,
  ⟨3148872,3464481⟩,
  ⟨3148822,3464437⟩,
  ⟨3148772,3464393⟩,
  ⟨3148723,3464350⟩,
  ⟨3148673,3464306⟩,
  ⟨3148623,3464262⟩,
  ⟨3148574,3464219⟩,
  ⟨3148524,3464175⟩,
  ⟨3148475,3464131⟩,
  ⟨3148425,3464088⟩
]

theorem screenA104000Block12288_12320 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary12320 screenA104000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12288 screenA104000Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12320_12352 : List CellEndpoint := [
  ⟨3148375,3464044⟩,
  ⟨3148326,3464000⟩,
  ⟨3148276,3463957⟩,
  ⟨3148227,3463913⟩,
  ⟨3148177,3463869⟩,
  ⟨3148127,3463826⟩,
  ⟨3148078,3463782⟩,
  ⟨3148028,3463738⟩,
  ⟨3147979,3463695⟩,
  ⟨3147929,3463651⟩,
  ⟨3147879,3463607⟩,
  ⟨3147830,3463564⟩,
  ⟨3147780,3463520⟩,
  ⟨3147731,3463476⟩,
  ⟨3147681,3463433⟩,
  ⟨3147632,3463389⟩,
  ⟨3147582,3463346⟩,
  ⟨3147533,3463302⟩,
  ⟨3147483,3463258⟩,
  ⟨3147433,3463215⟩,
  ⟨3147384,3463171⟩,
  ⟨3147334,3463128⟩,
  ⟨3147285,3463084⟩,
  ⟨3147235,3463040⟩,
  ⟨3147186,3462997⟩,
  ⟨3147136,3462953⟩,
  ⟨3147087,3462910⟩,
  ⟨3147037,3462866⟩,
  ⟨3146988,3462822⟩,
  ⟨3146938,3462779⟩,
  ⟨3146888,3462735⟩,
  ⟨3146839,3462692⟩
]

theorem screenA104000Block12320_12352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12320 screenA104000Boundary12352 screenA104000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12320 screenA104000Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12352_12384 : List CellEndpoint := [
  ⟨3146789,3462648⟩,
  ⟨3146740,3462605⟩,
  ⟨3146690,3462561⟩,
  ⟨3146641,3462517⟩,
  ⟨3146591,3462474⟩,
  ⟨3146542,3462430⟩,
  ⟨3146492,3462387⟩,
  ⟨3146443,3462343⟩,
  ⟨3146393,3462300⟩,
  ⟨3146344,3462256⟩,
  ⟨3146294,3462213⟩,
  ⟨3146245,3462169⟩,
  ⟨3146195,3462125⟩,
  ⟨3146146,3462082⟩,
  ⟨3146096,3462038⟩,
  ⟨3146047,3461995⟩,
  ⟨3145998,3461951⟩,
  ⟨3145948,3461908⟩,
  ⟨3145899,3461864⟩,
  ⟨3145849,3461821⟩,
  ⟨3145800,3461777⟩,
  ⟨3145750,3461734⟩,
  ⟨3145701,3461690⟩,
  ⟨3145651,3461647⟩,
  ⟨3145602,3461603⟩,
  ⟨3145552,3461560⟩,
  ⟨3145503,3461516⟩,
  ⟨3145453,3461473⟩,
  ⟨3145404,3461429⟩,
  ⟨3145355,3461386⟩,
  ⟨3145305,3461342⟩,
  ⟨3145256,3461299⟩
]

theorem screenA104000Block12352_12384 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12352 screenA104000Boundary12384 screenA104000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12352 screenA104000Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12384_12416 : List CellEndpoint := [
  ⟨3145206,3461255⟩,
  ⟨3145157,3461212⟩,
  ⟨3145107,3461168⟩,
  ⟨3145058,3461125⟩,
  ⟨3145009,3461081⟩,
  ⟨3144959,3461038⟩,
  ⟨3144910,3460995⟩,
  ⟨3144860,3460951⟩,
  ⟨3144811,3460908⟩,
  ⟨3144762,3460864⟩,
  ⟨3144712,3460821⟩,
  ⟨3144663,3460777⟩,
  ⟨3144613,3460734⟩,
  ⟨3144564,3460690⟩,
  ⟨3144515,3460647⟩,
  ⟨3144465,3460604⟩,
  ⟨3144416,3460560⟩,
  ⟨3144367,3460517⟩,
  ⟨3144317,3460473⟩,
  ⟨3144268,3460430⟩,
  ⟨3144218,3460386⟩,
  ⟨3144169,3460343⟩,
  ⟨3144120,3460300⟩,
  ⟨3144070,3460256⟩,
  ⟨3144021,3460213⟩,
  ⟨3143972,3460169⟩,
  ⟨3143922,3460126⟩,
  ⟨3143873,3460083⟩,
  ⟨3143824,3460039⟩,
  ⟨3143774,3459996⟩,
  ⟨3143725,3459953⟩,
  ⟨3143676,3459909⟩
]

theorem screenA104000Block12384_12416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12384 screenA104000Boundary12416 screenA104000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12384 screenA104000Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12416_12448 : List CellEndpoint := [
  ⟨3143626,3459866⟩,
  ⟨3143577,3459822⟩,
  ⟨3143528,3459779⟩,
  ⟨3143478,3459736⟩,
  ⟨3143429,3459692⟩,
  ⟨3143380,3459649⟩,
  ⟨3143330,3459606⟩,
  ⟨3143281,3459562⟩,
  ⟨3143232,3459519⟩,
  ⟨3143182,3459475⟩,
  ⟨3143133,3459432⟩,
  ⟨3143084,3459389⟩,
  ⟨3143035,3459345⟩,
  ⟨3142985,3459302⟩,
  ⟨3142936,3459259⟩,
  ⟨3142887,3459215⟩,
  ⟨3142837,3459172⟩,
  ⟨3142788,3459129⟩,
  ⟨3142739,3459085⟩,
  ⟨3142690,3459042⟩,
  ⟨3142640,3458999⟩,
  ⟨3142591,3458956⟩,
  ⟨3142542,3458912⟩,
  ⟨3142493,3458869⟩,
  ⟨3142443,3458826⟩,
  ⟨3142394,3458782⟩,
  ⟨3142345,3458739⟩,
  ⟨3142296,3458696⟩,
  ⟨3142246,3458652⟩,
  ⟨3142197,3458609⟩,
  ⟨3142148,3458566⟩,
  ⟨3142099,3458523⟩
]

theorem screenA104000Block12416_12448 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12416 screenA104000Boundary12448 screenA104000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12416 screenA104000Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12448_12480 : List CellEndpoint := [
  ⟨3142049,3458479⟩,
  ⟨3142000,3458436⟩,
  ⟨3141951,3458393⟩,
  ⟨3141902,3458349⟩,
  ⟨3141852,3458306⟩,
  ⟨3141803,3458263⟩,
  ⟨3141754,3458220⟩,
  ⟨3141705,3458176⟩,
  ⟨3141656,3458133⟩,
  ⟨3141606,3458090⟩,
  ⟨3141557,3458047⟩,
  ⟨3141508,3458003⟩,
  ⟨3141459,3457960⟩,
  ⟨3141410,3457917⟩,
  ⟨3141360,3457874⟩,
  ⟨3141311,3457830⟩,
  ⟨3141262,3457787⟩,
  ⟨3141213,3457744⟩,
  ⟨3141164,3457701⟩,
  ⟨3141114,3457657⟩,
  ⟨3141065,3457614⟩,
  ⟨3141016,3457571⟩,
  ⟨3140967,3457528⟩,
  ⟨3140918,3457485⟩,
  ⟨3140869,3457441⟩,
  ⟨3140819,3457398⟩,
  ⟨3140770,3457355⟩,
  ⟨3140721,3457312⟩,
  ⟨3140672,3457269⟩,
  ⟨3140623,3457225⟩,
  ⟨3140574,3457182⟩,
  ⟨3140524,3457139⟩
]

theorem screenA104000Block12448_12480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12448 screenA104000Boundary12480 screenA104000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12448 screenA104000Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12480_12512 : List CellEndpoint := [
  ⟨3140475,3457096⟩,
  ⟨3140426,3457053⟩,
  ⟨3140377,3457009⟩,
  ⟨3140328,3456966⟩,
  ⟨3140279,3456923⟩,
  ⟨3140229,3456880⟩,
  ⟨3140180,3456837⟩,
  ⟨3140131,3456794⟩,
  ⟨3140082,3456750⟩,
  ⟨3140033,3456707⟩,
  ⟨3139984,3456664⟩,
  ⟨3139935,3456621⟩,
  ⟨3139886,3456578⟩,
  ⟨3139836,3456535⟩,
  ⟨3139787,3456492⟩,
  ⟨3139738,3456448⟩,
  ⟨3139689,3456405⟩,
  ⟨3139640,3456362⟩,
  ⟨3139591,3456319⟩,
  ⟨3139542,3456276⟩,
  ⟨3139493,3456233⟩,
  ⟨3139444,3456190⟩,
  ⟨3139395,3456146⟩,
  ⟨3139346,3456103⟩,
  ⟨3139296,3456060⟩,
  ⟨3139247,3456017⟩,
  ⟨3139198,3455974⟩,
  ⟨3139149,3455931⟩,
  ⟨3139100,3455888⟩,
  ⟨3139051,3455845⟩,
  ⟨3139002,3455802⟩,
  ⟨3138953,3455759⟩
]

theorem screenA104000Block12480_12512 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12480 screenA104000Boundary12512 screenA104000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12480 screenA104000Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12512_12544 : List CellEndpoint := [
  ⟨3138904,3455715⟩,
  ⟨3138855,3455672⟩,
  ⟨3138806,3455629⟩,
  ⟨3138757,3455586⟩,
  ⟨3138708,3455543⟩,
  ⟨3138659,3455500⟩,
  ⟨3138610,3455457⟩,
  ⟨3138561,3455414⟩,
  ⟨3138512,3455371⟩,
  ⟨3138463,3455328⟩,
  ⟨3138414,3455285⟩,
  ⟨3138365,3455242⟩,
  ⟨3138316,3455199⟩,
  ⟨3138266,3455156⟩,
  ⟨3138217,3455112⟩,
  ⟨3138168,3455069⟩,
  ⟨3138119,3455026⟩,
  ⟨3138070,3454983⟩,
  ⟨3138021,3454940⟩,
  ⟨3137972,3454897⟩,
  ⟨3137923,3454854⟩,
  ⟨3137874,3454811⟩,
  ⟨3137825,3454768⟩,
  ⟨3137776,3454725⟩,
  ⟨3137728,3454682⟩,
  ⟨3137679,3454639⟩,
  ⟨3137630,3454596⟩,
  ⟨3137581,3454553⟩,
  ⟨3137532,3454510⟩,
  ⟨3137483,3454467⟩,
  ⟨3137434,3454424⟩,
  ⟨3137385,3454381⟩
]

theorem screenA104000Block12512_12544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12512 screenA104000Boundary12544 screenA104000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12512 screenA104000Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12544_12576 : List CellEndpoint := [
  ⟨3137336,3454338⟩,
  ⟨3137287,3454295⟩,
  ⟨3137238,3454252⟩,
  ⟨3137189,3454209⟩,
  ⟨3137140,3454166⟩,
  ⟨3137091,3454123⟩,
  ⟨3137042,3454080⟩,
  ⟨3136993,3454037⟩,
  ⟨3136944,3453994⟩,
  ⟨3136895,3453951⟩,
  ⟨3136846,3453908⟩,
  ⟨3136797,3453865⟩,
  ⟨3136748,3453822⟩,
  ⟨3136700,3453779⟩,
  ⟨3136651,3453736⟩,
  ⟨3136602,3453693⟩,
  ⟨3136553,3453651⟩,
  ⟨3136504,3453608⟩,
  ⟨3136455,3453565⟩,
  ⟨3136406,3453522⟩,
  ⟨3136357,3453479⟩,
  ⟨3136308,3453436⟩,
  ⟨3136259,3453393⟩,
  ⟨3136210,3453350⟩,
  ⟨3136162,3453307⟩,
  ⟨3136113,3453264⟩,
  ⟨3136064,3453221⟩,
  ⟨3136015,3453178⟩,
  ⟨3135966,3453135⟩,
  ⟨3135917,3453092⟩,
  ⟨3135868,3453050⟩,
  ⟨3135819,3453007⟩
]

theorem screenA104000Block12544_12576 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12544 screenA104000Boundary12576 screenA104000Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12544 screenA104000Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12576_12608 : List CellEndpoint := [
  ⟨3135771,3452964⟩,
  ⟨3135722,3452921⟩,
  ⟨3135673,3452878⟩,
  ⟨3135624,3452835⟩,
  ⟨3135575,3452792⟩,
  ⟨3135526,3452749⟩,
  ⟨3135477,3452706⟩,
  ⟨3135429,3452664⟩,
  ⟨3135380,3452621⟩,
  ⟨3135331,3452578⟩,
  ⟨3135282,3452535⟩,
  ⟨3135233,3452492⟩,
  ⟨3135184,3452449⟩,
  ⟨3135136,3452406⟩,
  ⟨3135087,3452363⟩,
  ⟨3135038,3452321⟩,
  ⟨3134989,3452278⟩,
  ⟨3134940,3452235⟩,
  ⟨3134891,3452192⟩,
  ⟨3134843,3452149⟩,
  ⟨3134794,3452106⟩,
  ⟨3134745,3452064⟩,
  ⟨3134696,3452021⟩,
  ⟨3134647,3451978⟩,
  ⟨3134598,3451935⟩,
  ⟨3134550,3451892⟩,
  ⟨3134501,3451849⟩,
  ⟨3134452,3451807⟩,
  ⟨3134403,3451764⟩,
  ⟨3134355,3451721⟩,
  ⟨3134306,3451678⟩,
  ⟨3134257,3451635⟩
]

theorem screenA104000Block12576_12608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12576 screenA104000Boundary12608 screenA104000Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12576 screenA104000Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12608_12640 : List CellEndpoint := [
  ⟨3134208,3451592⟩,
  ⟨3134159,3451550⟩,
  ⟨3134111,3451507⟩,
  ⟨3134062,3451464⟩,
  ⟨3134013,3451421⟩,
  ⟨3133964,3451378⟩,
  ⟨3133915,3451336⟩,
  ⟨3133867,3451293⟩,
  ⟨3133818,3451250⟩,
  ⟨3133769,3451207⟩,
  ⟨3133720,3451165⟩,
  ⟨3133672,3451122⟩,
  ⟨3133623,3451079⟩,
  ⟨3133574,3451036⟩,
  ⟨3133525,3450993⟩,
  ⟨3133477,3450951⟩,
  ⟨3133428,3450908⟩,
  ⟨3133379,3450865⟩,
  ⟨3133330,3450822⟩,
  ⟨3133282,3450780⟩,
  ⟨3133233,3450737⟩,
  ⟨3133184,3450694⟩,
  ⟨3133136,3450651⟩,
  ⟨3133087,3450609⟩,
  ⟨3133038,3450566⟩,
  ⟨3132989,3450523⟩,
  ⟨3132941,3450480⟩,
  ⟨3132892,3450438⟩,
  ⟨3132843,3450395⟩,
  ⟨3132795,3450352⟩,
  ⟨3132746,3450310⟩,
  ⟨3132697,3450267⟩
]

theorem screenA104000Block12608_12640 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12608 screenA104000Boundary12640 screenA104000Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12608 screenA104000Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12640_12672 : List CellEndpoint := [
  ⟨3132648,3450224⟩,
  ⟨3132600,3450181⟩,
  ⟨3132551,3450139⟩,
  ⟨3132502,3450096⟩,
  ⟨3132454,3450053⟩,
  ⟨3132405,3450011⟩,
  ⟨3132356,3449968⟩,
  ⟨3132308,3449925⟩,
  ⟨3132259,3449883⟩,
  ⟨3132210,3449840⟩,
  ⟨3132162,3449797⟩,
  ⟨3132113,3449755⟩,
  ⟨3132064,3449712⟩,
  ⟨3132016,3449669⟩,
  ⟨3131967,3449626⟩,
  ⟨3131918,3449584⟩,
  ⟨3131870,3449541⟩,
  ⟨3131821,3449498⟩,
  ⟨3131772,3449456⟩,
  ⟨3131724,3449413⟩,
  ⟨3131675,3449370⟩,
  ⟨3131627,3449328⟩,
  ⟨3131578,3449285⟩,
  ⟨3131529,3449243⟩,
  ⟨3131481,3449200⟩,
  ⟨3131432,3449157⟩,
  ⟨3131383,3449115⟩,
  ⟨3131335,3449072⟩,
  ⟨3131286,3449029⟩,
  ⟨3131238,3448987⟩,
  ⟨3131189,3448944⟩,
  ⟨3131140,3448901⟩
]

theorem screenA104000Block12640_12672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12640 screenA104000Boundary12672 screenA104000Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12640 screenA104000Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12672_12704 : List CellEndpoint := [
  ⟨3131092,3448859⟩,
  ⟨3131043,3448816⟩,
  ⟨3130995,3448774⟩,
  ⟨3130946,3448731⟩,
  ⟨3130897,3448688⟩,
  ⟨3130849,3448646⟩,
  ⟨3130800,3448603⟩,
  ⟨3130752,3448561⟩,
  ⟨3130703,3448518⟩,
  ⟨3130655,3448475⟩,
  ⟨3130606,3448433⟩,
  ⟨3130557,3448390⟩,
  ⟨3130509,3448348⟩,
  ⟨3130460,3448305⟩,
  ⟨3130412,3448262⟩,
  ⟨3130363,3448220⟩,
  ⟨3130315,3448177⟩,
  ⟨3130266,3448135⟩,
  ⟨3130217,3448092⟩,
  ⟨3130169,3448050⟩,
  ⟨3130120,3448007⟩,
  ⟨3130072,3447964⟩,
  ⟨3130023,3447922⟩,
  ⟨3129975,3447879⟩,
  ⟨3129926,3447837⟩,
  ⟨3129878,3447794⟩,
  ⟨3129829,3447752⟩,
  ⟨3129781,3447709⟩,
  ⟨3129732,3447667⟩,
  ⟨3129684,3447624⟩,
  ⟨3129635,3447582⟩,
  ⟨3129587,3447539⟩
]

theorem screenA104000Block12672_12704 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12672 screenA104000Boundary12704 screenA104000Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12672 screenA104000Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12704_12736 : List CellEndpoint := [
  ⟨3129538,3447497⟩,
  ⟨3129490,3447454⟩,
  ⟨3129441,3447411⟩,
  ⟨3129393,3447369⟩,
  ⟨3129344,3447326⟩,
  ⟨3129296,3447284⟩,
  ⟨3129247,3447241⟩,
  ⟨3129199,3447199⟩,
  ⟨3129150,3447156⟩,
  ⟨3129102,3447114⟩,
  ⟨3129053,3447071⟩,
  ⟨3129005,3447029⟩,
  ⟨3128956,3446986⟩,
  ⟨3128908,3446944⟩,
  ⟨3128859,3446901⟩,
  ⟨3128811,3446859⟩,
  ⟨3128762,3446816⟩,
  ⟨3128714,3446774⟩,
  ⟨3128665,3446731⟩,
  ⟨3128617,3446689⟩,
  ⟨3128568,3446647⟩,
  ⟨3128520,3446604⟩,
  ⟨3128471,3446562⟩,
  ⟨3128423,3446519⟩,
  ⟨3128375,3446477⟩,
  ⟨3128326,3446434⟩,
  ⟨3128278,3446392⟩,
  ⟨3128229,3446349⟩,
  ⟨3128181,3446307⟩,
  ⟨3128132,3446264⟩,
  ⟨3128084,3446222⟩,
  ⟨3128036,3446180⟩
]

theorem screenA104000Block12704_12736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12704 screenA104000Boundary12736 screenA104000Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12704 screenA104000Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12736_12768 : List CellEndpoint := [
  ⟨3127987,3446137⟩,
  ⟨3127939,3446095⟩,
  ⟨3127890,3446052⟩,
  ⟨3127842,3446010⟩,
  ⟨3127793,3445967⟩,
  ⟨3127745,3445925⟩,
  ⟨3127697,3445883⟩,
  ⟨3127648,3445840⟩,
  ⟨3127600,3445798⟩,
  ⟨3127551,3445755⟩,
  ⟨3127503,3445713⟩,
  ⟨3127455,3445671⟩,
  ⟨3127406,3445628⟩,
  ⟨3127358,3445586⟩,
  ⟨3127309,3445543⟩,
  ⟨3127261,3445501⟩,
  ⟨3127213,3445459⟩,
  ⟨3127164,3445416⟩,
  ⟨3127116,3445374⟩,
  ⟨3127068,3445331⟩,
  ⟨3127019,3445289⟩,
  ⟨3126971,3445247⟩,
  ⟨3126922,3445204⟩,
  ⟨3126874,3445162⟩,
  ⟨3126826,3445120⟩,
  ⟨3126777,3445077⟩,
  ⟨3126729,3445035⟩,
  ⟨3126681,3444992⟩,
  ⟨3126632,3444950⟩,
  ⟨3126584,3444908⟩,
  ⟨3126536,3444865⟩,
  ⟨3126487,3444823⟩
]

theorem screenA104000Block12736_12768 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12736 screenA104000Boundary12768 screenA104000Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12736 screenA104000Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12768_12800 : List CellEndpoint := [
  ⟨3126439,3444781⟩,
  ⟨3126391,3444738⟩,
  ⟨3126342,3444696⟩,
  ⟨3126294,3444654⟩,
  ⟨3126246,3444611⟩,
  ⟨3126197,3444569⟩,
  ⟨3126149,3444527⟩,
  ⟨3126101,3444484⟩,
  ⟨3126052,3444442⟩,
  ⟨3126004,3444400⟩,
  ⟨3125956,3444357⟩,
  ⟨3125908,3444315⟩,
  ⟨3125859,3444273⟩,
  ⟨3125811,3444230⟩,
  ⟨3125763,3444188⟩,
  ⟨3125714,3444146⟩,
  ⟨3125666,3444104⟩,
  ⟨3125618,3444061⟩,
  ⟨3125569,3444019⟩,
  ⟨3125521,3443977⟩,
  ⟨3125473,3443934⟩,
  ⟨3125425,3443892⟩,
  ⟨3125376,3443850⟩,
  ⟨3125328,3443808⟩,
  ⟨3125280,3443765⟩,
  ⟨3125231,3443723⟩,
  ⟨3125183,3443681⟩,
  ⟨3125135,3443638⟩,
  ⟨3125087,3443596⟩,
  ⟨3125038,3443554⟩,
  ⟨3124990,3443512⟩,
  ⟨3124942,3443469⟩
]

theorem screenA104000Block12768_12800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12768 screenA104000Boundary12800 screenA104000Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 12768 screenA104000Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows12288_12352 : List CellEndpoint := screenA104000Rows12288_12320++screenA104000Rows12320_12352
theorem screenA104000Block12288_12352 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary12352 screenA104000Rows12288_12352 :=
  screenA104000Block12288_12320.append screenA104000Block12320_12352

def screenA104000Rows12352_12416 : List CellEndpoint := screenA104000Rows12352_12384++screenA104000Rows12384_12416
theorem screenA104000Block12352_12416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12352 screenA104000Boundary12416 screenA104000Rows12352_12416 :=
  screenA104000Block12352_12384.append screenA104000Block12384_12416

def screenA104000Rows12288_12416 : List CellEndpoint := screenA104000Rows12288_12352++screenA104000Rows12352_12416
theorem screenA104000Block12288_12416 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary12416 screenA104000Rows12288_12416 :=
  screenA104000Block12288_12352.append screenA104000Block12352_12416

def screenA104000Rows12416_12480 : List CellEndpoint := screenA104000Rows12416_12448++screenA104000Rows12448_12480
theorem screenA104000Block12416_12480 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12416 screenA104000Boundary12480 screenA104000Rows12416_12480 :=
  screenA104000Block12416_12448.append screenA104000Block12448_12480

def screenA104000Rows12480_12544 : List CellEndpoint := screenA104000Rows12480_12512++screenA104000Rows12512_12544
theorem screenA104000Block12480_12544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12480 screenA104000Boundary12544 screenA104000Rows12480_12544 :=
  screenA104000Block12480_12512.append screenA104000Block12512_12544

def screenA104000Rows12416_12544 : List CellEndpoint := screenA104000Rows12416_12480++screenA104000Rows12480_12544
theorem screenA104000Block12416_12544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12416 screenA104000Boundary12544 screenA104000Rows12416_12544 :=
  screenA104000Block12416_12480.append screenA104000Block12480_12544

def screenA104000Rows12288_12544 : List CellEndpoint := screenA104000Rows12288_12416++screenA104000Rows12416_12544
theorem screenA104000Block12288_12544 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary12544 screenA104000Rows12288_12544 :=
  screenA104000Block12288_12416.append screenA104000Block12416_12544

def screenA104000Rows12544_12608 : List CellEndpoint := screenA104000Rows12544_12576++screenA104000Rows12576_12608
theorem screenA104000Block12544_12608 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12544 screenA104000Boundary12608 screenA104000Rows12544_12608 :=
  screenA104000Block12544_12576.append screenA104000Block12576_12608

def screenA104000Rows12608_12672 : List CellEndpoint := screenA104000Rows12608_12640++screenA104000Rows12640_12672
theorem screenA104000Block12608_12672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12608 screenA104000Boundary12672 screenA104000Rows12608_12672 :=
  screenA104000Block12608_12640.append screenA104000Block12640_12672

def screenA104000Rows12544_12672 : List CellEndpoint := screenA104000Rows12544_12608++screenA104000Rows12608_12672
theorem screenA104000Block12544_12672 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12544 screenA104000Boundary12672 screenA104000Rows12544_12672 :=
  screenA104000Block12544_12608.append screenA104000Block12608_12672

def screenA104000Rows12672_12736 : List CellEndpoint := screenA104000Rows12672_12704++screenA104000Rows12704_12736
theorem screenA104000Block12672_12736 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12672 screenA104000Boundary12736 screenA104000Rows12672_12736 :=
  screenA104000Block12672_12704.append screenA104000Block12704_12736

def screenA104000Rows12736_12800 : List CellEndpoint := screenA104000Rows12736_12768++screenA104000Rows12768_12800
theorem screenA104000Block12736_12800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12736 screenA104000Boundary12800 screenA104000Rows12736_12800 :=
  screenA104000Block12736_12768.append screenA104000Block12768_12800

def screenA104000Rows12672_12800 : List CellEndpoint := screenA104000Rows12672_12736++screenA104000Rows12736_12800
theorem screenA104000Block12672_12800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12672 screenA104000Boundary12800 screenA104000Rows12672_12800 :=
  screenA104000Block12672_12736.append screenA104000Block12736_12800

def screenA104000Rows12544_12800 : List CellEndpoint := screenA104000Rows12544_12672++screenA104000Rows12672_12800
theorem screenA104000Block12544_12800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12544 screenA104000Boundary12800 screenA104000Rows12544_12800 :=
  screenA104000Block12544_12672.append screenA104000Block12672_12800

def screenA104000Rows12288_12800 : List CellEndpoint := screenA104000Rows12288_12544++screenA104000Rows12544_12800
theorem screenA104000Block12288_12800 : GridCertificateBlock screenA104000Parameters screenA104000Boundary12288 screenA104000Boundary12800 screenA104000Rows12288_12800 :=
  screenA104000Block12288_12544.append screenA104000Block12544_12800

end V8.RealModel.ScreenGrid
