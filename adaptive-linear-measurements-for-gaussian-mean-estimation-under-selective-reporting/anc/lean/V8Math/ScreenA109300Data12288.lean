import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows12288_12320 : List CellEndpoint := [
  ⟨3165380,3479038⟩,
  ⟨3165330,3478994⟩,
  ⟨3165281,3478950⟩,
  ⟨3165232,3478907⟩,
  ⟨3165182,3478863⟩,
  ⟨3165133,3478820⟩,
  ⟨3165084,3478776⟩,
  ⟨3165034,3478732⟩,
  ⟨3164985,3478689⟩,
  ⟨3164935,3478645⟩,
  ⟨3164886,3478602⟩,
  ⟨3164837,3478558⟩,
  ⟨3164787,3478515⟩,
  ⟨3164738,3478471⟩,
  ⟨3164689,3478427⟩,
  ⟨3164639,3478384⟩,
  ⟨3164590,3478340⟩,
  ⟨3164541,3478297⟩,
  ⟨3164491,3478253⟩,
  ⟨3164442,3478210⟩,
  ⟨3164393,3478166⟩,
  ⟨3164343,3478122⟩,
  ⟨3164294,3478079⟩,
  ⟨3164245,3478035⟩,
  ⟨3164196,3477992⟩,
  ⟨3164146,3477948⟩,
  ⟨3164097,3477905⟩,
  ⟨3164048,3477861⟩,
  ⟨3163998,3477818⟩,
  ⟨3163949,3477774⟩,
  ⟨3163900,3477731⟩,
  ⟨3163851,3477687⟩
]

theorem screenA109300Block12288_12320 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary12320 screenA109300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12288 screenA109300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12320_12352 : List CellEndpoint := [
  ⟨3163801,3477644⟩,
  ⟨3163752,3477600⟩,
  ⟨3163703,3477557⟩,
  ⟨3163653,3477513⟩,
  ⟨3163604,3477469⟩,
  ⟨3163555,3477426⟩,
  ⟨3163506,3477382⟩,
  ⟨3163456,3477339⟩,
  ⟨3163407,3477295⟩,
  ⟨3163358,3477252⟩,
  ⟨3163309,3477209⟩,
  ⟨3163259,3477165⟩,
  ⟨3163210,3477122⟩,
  ⟨3163161,3477078⟩,
  ⟨3163112,3477035⟩,
  ⟨3163062,3476991⟩,
  ⟨3163013,3476948⟩,
  ⟨3162964,3476904⟩,
  ⟨3162915,3476861⟩,
  ⟨3162865,3476817⟩,
  ⟨3162816,3476774⟩,
  ⟨3162767,3476730⟩,
  ⟨3162718,3476687⟩,
  ⟨3162669,3476643⟩,
  ⟨3162619,3476600⟩,
  ⟨3162570,3476557⟩,
  ⟨3162521,3476513⟩,
  ⟨3162472,3476470⟩,
  ⟨3162423,3476426⟩,
  ⟨3162373,3476383⟩,
  ⟨3162324,3476339⟩,
  ⟨3162275,3476296⟩
]

theorem screenA109300Block12320_12352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12320 screenA109300Boundary12352 screenA109300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12320 screenA109300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12352_12384 : List CellEndpoint := [
  ⟨3162226,3476253⟩,
  ⟨3162177,3476209⟩,
  ⟨3162128,3476166⟩,
  ⟨3162078,3476122⟩,
  ⟨3162029,3476079⟩,
  ⟨3161980,3476035⟩,
  ⟨3161931,3475992⟩,
  ⟨3161882,3475949⟩,
  ⟨3161833,3475905⟩,
  ⟨3161783,3475862⟩,
  ⟨3161734,3475818⟩,
  ⟨3161685,3475775⟩,
  ⟨3161636,3475732⟩,
  ⟨3161587,3475688⟩,
  ⟨3161538,3475645⟩,
  ⟨3161489,3475602⟩,
  ⟨3161439,3475558⟩,
  ⟨3161390,3475515⟩,
  ⟨3161341,3475471⟩,
  ⟨3161292,3475428⟩,
  ⟨3161243,3475385⟩,
  ⟨3161194,3475341⟩,
  ⟨3161145,3475298⟩,
  ⟨3161096,3475255⟩,
  ⟨3161046,3475211⟩,
  ⟨3160997,3475168⟩,
  ⟨3160948,3475125⟩,
  ⟨3160899,3475081⟩,
  ⟨3160850,3475038⟩,
  ⟨3160801,3474995⟩,
  ⟨3160752,3474951⟩,
  ⟨3160703,3474908⟩
]

theorem screenA109300Block12352_12384 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12352 screenA109300Boundary12384 screenA109300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12352 screenA109300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12384_12416 : List CellEndpoint := [
  ⟨3160654,3474865⟩,
  ⟨3160604,3474821⟩,
  ⟨3160555,3474778⟩,
  ⟨3160506,3474735⟩,
  ⟨3160457,3474691⟩,
  ⟨3160408,3474648⟩,
  ⟨3160359,3474605⟩,
  ⟨3160310,3474561⟩,
  ⟨3160261,3474518⟩,
  ⟨3160212,3474475⟩,
  ⟨3160163,3474431⟩,
  ⟨3160114,3474388⟩,
  ⟨3160065,3474345⟩,
  ⟨3160016,3474302⟩,
  ⟨3159967,3474258⟩,
  ⟨3159918,3474215⟩,
  ⟨3159869,3474172⟩,
  ⟨3159820,3474129⟩,
  ⟨3159770,3474085⟩,
  ⟨3159721,3474042⟩,
  ⟨3159672,3473999⟩,
  ⟨3159623,3473955⟩,
  ⟨3159574,3473912⟩,
  ⟨3159525,3473869⟩,
  ⟨3159476,3473826⟩,
  ⟨3159427,3473782⟩,
  ⟨3159378,3473739⟩,
  ⟨3159329,3473696⟩,
  ⟨3159280,3473653⟩,
  ⟨3159231,3473609⟩,
  ⟨3159182,3473566⟩,
  ⟨3159133,3473523⟩
]

theorem screenA109300Block12384_12416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12384 screenA109300Boundary12416 screenA109300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12384 screenA109300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12416_12448 : List CellEndpoint := [
  ⟨3159084,3473480⟩,
  ⟨3159035,3473437⟩,
  ⟨3158986,3473393⟩,
  ⟨3158937,3473350⟩,
  ⟨3158888,3473307⟩,
  ⟨3158839,3473264⟩,
  ⟨3158790,3473220⟩,
  ⟨3158741,3473177⟩,
  ⟨3158692,3473134⟩,
  ⟨3158643,3473091⟩,
  ⟨3158594,3473048⟩,
  ⟨3158545,3473004⟩,
  ⟨3158496,3472961⟩,
  ⟨3158447,3472918⟩,
  ⟨3158398,3472875⟩,
  ⟨3158350,3472832⟩,
  ⟨3158301,3472789⟩,
  ⟨3158252,3472745⟩,
  ⟨3158203,3472702⟩,
  ⟨3158154,3472659⟩,
  ⟨3158105,3472616⟩,
  ⟨3158056,3472573⟩,
  ⟨3158007,3472529⟩,
  ⟨3157958,3472486⟩,
  ⟨3157909,3472443⟩,
  ⟨3157860,3472400⟩,
  ⟨3157811,3472357⟩,
  ⟨3157762,3472314⟩,
  ⟨3157713,3472271⟩,
  ⟨3157664,3472227⟩,
  ⟨3157616,3472184⟩,
  ⟨3157567,3472141⟩
]

theorem screenA109300Block12416_12448 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12416 screenA109300Boundary12448 screenA109300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12416 screenA109300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12448_12480 : List CellEndpoint := [
  ⟨3157518,3472098⟩,
  ⟨3157469,3472055⟩,
  ⟨3157420,3472012⟩,
  ⟨3157371,3471969⟩,
  ⟨3157322,3471926⟩,
  ⟨3157273,3471882⟩,
  ⟨3157224,3471839⟩,
  ⟨3157175,3471796⟩,
  ⟨3157127,3471753⟩,
  ⟨3157078,3471710⟩,
  ⟨3157029,3471667⟩,
  ⟨3156980,3471624⟩,
  ⟨3156931,3471581⟩,
  ⟨3156882,3471538⟩,
  ⟨3156833,3471494⟩,
  ⟨3156785,3471451⟩,
  ⟨3156736,3471408⟩,
  ⟨3156687,3471365⟩,
  ⟨3156638,3471322⟩,
  ⟨3156589,3471279⟩,
  ⟨3156540,3471236⟩,
  ⟨3156491,3471193⟩,
  ⟨3156443,3471150⟩,
  ⟨3156394,3471107⟩,
  ⟨3156345,3471064⟩,
  ⟨3156296,3471021⟩,
  ⟨3156247,3470978⟩,
  ⟨3156198,3470935⟩,
  ⟨3156150,3470892⟩,
  ⟨3156101,3470848⟩,
  ⟨3156052,3470805⟩,
  ⟨3156003,3470762⟩
]

theorem screenA109300Block12448_12480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12448 screenA109300Boundary12480 screenA109300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12448 screenA109300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12480_12512 : List CellEndpoint := [
  ⟨3155954,3470719⟩,
  ⟨3155905,3470676⟩,
  ⟨3155857,3470633⟩,
  ⟨3155808,3470590⟩,
  ⟨3155759,3470547⟩,
  ⟨3155710,3470504⟩,
  ⟨3155661,3470461⟩,
  ⟨3155613,3470418⟩,
  ⟨3155564,3470375⟩,
  ⟨3155515,3470332⟩,
  ⟨3155466,3470289⟩,
  ⟨3155417,3470246⟩,
  ⟨3155369,3470203⟩,
  ⟨3155320,3470160⟩,
  ⟨3155271,3470117⟩,
  ⟨3155222,3470074⟩,
  ⟨3155174,3470031⟩,
  ⟨3155125,3469988⟩,
  ⟨3155076,3469945⟩,
  ⟨3155027,3469902⟩,
  ⟨3154979,3469859⟩,
  ⟨3154930,3469816⟩,
  ⟨3154881,3469773⟩,
  ⟨3154832,3469730⟩,
  ⟨3154784,3469687⟩,
  ⟨3154735,3469644⟩,
  ⟨3154686,3469601⟩,
  ⟨3154637,3469558⟩,
  ⟨3154589,3469516⟩,
  ⟨3154540,3469473⟩,
  ⟨3154491,3469430⟩,
  ⟨3154442,3469387⟩
]

theorem screenA109300Block12480_12512 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12480 screenA109300Boundary12512 screenA109300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12480 screenA109300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12512_12544 : List CellEndpoint := [
  ⟨3154394,3469344⟩,
  ⟨3154345,3469301⟩,
  ⟨3154296,3469258⟩,
  ⟨3154248,3469215⟩,
  ⟨3154199,3469172⟩,
  ⟨3154150,3469129⟩,
  ⟨3154101,3469086⟩,
  ⟨3154053,3469043⟩,
  ⟨3154004,3469000⟩,
  ⟨3153955,3468957⟩,
  ⟨3153907,3468914⟩,
  ⟨3153858,3468872⟩,
  ⟨3153809,3468829⟩,
  ⟨3153761,3468786⟩,
  ⟨3153712,3468743⟩,
  ⟨3153663,3468700⟩,
  ⟨3153615,3468657⟩,
  ⟨3153566,3468614⟩,
  ⟨3153517,3468571⟩,
  ⟨3153469,3468528⟩,
  ⟨3153420,3468485⟩,
  ⟨3153371,3468443⟩,
  ⟨3153323,3468400⟩,
  ⟨3153274,3468357⟩,
  ⟨3153225,3468314⟩,
  ⟨3153177,3468271⟩,
  ⟨3153128,3468228⟩,
  ⟨3153079,3468185⟩,
  ⟨3153031,3468143⟩,
  ⟨3152982,3468100⟩,
  ⟨3152933,3468057⟩,
  ⟨3152885,3468014⟩
]

theorem screenA109300Block12512_12544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12512 screenA109300Boundary12544 screenA109300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12512 screenA109300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12544_12576 : List CellEndpoint := [
  ⟨3152836,3467971⟩,
  ⟨3152788,3467928⟩,
  ⟨3152739,3467885⟩,
  ⟨3152690,3467843⟩,
  ⟨3152642,3467800⟩,
  ⟨3152593,3467757⟩,
  ⟨3152544,3467714⟩,
  ⟨3152496,3467671⟩,
  ⟨3152447,3467628⟩,
  ⟨3152399,3467586⟩,
  ⟨3152350,3467543⟩,
  ⟨3152301,3467500⟩,
  ⟨3152253,3467457⟩,
  ⟨3152204,3467414⟩,
  ⟨3152156,3467372⟩,
  ⟨3152107,3467329⟩,
  ⟨3152058,3467286⟩,
  ⟨3152010,3467243⟩,
  ⟨3151961,3467200⟩,
  ⟨3151913,3467158⟩,
  ⟨3151864,3467115⟩,
  ⟨3151816,3467072⟩,
  ⟨3151767,3467029⟩,
  ⟨3151718,3466986⟩,
  ⟨3151670,3466944⟩,
  ⟨3151621,3466901⟩,
  ⟨3151573,3466858⟩,
  ⟨3151524,3466815⟩,
  ⟨3151476,3466773⟩,
  ⟨3151427,3466730⟩,
  ⟨3151379,3466687⟩,
  ⟨3151330,3466644⟩
]

theorem screenA109300Block12544_12576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12544 screenA109300Boundary12576 screenA109300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12544 screenA109300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12576_12608 : List CellEndpoint := [
  ⟨3151282,3466602⟩,
  ⟨3151233,3466559⟩,
  ⟨3151184,3466516⟩,
  ⟨3151136,3466473⟩,
  ⟨3151087,3466431⟩,
  ⟨3151039,3466388⟩,
  ⟨3150990,3466345⟩,
  ⟨3150942,3466302⟩,
  ⟨3150893,3466260⟩,
  ⟨3150845,3466217⟩,
  ⟨3150796,3466174⟩,
  ⟨3150748,3466131⟩,
  ⟨3150699,3466089⟩,
  ⟨3150651,3466046⟩,
  ⟨3150602,3466003⟩,
  ⟨3150554,3465961⟩,
  ⟨3150505,3465918⟩,
  ⟨3150457,3465875⟩,
  ⟨3150408,3465833⟩,
  ⟨3150360,3465790⟩,
  ⟨3150311,3465747⟩,
  ⟨3150263,3465704⟩,
  ⟨3150214,3465662⟩,
  ⟨3150166,3465619⟩,
  ⟨3150117,3465576⟩,
  ⟨3150069,3465534⟩,
  ⟨3150020,3465491⟩,
  ⟨3149972,3465448⟩,
  ⟨3149923,3465406⟩,
  ⟨3149875,3465363⟩,
  ⟨3149826,3465320⟩,
  ⟨3149778,3465278⟩
]

theorem screenA109300Block12576_12608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12576 screenA109300Boundary12608 screenA109300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12576 screenA109300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12608_12640 : List CellEndpoint := [
  ⟨3149730,3465235⟩,
  ⟨3149681,3465192⟩,
  ⟨3149633,3465150⟩,
  ⟨3149584,3465107⟩,
  ⟨3149536,3465064⟩,
  ⟨3149487,3465022⟩,
  ⟨3149439,3464979⟩,
  ⟨3149391,3464936⟩,
  ⟨3149342,3464894⟩,
  ⟨3149294,3464851⟩,
  ⟨3149245,3464809⟩,
  ⟨3149197,3464766⟩,
  ⟨3149148,3464723⟩,
  ⟨3149100,3464681⟩,
  ⟨3149052,3464638⟩,
  ⟨3149003,3464595⟩,
  ⟨3148955,3464553⟩,
  ⟨3148906,3464510⟩,
  ⟨3148858,3464468⟩,
  ⟨3148810,3464425⟩,
  ⟨3148761,3464382⟩,
  ⟨3148713,3464340⟩,
  ⟨3148664,3464297⟩,
  ⟨3148616,3464255⟩,
  ⟨3148568,3464212⟩,
  ⟨3148519,3464169⟩,
  ⟨3148471,3464127⟩,
  ⟨3148423,3464084⟩,
  ⟨3148374,3464042⟩,
  ⟨3148326,3463999⟩,
  ⟨3148277,3463957⟩,
  ⟨3148229,3463914⟩
]

theorem screenA109300Block12608_12640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12608 screenA109300Boundary12640 screenA109300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12608 screenA109300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12640_12672 : List CellEndpoint := [
  ⟨3148181,3463871⟩,
  ⟨3148132,3463829⟩,
  ⟨3148084,3463786⟩,
  ⟨3148036,3463744⟩,
  ⟨3147987,3463701⟩,
  ⟨3147939,3463659⟩,
  ⟨3147891,3463616⟩,
  ⟨3147842,3463574⟩,
  ⟨3147794,3463531⟩,
  ⟨3147746,3463488⟩,
  ⟨3147697,3463446⟩,
  ⟨3147649,3463403⟩,
  ⟨3147601,3463361⟩,
  ⟨3147552,3463318⟩,
  ⟨3147504,3463276⟩,
  ⟨3147456,3463233⟩,
  ⟨3147407,3463191⟩,
  ⟨3147359,3463148⟩,
  ⟨3147311,3463106⟩,
  ⟨3147262,3463063⟩,
  ⟨3147214,3463021⟩,
  ⟨3147166,3462978⟩,
  ⟨3147118,3462936⟩,
  ⟨3147069,3462893⟩,
  ⟨3147021,3462851⟩,
  ⟨3146973,3462808⟩,
  ⟨3146924,3462766⟩,
  ⟨3146876,3462723⟩,
  ⟨3146828,3462681⟩,
  ⟨3146780,3462638⟩,
  ⟨3146731,3462596⟩,
  ⟨3146683,3462553⟩
]

theorem screenA109300Block12640_12672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12640 screenA109300Boundary12672 screenA109300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12640 screenA109300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12672_12704 : List CellEndpoint := [
  ⟨3146635,3462511⟩,
  ⟨3146586,3462468⟩,
  ⟨3146538,3462426⟩,
  ⟨3146490,3462383⟩,
  ⟨3146442,3462341⟩,
  ⟨3146393,3462299⟩,
  ⟨3146345,3462256⟩,
  ⟨3146297,3462214⟩,
  ⟨3146249,3462171⟩,
  ⟨3146200,3462129⟩,
  ⟨3146152,3462086⟩,
  ⟨3146104,3462044⟩,
  ⟨3146056,3462001⟩,
  ⟨3146007,3461959⟩,
  ⟨3145959,3461917⟩,
  ⟨3145911,3461874⟩,
  ⟨3145863,3461832⟩,
  ⟨3145814,3461789⟩,
  ⟨3145766,3461747⟩,
  ⟨3145718,3461704⟩,
  ⟨3145670,3461662⟩,
  ⟨3145622,3461620⟩,
  ⟨3145573,3461577⟩,
  ⟨3145525,3461535⟩,
  ⟨3145477,3461492⟩,
  ⟨3145429,3461450⟩,
  ⟨3145381,3461408⟩,
  ⟨3145332,3461365⟩,
  ⟨3145284,3461323⟩,
  ⟨3145236,3461280⟩,
  ⟨3145188,3461238⟩,
  ⟨3145140,3461196⟩
]

theorem screenA109300Block12672_12704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12672 screenA109300Boundary12704 screenA109300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12672 screenA109300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12704_12736 : List CellEndpoint := [
  ⟨3145091,3461153⟩,
  ⟨3145043,3461111⟩,
  ⟨3144995,3461068⟩,
  ⟨3144947,3461026⟩,
  ⟨3144899,3460984⟩,
  ⟨3144851,3460941⟩,
  ⟨3144802,3460899⟩,
  ⟨3144754,3460857⟩,
  ⟨3144706,3460814⟩,
  ⟨3144658,3460772⟩,
  ⟨3144610,3460730⟩,
  ⟨3144562,3460687⟩,
  ⟨3144513,3460645⟩,
  ⟨3144465,3460603⟩,
  ⟨3144417,3460560⟩,
  ⟨3144369,3460518⟩,
  ⟨3144321,3460476⟩,
  ⟨3144273,3460433⟩,
  ⟨3144225,3460391⟩,
  ⟨3144176,3460349⟩,
  ⟨3144128,3460306⟩,
  ⟨3144080,3460264⟩,
  ⟨3144032,3460222⟩,
  ⟨3143984,3460179⟩,
  ⟨3143936,3460137⟩,
  ⟨3143888,3460095⟩,
  ⟨3143840,3460052⟩,
  ⟨3143792,3460010⟩,
  ⟨3143743,3459968⟩,
  ⟨3143695,3459925⟩,
  ⟨3143647,3459883⟩,
  ⟨3143599,3459841⟩
]

theorem screenA109300Block12704_12736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12704 screenA109300Boundary12736 screenA109300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12704 screenA109300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12736_12768 : List CellEndpoint := [
  ⟨3143551,3459799⟩,
  ⟨3143503,3459756⟩,
  ⟨3143455,3459714⟩,
  ⟨3143407,3459672⟩,
  ⟨3143359,3459629⟩,
  ⟨3143311,3459587⟩,
  ⟨3143263,3459545⟩,
  ⟨3143215,3459503⟩,
  ⟨3143166,3459460⟩,
  ⟨3143118,3459418⟩,
  ⟨3143070,3459376⟩,
  ⟨3143022,3459334⟩,
  ⟨3142974,3459291⟩,
  ⟨3142926,3459249⟩,
  ⟨3142878,3459207⟩,
  ⟨3142830,3459165⟩,
  ⟨3142782,3459122⟩,
  ⟨3142734,3459080⟩,
  ⟨3142686,3459038⟩,
  ⟨3142638,3458996⟩,
  ⟨3142590,3458953⟩,
  ⟨3142542,3458911⟩,
  ⟨3142494,3458869⟩,
  ⟨3142446,3458827⟩,
  ⟨3142398,3458784⟩,
  ⟨3142350,3458742⟩,
  ⟨3142302,3458700⟩,
  ⟨3142254,3458658⟩,
  ⟨3142206,3458616⟩,
  ⟨3142158,3458573⟩,
  ⟨3142110,3458531⟩,
  ⟨3142062,3458489⟩
]

theorem screenA109300Block12736_12768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12736 screenA109300Boundary12768 screenA109300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12736 screenA109300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12768_12800 : List CellEndpoint := [
  ⟨3142014,3458447⟩,
  ⟨3141966,3458405⟩,
  ⟨3141918,3458362⟩,
  ⟨3141870,3458320⟩,
  ⟨3141822,3458278⟩,
  ⟨3141774,3458236⟩,
  ⟨3141726,3458194⟩,
  ⟨3141678,3458152⟩,
  ⟨3141630,3458109⟩,
  ⟨3141582,3458067⟩,
  ⟨3141534,3458025⟩,
  ⟨3141486,3457983⟩,
  ⟨3141438,3457941⟩,
  ⟨3141390,3457898⟩,
  ⟨3141342,3457856⟩,
  ⟨3141294,3457814⟩,
  ⟨3141246,3457772⟩,
  ⟨3141198,3457730⟩,
  ⟨3141150,3457688⟩,
  ⟨3141102,3457646⟩,
  ⟨3141054,3457603⟩,
  ⟨3141006,3457561⟩,
  ⟨3140958,3457519⟩,
  ⟨3140910,3457477⟩,
  ⟨3140862,3457435⟩,
  ⟨3140814,3457393⟩,
  ⟨3140767,3457351⟩,
  ⟨3140719,3457309⟩,
  ⟨3140671,3457266⟩,
  ⟨3140623,3457224⟩,
  ⟨3140575,3457182⟩,
  ⟨3140527,3457140⟩
]

theorem screenA109300Block12768_12800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12768 screenA109300Boundary12800 screenA109300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 12768 screenA109300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows12288_12352 : List CellEndpoint := screenA109300Rows12288_12320++screenA109300Rows12320_12352
theorem screenA109300Block12288_12352 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary12352 screenA109300Rows12288_12352 :=
  screenA109300Block12288_12320.append screenA109300Block12320_12352

def screenA109300Rows12352_12416 : List CellEndpoint := screenA109300Rows12352_12384++screenA109300Rows12384_12416
theorem screenA109300Block12352_12416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12352 screenA109300Boundary12416 screenA109300Rows12352_12416 :=
  screenA109300Block12352_12384.append screenA109300Block12384_12416

def screenA109300Rows12288_12416 : List CellEndpoint := screenA109300Rows12288_12352++screenA109300Rows12352_12416
theorem screenA109300Block12288_12416 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary12416 screenA109300Rows12288_12416 :=
  screenA109300Block12288_12352.append screenA109300Block12352_12416

def screenA109300Rows12416_12480 : List CellEndpoint := screenA109300Rows12416_12448++screenA109300Rows12448_12480
theorem screenA109300Block12416_12480 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12416 screenA109300Boundary12480 screenA109300Rows12416_12480 :=
  screenA109300Block12416_12448.append screenA109300Block12448_12480

def screenA109300Rows12480_12544 : List CellEndpoint := screenA109300Rows12480_12512++screenA109300Rows12512_12544
theorem screenA109300Block12480_12544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12480 screenA109300Boundary12544 screenA109300Rows12480_12544 :=
  screenA109300Block12480_12512.append screenA109300Block12512_12544

def screenA109300Rows12416_12544 : List CellEndpoint := screenA109300Rows12416_12480++screenA109300Rows12480_12544
theorem screenA109300Block12416_12544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12416 screenA109300Boundary12544 screenA109300Rows12416_12544 :=
  screenA109300Block12416_12480.append screenA109300Block12480_12544

def screenA109300Rows12288_12544 : List CellEndpoint := screenA109300Rows12288_12416++screenA109300Rows12416_12544
theorem screenA109300Block12288_12544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary12544 screenA109300Rows12288_12544 :=
  screenA109300Block12288_12416.append screenA109300Block12416_12544

def screenA109300Rows12544_12608 : List CellEndpoint := screenA109300Rows12544_12576++screenA109300Rows12576_12608
theorem screenA109300Block12544_12608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12544 screenA109300Boundary12608 screenA109300Rows12544_12608 :=
  screenA109300Block12544_12576.append screenA109300Block12576_12608

def screenA109300Rows12608_12672 : List CellEndpoint := screenA109300Rows12608_12640++screenA109300Rows12640_12672
theorem screenA109300Block12608_12672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12608 screenA109300Boundary12672 screenA109300Rows12608_12672 :=
  screenA109300Block12608_12640.append screenA109300Block12640_12672

def screenA109300Rows12544_12672 : List CellEndpoint := screenA109300Rows12544_12608++screenA109300Rows12608_12672
theorem screenA109300Block12544_12672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12544 screenA109300Boundary12672 screenA109300Rows12544_12672 :=
  screenA109300Block12544_12608.append screenA109300Block12608_12672

def screenA109300Rows12672_12736 : List CellEndpoint := screenA109300Rows12672_12704++screenA109300Rows12704_12736
theorem screenA109300Block12672_12736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12672 screenA109300Boundary12736 screenA109300Rows12672_12736 :=
  screenA109300Block12672_12704.append screenA109300Block12704_12736

def screenA109300Rows12736_12800 : List CellEndpoint := screenA109300Rows12736_12768++screenA109300Rows12768_12800
theorem screenA109300Block12736_12800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12736 screenA109300Boundary12800 screenA109300Rows12736_12800 :=
  screenA109300Block12736_12768.append screenA109300Block12768_12800

def screenA109300Rows12672_12800 : List CellEndpoint := screenA109300Rows12672_12736++screenA109300Rows12736_12800
theorem screenA109300Block12672_12800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12672 screenA109300Boundary12800 screenA109300Rows12672_12800 :=
  screenA109300Block12672_12736.append screenA109300Block12736_12800

def screenA109300Rows12544_12800 : List CellEndpoint := screenA109300Rows12544_12672++screenA109300Rows12672_12800
theorem screenA109300Block12544_12800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12544 screenA109300Boundary12800 screenA109300Rows12544_12800 :=
  screenA109300Block12544_12672.append screenA109300Block12672_12800

def screenA109300Rows12288_12800 : List CellEndpoint := screenA109300Rows12288_12544++screenA109300Rows12544_12800
theorem screenA109300Block12288_12800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary12288 screenA109300Boundary12800 screenA109300Rows12288_12800 :=
  screenA109300Block12288_12544.append screenA109300Block12544_12800

end V8.RealModel.ScreenGrid
