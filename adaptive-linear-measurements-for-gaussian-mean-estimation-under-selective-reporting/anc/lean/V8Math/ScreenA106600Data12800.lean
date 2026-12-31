import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows12800_12832 : List CellEndpoint := [
  ⟨3132798,3450355⟩,
  ⟨3132750,3450313⟩,
  ⟨3132702,3450271⟩,
  ⟨3132654,3450229⟩,
  ⟨3132606,3450186⟩,
  ⟨3132558,3450144⟩,
  ⟨3132510,3450102⟩,
  ⟨3132462,3450060⟩,
  ⟨3132414,3450018⟩,
  ⟨3132366,3449976⟩,
  ⟨3132318,3449933⟩,
  ⟨3132270,3449891⟩,
  ⟨3132222,3449849⟩,
  ⟨3132173,3449807⟩,
  ⟨3132125,3449765⟩,
  ⟨3132077,3449723⟩,
  ⟨3132029,3449681⟩,
  ⟨3131981,3449638⟩,
  ⟨3131933,3449596⟩,
  ⟨3131885,3449554⟩,
  ⟨3131837,3449512⟩,
  ⟨3131789,3449470⟩,
  ⟨3131741,3449428⟩,
  ⟨3131693,3449386⟩,
  ⟨3131645,3449344⟩,
  ⟨3131597,3449302⟩,
  ⟨3131549,3449259⟩,
  ⟨3131501,3449217⟩,
  ⟨3131453,3449175⟩,
  ⟨3131405,3449133⟩,
  ⟨3131357,3449091⟩,
  ⟨3131309,3449049⟩
]

theorem screenA106600Block12800_12832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12800 screenA106600Boundary12832 screenA106600Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12800 screenA106600Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12832_12864 : List CellEndpoint := [
  ⟨3131261,3449007⟩,
  ⟨3131213,3448965⟩,
  ⟨3131165,3448923⟩,
  ⟨3131117,3448881⟩,
  ⟨3131069,3448839⟩,
  ⟨3131021,3448796⟩,
  ⟨3130973,3448754⟩,
  ⟨3130925,3448712⟩,
  ⟨3130877,3448670⟩,
  ⟨3130829,3448628⟩,
  ⟨3130781,3448586⟩,
  ⟨3130733,3448544⟩,
  ⟨3130686,3448502⟩,
  ⟨3130638,3448460⟩,
  ⟨3130590,3448418⟩,
  ⟨3130542,3448376⟩,
  ⟨3130494,3448334⟩,
  ⟨3130446,3448292⟩,
  ⟨3130398,3448250⟩,
  ⟨3130350,3448208⟩,
  ⟨3130302,3448166⟩,
  ⟨3130254,3448124⟩,
  ⟨3130206,3448082⟩,
  ⟨3130158,3448040⟩,
  ⟨3130110,3447998⟩,
  ⟨3130062,3447956⟩,
  ⟨3130014,3447914⟩,
  ⟨3129966,3447872⟩,
  ⟨3129919,3447830⟩,
  ⟨3129871,3447788⟩,
  ⟨3129823,3447746⟩,
  ⟨3129775,3447704⟩
]

theorem screenA106600Block12832_12864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12832 screenA106600Boundary12864 screenA106600Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12832 screenA106600Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12864_12896 : List CellEndpoint := [
  ⟨3129727,3447662⟩,
  ⟨3129679,3447620⟩,
  ⟨3129631,3447578⟩,
  ⟨3129583,3447536⟩,
  ⟨3129535,3447494⟩,
  ⟨3129487,3447452⟩,
  ⟨3129440,3447410⟩,
  ⟨3129392,3447368⟩,
  ⟨3129344,3447326⟩,
  ⟨3129296,3447284⟩,
  ⟨3129248,3447242⟩,
  ⟨3129200,3447200⟩,
  ⟨3129152,3447158⟩,
  ⟨3129104,3447116⟩,
  ⟨3129057,3447074⟩,
  ⟨3129009,3447032⟩,
  ⟨3128961,3446990⟩,
  ⟨3128913,3446948⟩,
  ⟨3128865,3446906⟩,
  ⟨3128817,3446864⟩,
  ⟨3128769,3446822⟩,
  ⟨3128722,3446780⟩,
  ⟨3128674,3446738⟩,
  ⟨3128626,3446696⟩,
  ⟨3128578,3446654⟩,
  ⟨3128530,3446612⟩,
  ⟨3128482,3446571⟩,
  ⟨3128434,3446529⟩,
  ⟨3128387,3446487⟩,
  ⟨3128339,3446445⟩,
  ⟨3128291,3446403⟩,
  ⟨3128243,3446361⟩
]

theorem screenA106600Block12864_12896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12864 screenA106600Boundary12896 screenA106600Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12864 screenA106600Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12896_12928 : List CellEndpoint := [
  ⟨3128195,3446319⟩,
  ⟨3128148,3446277⟩,
  ⟨3128100,3446235⟩,
  ⟨3128052,3446193⟩,
  ⟨3128004,3446151⟩,
  ⟨3127956,3446110⟩,
  ⟨3127908,3446068⟩,
  ⟨3127861,3446026⟩,
  ⟨3127813,3445984⟩,
  ⟨3127765,3445942⟩,
  ⟨3127717,3445900⟩,
  ⟨3127669,3445858⟩,
  ⟨3127622,3445816⟩,
  ⟨3127574,3445775⟩,
  ⟨3127526,3445733⟩,
  ⟨3127478,3445691⟩,
  ⟨3127431,3445649⟩,
  ⟨3127383,3445607⟩,
  ⟨3127335,3445565⟩,
  ⟨3127287,3445523⟩,
  ⟨3127239,3445481⟩,
  ⟨3127192,3445440⟩,
  ⟨3127144,3445398⟩,
  ⟨3127096,3445356⟩,
  ⟨3127048,3445314⟩,
  ⟨3127001,3445272⟩,
  ⟨3126953,3445230⟩,
  ⟨3126905,3445189⟩,
  ⟨3126857,3445147⟩,
  ⟨3126810,3445105⟩,
  ⟨3126762,3445063⟩,
  ⟨3126714,3445021⟩
]

theorem screenA106600Block12896_12928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12896 screenA106600Boundary12928 screenA106600Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12896 screenA106600Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12928_12960 : List CellEndpoint := [
  ⟨3126667,3444979⟩,
  ⟨3126619,3444938⟩,
  ⟨3126571,3444896⟩,
  ⟨3126523,3444854⟩,
  ⟨3126476,3444812⟩,
  ⟨3126428,3444770⟩,
  ⟨3126380,3444729⟩,
  ⟨3126333,3444687⟩,
  ⟨3126285,3444645⟩,
  ⟨3126237,3444603⟩,
  ⟨3126189,3444561⟩,
  ⟨3126142,3444520⟩,
  ⟨3126094,3444478⟩,
  ⟨3126046,3444436⟩,
  ⟨3125999,3444394⟩,
  ⟨3125951,3444353⟩,
  ⟨3125903,3444311⟩,
  ⟨3125856,3444269⟩,
  ⟨3125808,3444227⟩,
  ⟨3125760,3444185⟩,
  ⟨3125712,3444144⟩,
  ⟨3125665,3444102⟩,
  ⟨3125617,3444060⟩,
  ⟨3125569,3444018⟩,
  ⟨3125522,3443977⟩,
  ⟨3125474,3443935⟩,
  ⟨3125426,3443893⟩,
  ⟨3125379,3443851⟩,
  ⟨3125331,3443810⟩,
  ⟨3125283,3443768⟩,
  ⟨3125236,3443726⟩,
  ⟨3125188,3443685⟩
]

theorem screenA106600Block12928_12960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12928 screenA106600Boundary12960 screenA106600Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12928 screenA106600Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12960_12992 : List CellEndpoint := [
  ⟨3125140,3443643⟩,
  ⟨3125093,3443601⟩,
  ⟨3125045,3443559⟩,
  ⟨3124998,3443518⟩,
  ⟨3124950,3443476⟩,
  ⟨3124902,3443434⟩,
  ⟨3124855,3443392⟩,
  ⟨3124807,3443351⟩,
  ⟨3124759,3443309⟩,
  ⟨3124712,3443267⟩,
  ⟨3124664,3443226⟩,
  ⟨3124617,3443184⟩,
  ⟨3124569,3443142⟩,
  ⟨3124521,3443101⟩,
  ⟨3124474,3443059⟩,
  ⟨3124426,3443017⟩,
  ⟨3124378,3442975⟩,
  ⟨3124331,3442934⟩,
  ⟨3124283,3442892⟩,
  ⟨3124236,3442850⟩,
  ⟨3124188,3442809⟩,
  ⟨3124141,3442767⟩,
  ⟨3124093,3442725⟩,
  ⟨3124045,3442684⟩,
  ⟨3123998,3442642⟩,
  ⟨3123950,3442600⟩,
  ⟨3123903,3442559⟩,
  ⟨3123855,3442517⟩,
  ⟨3123807,3442475⟩,
  ⟨3123760,3442434⟩,
  ⟨3123712,3442392⟩,
  ⟨3123665,3442351⟩
]

theorem screenA106600Block12960_12992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12960 screenA106600Boundary12992 screenA106600Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12960 screenA106600Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12992_13024 : List CellEndpoint := [
  ⟨3123617,3442309⟩,
  ⟨3123570,3442267⟩,
  ⟨3123522,3442226⟩,
  ⟨3123475,3442184⟩,
  ⟨3123427,3442142⟩,
  ⟨3123379,3442101⟩,
  ⟨3123332,3442059⟩,
  ⟨3123284,3442018⟩,
  ⟨3123237,3441976⟩,
  ⟨3123189,3441934⟩,
  ⟨3123142,3441893⟩,
  ⟨3123094,3441851⟩,
  ⟨3123047,3441809⟩,
  ⟨3122999,3441768⟩,
  ⟨3122952,3441726⟩,
  ⟨3122904,3441685⟩,
  ⟨3122856,3441643⟩,
  ⟨3122809,3441601⟩,
  ⟨3122761,3441560⟩,
  ⟨3122714,3441518⟩,
  ⟨3122666,3441477⟩,
  ⟨3122619,3441435⟩,
  ⟨3122571,3441394⟩,
  ⟨3122524,3441352⟩,
  ⟨3122476,3441310⟩,
  ⟨3122429,3441269⟩,
  ⟨3122381,3441227⟩,
  ⟨3122334,3441186⟩,
  ⟨3122286,3441144⟩,
  ⟨3122239,3441103⟩,
  ⟨3122191,3441061⟩,
  ⟨3122144,3441019⟩
]

theorem screenA106600Block12992_13024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12992 screenA106600Boundary13024 screenA106600Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 12992 screenA106600Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13024_13056 : List CellEndpoint := [
  ⟨3122096,3440978⟩,
  ⟨3122049,3440936⟩,
  ⟨3122002,3440895⟩,
  ⟨3121954,3440853⟩,
  ⟨3121907,3440812⟩,
  ⟨3121859,3440770⟩,
  ⟨3121812,3440729⟩,
  ⟨3121764,3440687⟩,
  ⟨3121717,3440646⟩,
  ⟨3121669,3440604⟩,
  ⟨3121622,3440563⟩,
  ⟨3121574,3440521⟩,
  ⟨3121527,3440479⟩,
  ⟨3121480,3440438⟩,
  ⟨3121432,3440396⟩,
  ⟨3121385,3440355⟩,
  ⟨3121337,3440313⟩,
  ⟨3121290,3440272⟩,
  ⟨3121242,3440230⟩,
  ⟨3121195,3440189⟩,
  ⟨3121148,3440147⟩,
  ⟨3121100,3440106⟩,
  ⟨3121053,3440064⟩,
  ⟨3121005,3440023⟩,
  ⟨3120958,3439981⟩,
  ⟨3120910,3439940⟩,
  ⟨3120863,3439898⟩,
  ⟨3120816,3439857⟩,
  ⟨3120768,3439816⟩,
  ⟨3120721,3439774⟩,
  ⟨3120673,3439733⟩,
  ⟨3120626,3439691⟩
]

theorem screenA106600Block13024_13056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13024 screenA106600Boundary13056 screenA106600Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13024 screenA106600Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13056_13088 : List CellEndpoint := [
  ⟨3120579,3439650⟩,
  ⟨3120531,3439608⟩,
  ⟨3120484,3439567⟩,
  ⟨3120436,3439525⟩,
  ⟨3120389,3439484⟩,
  ⟨3120342,3439442⟩,
  ⟨3120294,3439401⟩,
  ⟨3120247,3439359⟩,
  ⟨3120200,3439318⟩,
  ⟨3120152,3439277⟩,
  ⟨3120105,3439235⟩,
  ⟨3120057,3439194⟩,
  ⟨3120010,3439152⟩,
  ⟨3119963,3439111⟩,
  ⟨3119915,3439069⟩,
  ⟨3119868,3439028⟩,
  ⟨3119821,3438987⟩,
  ⟨3119773,3438945⟩,
  ⟨3119726,3438904⟩,
  ⟨3119679,3438862⟩,
  ⟨3119631,3438821⟩,
  ⟨3119584,3438780⟩,
  ⟨3119537,3438738⟩,
  ⟨3119489,3438697⟩,
  ⟨3119442,3438655⟩,
  ⟨3119395,3438614⟩,
  ⟨3119347,3438573⟩,
  ⟨3119300,3438531⟩,
  ⟨3119253,3438490⟩,
  ⟨3119205,3438448⟩,
  ⟨3119158,3438407⟩,
  ⟨3119111,3438366⟩
]

theorem screenA106600Block13056_13088 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13056 screenA106600Boundary13088 screenA106600Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13056 screenA106600Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13088_13120 : List CellEndpoint := [
  ⟨3119063,3438324⟩,
  ⟨3119016,3438283⟩,
  ⟨3118969,3438241⟩,
  ⟨3118922,3438200⟩,
  ⟨3118874,3438159⟩,
  ⟨3118827,3438117⟩,
  ⟨3118780,3438076⟩,
  ⟨3118732,3438035⟩,
  ⟨3118685,3437993⟩,
  ⟨3118638,3437952⟩,
  ⟨3118591,3437911⟩,
  ⟨3118543,3437869⟩,
  ⟨3118496,3437828⟩,
  ⟨3118449,3437787⟩,
  ⟨3118401,3437745⟩,
  ⟨3118354,3437704⟩,
  ⟨3118307,3437663⟩,
  ⟨3118260,3437621⟩,
  ⟨3118212,3437580⟩,
  ⟨3118165,3437539⟩,
  ⟨3118118,3437497⟩,
  ⟨3118071,3437456⟩,
  ⟨3118023,3437415⟩,
  ⟨3117976,3437373⟩,
  ⟨3117929,3437332⟩,
  ⟨3117882,3437291⟩,
  ⟨3117834,3437249⟩,
  ⟨3117787,3437208⟩,
  ⟨3117740,3437167⟩,
  ⟨3117693,3437125⟩,
  ⟨3117645,3437084⟩,
  ⟨3117598,3437043⟩
]

theorem screenA106600Block13088_13120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13088 screenA106600Boundary13120 screenA106600Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13088 screenA106600Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13120_13152 : List CellEndpoint := [
  ⟨3117551,3437002⟩,
  ⟨3117504,3436960⟩,
  ⟨3117457,3436919⟩,
  ⟨3117409,3436878⟩,
  ⟨3117362,3436836⟩,
  ⟨3117315,3436795⟩,
  ⟨3117268,3436754⟩,
  ⟨3117220,3436713⟩,
  ⟨3117173,3436671⟩,
  ⟨3117126,3436630⟩,
  ⟨3117079,3436589⟩,
  ⟨3117032,3436548⟩,
  ⟨3116984,3436506⟩,
  ⟨3116937,3436465⟩,
  ⟨3116890,3436424⟩,
  ⟨3116843,3436383⟩,
  ⟨3116796,3436341⟩,
  ⟨3116748,3436300⟩,
  ⟨3116701,3436259⟩,
  ⟨3116654,3436218⟩,
  ⟨3116607,3436176⟩,
  ⟨3116560,3436135⟩,
  ⟨3116513,3436094⟩,
  ⟨3116465,3436053⟩,
  ⟨3116418,3436011⟩,
  ⟨3116371,3435970⟩,
  ⟨3116324,3435929⟩,
  ⟨3116277,3435888⟩,
  ⟨3116230,3435847⟩,
  ⟨3116182,3435805⟩,
  ⟨3116135,3435764⟩,
  ⟨3116088,3435723⟩
]

theorem screenA106600Block13120_13152 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13120 screenA106600Boundary13152 screenA106600Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13120 screenA106600Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13152_13184 : List CellEndpoint := [
  ⟨3116041,3435682⟩,
  ⟨3115994,3435641⟩,
  ⟨3115947,3435599⟩,
  ⟨3115900,3435558⟩,
  ⟨3115853,3435517⟩,
  ⟨3115805,3435476⟩,
  ⟨3115758,3435435⟩,
  ⟨3115711,3435393⟩,
  ⟨3115664,3435352⟩,
  ⟨3115617,3435311⟩,
  ⟨3115570,3435270⟩,
  ⟨3115523,3435229⟩,
  ⟨3115476,3435188⟩,
  ⟨3115428,3435146⟩,
  ⟨3115381,3435105⟩,
  ⟨3115334,3435064⟩,
  ⟨3115287,3435023⟩,
  ⟨3115240,3434982⟩,
  ⟨3115193,3434941⟩,
  ⟨3115146,3434899⟩,
  ⟨3115099,3434858⟩,
  ⟨3115052,3434817⟩,
  ⟨3115005,3434776⟩,
  ⟨3114957,3434735⟩,
  ⟨3114910,3434694⟩,
  ⟨3114863,3434653⟩,
  ⟨3114816,3434611⟩,
  ⟨3114769,3434570⟩,
  ⟨3114722,3434529⟩,
  ⟨3114675,3434488⟩,
  ⟨3114628,3434447⟩,
  ⟨3114581,3434406⟩
]

theorem screenA106600Block13152_13184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13152 screenA106600Boundary13184 screenA106600Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13152 screenA106600Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13184_13216 : List CellEndpoint := [
  ⟨3114534,3434365⟩,
  ⟨3114487,3434324⟩,
  ⟨3114440,3434282⟩,
  ⟨3114393,3434241⟩,
  ⟨3114346,3434200⟩,
  ⟨3114299,3434159⟩,
  ⟨3114251,3434118⟩,
  ⟨3114204,3434077⟩,
  ⟨3114157,3434036⟩,
  ⟨3114110,3433995⟩,
  ⟨3114063,3433954⟩,
  ⟨3114016,3433913⟩,
  ⟨3113969,3433871⟩,
  ⟨3113922,3433830⟩,
  ⟨3113875,3433789⟩,
  ⟨3113828,3433748⟩,
  ⟨3113781,3433707⟩,
  ⟨3113734,3433666⟩,
  ⟨3113687,3433625⟩,
  ⟨3113640,3433584⟩,
  ⟨3113593,3433543⟩,
  ⟨3113546,3433502⟩,
  ⟨3113499,3433461⟩,
  ⟨3113452,3433420⟩,
  ⟨3113405,3433379⟩,
  ⟨3113358,3433338⟩,
  ⟨3113311,3433297⟩,
  ⟨3113264,3433256⟩,
  ⟨3113217,3433214⟩,
  ⟨3113170,3433173⟩,
  ⟨3113123,3433132⟩,
  ⟨3113076,3433091⟩
]

theorem screenA106600Block13184_13216 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13184 screenA106600Boundary13216 screenA106600Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13184 screenA106600Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13216_13248 : List CellEndpoint := [
  ⟨3113029,3433050⟩,
  ⟨3112982,3433009⟩,
  ⟨3112935,3432968⟩,
  ⟨3112888,3432927⟩,
  ⟨3112841,3432886⟩,
  ⟨3112794,3432845⟩,
  ⟨3112747,3432804⟩,
  ⟨3112701,3432763⟩,
  ⟨3112654,3432722⟩,
  ⟨3112607,3432681⟩,
  ⟨3112560,3432640⟩,
  ⟨3112513,3432599⟩,
  ⟨3112466,3432558⟩,
  ⟨3112419,3432517⟩,
  ⟨3112372,3432476⟩,
  ⟨3112325,3432435⟩,
  ⟨3112278,3432394⟩,
  ⟨3112231,3432353⟩,
  ⟨3112184,3432312⟩,
  ⟨3112137,3432271⟩,
  ⟨3112090,3432230⟩,
  ⟨3112043,3432189⟩,
  ⟨3111996,3432148⟩,
  ⟨3111950,3432107⟩,
  ⟨3111903,3432066⟩,
  ⟨3111856,3432025⟩,
  ⟨3111809,3431984⟩,
  ⟨3111762,3431943⟩,
  ⟨3111715,3431903⟩,
  ⟨3111668,3431862⟩,
  ⟨3111621,3431821⟩,
  ⟨3111574,3431780⟩
]

theorem screenA106600Block13216_13248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13216 screenA106600Boundary13248 screenA106600Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13216 screenA106600Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13248_13280 : List CellEndpoint := [
  ⟨3111527,3431739⟩,
  ⟨3111481,3431698⟩,
  ⟨3111434,3431657⟩,
  ⟨3111387,3431616⟩,
  ⟨3111340,3431575⟩,
  ⟨3111293,3431534⟩,
  ⟨3111246,3431493⟩,
  ⟨3111199,3431452⟩,
  ⟨3111152,3431411⟩,
  ⟨3111106,3431370⟩,
  ⟨3111059,3431329⟩,
  ⟨3111012,3431288⟩,
  ⟨3110965,3431248⟩,
  ⟨3110918,3431207⟩,
  ⟨3110871,3431166⟩,
  ⟨3110824,3431125⟩,
  ⟨3110778,3431084⟩,
  ⟨3110731,3431043⟩,
  ⟨3110684,3431002⟩,
  ⟨3110637,3430961⟩,
  ⟨3110590,3430920⟩,
  ⟨3110543,3430879⟩,
  ⟨3110496,3430839⟩,
  ⟨3110450,3430798⟩,
  ⟨3110403,3430757⟩,
  ⟨3110356,3430716⟩,
  ⟨3110309,3430675⟩,
  ⟨3110262,3430634⟩,
  ⟨3110215,3430593⟩,
  ⟨3110169,3430552⟩,
  ⟨3110122,3430512⟩,
  ⟨3110075,3430471⟩
]

theorem screenA106600Block13248_13280 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13248 screenA106600Boundary13280 screenA106600Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13248 screenA106600Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows13280_13312 : List CellEndpoint := [
  ⟨3110028,3430430⟩,
  ⟨3109981,3430389⟩,
  ⟨3109934,3430348⟩,
  ⟨3109888,3430307⟩,
  ⟨3109841,3430266⟩,
  ⟨3109794,3430226⟩,
  ⟨3109747,3430185⟩,
  ⟨3109700,3430144⟩,
  ⟨3109654,3430103⟩,
  ⟨3109607,3430062⟩,
  ⟨3109560,3430021⟩,
  ⟨3109513,3429981⟩,
  ⟨3109466,3429940⟩,
  ⟨3109420,3429899⟩,
  ⟨3109373,3429858⟩,
  ⟨3109326,3429817⟩,
  ⟨3109279,3429776⟩,
  ⟨3109233,3429736⟩,
  ⟨3109186,3429695⟩,
  ⟨3109139,3429654⟩,
  ⟨3109092,3429613⟩,
  ⟨3109045,3429572⟩,
  ⟨3108999,3429532⟩,
  ⟨3108952,3429491⟩,
  ⟨3108905,3429450⟩,
  ⟨3108858,3429409⟩,
  ⟨3108812,3429368⟩,
  ⟨3108765,3429328⟩,
  ⟨3108718,3429287⟩,
  ⟨3108671,3429246⟩,
  ⟨3108625,3429205⟩,
  ⟨3108578,3429164⟩
]

theorem screenA106600Block13280_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13280 screenA106600Boundary13312 screenA106600Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 13280 screenA106600Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows12800_12864 : List CellEndpoint := screenA106600Rows12800_12832++screenA106600Rows12832_12864
theorem screenA106600Block12800_12864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12800 screenA106600Boundary12864 screenA106600Rows12800_12864 :=
  screenA106600Block12800_12832.append screenA106600Block12832_12864

def screenA106600Rows12864_12928 : List CellEndpoint := screenA106600Rows12864_12896++screenA106600Rows12896_12928
theorem screenA106600Block12864_12928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12864 screenA106600Boundary12928 screenA106600Rows12864_12928 :=
  screenA106600Block12864_12896.append screenA106600Block12896_12928

def screenA106600Rows12800_12928 : List CellEndpoint := screenA106600Rows12800_12864++screenA106600Rows12864_12928
theorem screenA106600Block12800_12928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12800 screenA106600Boundary12928 screenA106600Rows12800_12928 :=
  screenA106600Block12800_12864.append screenA106600Block12864_12928

def screenA106600Rows12928_12992 : List CellEndpoint := screenA106600Rows12928_12960++screenA106600Rows12960_12992
theorem screenA106600Block12928_12992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12928 screenA106600Boundary12992 screenA106600Rows12928_12992 :=
  screenA106600Block12928_12960.append screenA106600Block12960_12992

def screenA106600Rows12992_13056 : List CellEndpoint := screenA106600Rows12992_13024++screenA106600Rows13024_13056
theorem screenA106600Block12992_13056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12992 screenA106600Boundary13056 screenA106600Rows12992_13056 :=
  screenA106600Block12992_13024.append screenA106600Block13024_13056

def screenA106600Rows12928_13056 : List CellEndpoint := screenA106600Rows12928_12992++screenA106600Rows12992_13056
theorem screenA106600Block12928_13056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12928 screenA106600Boundary13056 screenA106600Rows12928_13056 :=
  screenA106600Block12928_12992.append screenA106600Block12992_13056

def screenA106600Rows12800_13056 : List CellEndpoint := screenA106600Rows12800_12928++screenA106600Rows12928_13056
theorem screenA106600Block12800_13056 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12800 screenA106600Boundary13056 screenA106600Rows12800_13056 :=
  screenA106600Block12800_12928.append screenA106600Block12928_13056

def screenA106600Rows13056_13120 : List CellEndpoint := screenA106600Rows13056_13088++screenA106600Rows13088_13120
theorem screenA106600Block13056_13120 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13056 screenA106600Boundary13120 screenA106600Rows13056_13120 :=
  screenA106600Block13056_13088.append screenA106600Block13088_13120

def screenA106600Rows13120_13184 : List CellEndpoint := screenA106600Rows13120_13152++screenA106600Rows13152_13184
theorem screenA106600Block13120_13184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13120 screenA106600Boundary13184 screenA106600Rows13120_13184 :=
  screenA106600Block13120_13152.append screenA106600Block13152_13184

def screenA106600Rows13056_13184 : List CellEndpoint := screenA106600Rows13056_13120++screenA106600Rows13120_13184
theorem screenA106600Block13056_13184 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13056 screenA106600Boundary13184 screenA106600Rows13056_13184 :=
  screenA106600Block13056_13120.append screenA106600Block13120_13184

def screenA106600Rows13184_13248 : List CellEndpoint := screenA106600Rows13184_13216++screenA106600Rows13216_13248
theorem screenA106600Block13184_13248 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13184 screenA106600Boundary13248 screenA106600Rows13184_13248 :=
  screenA106600Block13184_13216.append screenA106600Block13216_13248

def screenA106600Rows13248_13312 : List CellEndpoint := screenA106600Rows13248_13280++screenA106600Rows13280_13312
theorem screenA106600Block13248_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13248 screenA106600Boundary13312 screenA106600Rows13248_13312 :=
  screenA106600Block13248_13280.append screenA106600Block13280_13312

def screenA106600Rows13184_13312 : List CellEndpoint := screenA106600Rows13184_13248++screenA106600Rows13248_13312
theorem screenA106600Block13184_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13184 screenA106600Boundary13312 screenA106600Rows13184_13312 :=
  screenA106600Block13184_13248.append screenA106600Block13248_13312

def screenA106600Rows13056_13312 : List CellEndpoint := screenA106600Rows13056_13184++screenA106600Rows13184_13312
theorem screenA106600Block13056_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary13056 screenA106600Boundary13312 screenA106600Rows13056_13312 :=
  screenA106600Block13056_13184.append screenA106600Block13184_13312

def screenA106600Rows12800_13312 : List CellEndpoint := screenA106600Rows12800_13056++screenA106600Rows13056_13312
theorem screenA106600Block12800_13312 : GridCertificateBlock screenA106600Parameters screenA106600Boundary12800 screenA106600Boundary13312 screenA106600Rows12800_13312 :=
  screenA106600Block12800_13056.append screenA106600Block13056_13312

end V8.RealModel.ScreenGrid
