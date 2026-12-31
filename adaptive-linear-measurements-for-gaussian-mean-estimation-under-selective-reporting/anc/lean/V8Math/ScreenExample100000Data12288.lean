import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows12288_12320 : List CellEndpoint := [
  ⟨3137795,3454742⟩,
  ⟨3137745,3454698⟩,
  ⟨3137695,3454654⟩,
  ⟨3137645,3454610⟩,
  ⟨3137595,3454567⟩,
  ⟨3137545,3454523⟩,
  ⟨3137495,3454479⟩,
  ⟨3137445,3454435⟩,
  ⟨3137395,3454391⟩,
  ⟨3137345,3454347⟩,
  ⟨3137295,3454303⟩,
  ⟨3137245,3454260⟩,
  ⟨3137195,3454216⟩,
  ⟨3137145,3454172⟩,
  ⟨3137095,3454128⟩,
  ⟨3137046,3454084⟩,
  ⟨3136996,3454040⟩,
  ⟨3136946,3453996⟩,
  ⟨3136896,3453953⟩,
  ⟨3136846,3453909⟩,
  ⟨3136796,3453865⟩,
  ⟨3136746,3453821⟩,
  ⟨3136696,3453777⟩,
  ⟨3136646,3453734⟩,
  ⟨3136596,3453690⟩,
  ⟨3136546,3453646⟩,
  ⟨3136497,3453602⟩,
  ⟨3136447,3453558⟩,
  ⟨3136397,3453514⟩,
  ⟨3136347,3453471⟩,
  ⟨3136297,3453427⟩,
  ⟨3136247,3453383⟩
]

theorem screenExample100000Block12288_12320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12288 screenExample100000Boundary12320 screenExample100000Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12288 screenExample100000Rows12288_12320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12320_12352 : List CellEndpoint := [
  ⟨3136197,3453339⟩,
  ⟨3136147,3453296⟩,
  ⟨3136098,3453252⟩,
  ⟨3136048,3453208⟩,
  ⟨3135998,3453164⟩,
  ⟨3135948,3453120⟩,
  ⟨3135898,3453077⟩,
  ⟨3135848,3453033⟩,
  ⟨3135798,3452989⟩,
  ⟨3135749,3452945⟩,
  ⟨3135699,3452902⟩,
  ⟨3135649,3452858⟩,
  ⟨3135599,3452814⟩,
  ⟨3135549,3452770⟩,
  ⟨3135499,3452727⟩,
  ⟨3135450,3452683⟩,
  ⟨3135400,3452639⟩,
  ⟨3135350,3452595⟩,
  ⟨3135300,3452552⟩,
  ⟨3135250,3452508⟩,
  ⟨3135200,3452464⟩,
  ⟨3135151,3452420⟩,
  ⟨3135101,3452377⟩,
  ⟨3135051,3452333⟩,
  ⟨3135001,3452289⟩,
  ⟨3134951,3452246⟩,
  ⟨3134902,3452202⟩,
  ⟨3134852,3452158⟩,
  ⟨3134802,3452114⟩,
  ⟨3134752,3452071⟩,
  ⟨3134702,3452027⟩,
  ⟨3134653,3451983⟩
]

theorem screenExample100000Block12320_12352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12320 screenExample100000Boundary12352 screenExample100000Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12320 screenExample100000Rows12320_12352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12352_12384 : List CellEndpoint := [
  ⟨3134603,3451940⟩,
  ⟨3134553,3451896⟩,
  ⟨3134503,3451852⟩,
  ⟨3134453,3451809⟩,
  ⟨3134404,3451765⟩,
  ⟨3134354,3451721⟩,
  ⟨3134304,3451678⟩,
  ⟨3134254,3451634⟩,
  ⟨3134205,3451590⟩,
  ⟨3134155,3451547⟩,
  ⟨3134105,3451503⟩,
  ⟨3134055,3451459⟩,
  ⟨3134006,3451416⟩,
  ⟨3133956,3451372⟩,
  ⟨3133906,3451328⟩,
  ⟨3133856,3451285⟩,
  ⟨3133807,3451241⟩,
  ⟨3133757,3451197⟩,
  ⟨3133707,3451154⟩,
  ⟨3133657,3451110⟩,
  ⟨3133608,3451066⟩,
  ⟨3133558,3451023⟩,
  ⟨3133508,3450979⟩,
  ⟨3133459,3450936⟩,
  ⟨3133409,3450892⟩,
  ⟨3133359,3450848⟩,
  ⟨3133309,3450805⟩,
  ⟨3133260,3450761⟩,
  ⟨3133210,3450718⟩,
  ⟨3133160,3450674⟩,
  ⟨3133111,3450630⟩,
  ⟨3133061,3450587⟩
]

theorem screenExample100000Block12352_12384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12352 screenExample100000Boundary12384 screenExample100000Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12352 screenExample100000Rows12352_12384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12384_12416 : List CellEndpoint := [
  ⟨3133011,3450543⟩,
  ⟨3132961,3450500⟩,
  ⟨3132912,3450456⟩,
  ⟨3132862,3450412⟩,
  ⟨3132812,3450369⟩,
  ⟨3132763,3450325⟩,
  ⟨3132713,3450282⟩,
  ⟨3132663,3450238⟩,
  ⟨3132614,3450195⟩,
  ⟨3132564,3450151⟩,
  ⟨3132514,3450107⟩,
  ⟨3132465,3450064⟩,
  ⟨3132415,3450020⟩,
  ⟨3132365,3449977⟩,
  ⟨3132316,3449933⟩,
  ⟨3132266,3449890⟩,
  ⟨3132216,3449846⟩,
  ⟨3132167,3449803⟩,
  ⟨3132117,3449759⟩,
  ⟨3132068,3449715⟩,
  ⟨3132018,3449672⟩,
  ⟨3131968,3449628⟩,
  ⟨3131919,3449585⟩,
  ⟨3131869,3449541⟩,
  ⟨3131819,3449498⟩,
  ⟨3131770,3449454⟩,
  ⟨3131720,3449411⟩,
  ⟨3131671,3449367⟩,
  ⟨3131621,3449324⟩,
  ⟨3131571,3449280⟩,
  ⟨3131522,3449237⟩,
  ⟨3131472,3449193⟩
]

theorem screenExample100000Block12384_12416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12384 screenExample100000Boundary12416 screenExample100000Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12384 screenExample100000Rows12384_12416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12416_12448 : List CellEndpoint := [
  ⟨3131423,3449150⟩,
  ⟨3131373,3449106⟩,
  ⟨3131323,3449063⟩,
  ⟨3131274,3449019⟩,
  ⟨3131224,3448976⟩,
  ⟨3131175,3448932⟩,
  ⟨3131125,3448889⟩,
  ⟨3131076,3448845⟩,
  ⟨3131026,3448802⟩,
  ⟨3130976,3448758⟩,
  ⟨3130927,3448715⟩,
  ⟨3130877,3448672⟩,
  ⟨3130828,3448628⟩,
  ⟨3130778,3448585⟩,
  ⟨3130729,3448541⟩,
  ⟨3130679,3448498⟩,
  ⟨3130629,3448454⟩,
  ⟨3130580,3448411⟩,
  ⟨3130530,3448367⟩,
  ⟨3130481,3448324⟩,
  ⟨3130431,3448280⟩,
  ⟨3130382,3448237⟩,
  ⟨3130332,3448194⟩,
  ⟨3130283,3448150⟩,
  ⟨3130233,3448107⟩,
  ⟨3130184,3448063⟩,
  ⟨3130134,3448020⟩,
  ⟨3130085,3447977⟩,
  ⟨3130035,3447933⟩,
  ⟨3129986,3447890⟩,
  ⟨3129936,3447846⟩,
  ⟨3129887,3447803⟩
]

theorem screenExample100000Block12416_12448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12416 screenExample100000Boundary12448 screenExample100000Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12416 screenExample100000Rows12416_12448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12448_12480 : List CellEndpoint := [
  ⟨3129837,3447759⟩,
  ⟨3129788,3447716⟩,
  ⟨3129738,3447673⟩,
  ⟨3129689,3447629⟩,
  ⟨3129639,3447586⟩,
  ⟨3129590,3447543⟩,
  ⟨3129540,3447499⟩,
  ⟨3129491,3447456⟩,
  ⟨3129441,3447412⟩,
  ⟨3129392,3447369⟩,
  ⟨3129342,3447326⟩,
  ⟨3129293,3447282⟩,
  ⟨3129243,3447239⟩,
  ⟨3129194,3447196⟩,
  ⟨3129144,3447152⟩,
  ⟨3129095,3447109⟩,
  ⟨3129045,3447065⟩,
  ⟨3128996,3447022⟩,
  ⟨3128947,3446979⟩,
  ⟨3128897,3446935⟩,
  ⟨3128848,3446892⟩,
  ⟨3128798,3446849⟩,
  ⟨3128749,3446805⟩,
  ⟨3128699,3446762⟩,
  ⟨3128650,3446719⟩,
  ⟨3128600,3446675⟩,
  ⟨3128551,3446632⟩,
  ⟨3128502,3446589⟩,
  ⟨3128452,3446546⟩,
  ⟨3128403,3446502⟩,
  ⟨3128353,3446459⟩,
  ⟨3128304,3446416⟩
]

theorem screenExample100000Block12448_12480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12448 screenExample100000Boundary12480 screenExample100000Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12448 screenExample100000Rows12448_12480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12480_12512 : List CellEndpoint := [
  ⟨3128254,3446372⟩,
  ⟨3128205,3446329⟩,
  ⟨3128156,3446286⟩,
  ⟨3128106,3446242⟩,
  ⟨3128057,3446199⟩,
  ⟨3128007,3446156⟩,
  ⟨3127958,3446113⟩,
  ⟨3127909,3446069⟩,
  ⟨3127859,3446026⟩,
  ⟨3127810,3445983⟩,
  ⟨3127760,3445939⟩,
  ⟨3127711,3445896⟩,
  ⟨3127662,3445853⟩,
  ⟨3127612,3445810⟩,
  ⟨3127563,3445766⟩,
  ⟨3127514,3445723⟩,
  ⟨3127464,3445680⟩,
  ⟨3127415,3445637⟩,
  ⟨3127366,3445593⟩,
  ⟨3127316,3445550⟩,
  ⟨3127267,3445507⟩,
  ⟨3127217,3445464⟩,
  ⟨3127168,3445420⟩,
  ⟨3127119,3445377⟩,
  ⟨3127069,3445334⟩,
  ⟨3127020,3445291⟩,
  ⟨3126971,3445247⟩,
  ⟨3126921,3445204⟩,
  ⟨3126872,3445161⟩,
  ⟨3126823,3445118⟩,
  ⟨3126773,3445075⟩,
  ⟨3126724,3445031⟩
]

theorem screenExample100000Block12480_12512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12480 screenExample100000Boundary12512 screenExample100000Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12480 screenExample100000Rows12480_12512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12512_12544 : List CellEndpoint := [
  ⟨3126675,3444988⟩,
  ⟨3126625,3444945⟩,
  ⟨3126576,3444902⟩,
  ⟨3126527,3444859⟩,
  ⟨3126478,3444815⟩,
  ⟨3126428,3444772⟩,
  ⟨3126379,3444729⟩,
  ⟨3126330,3444686⟩,
  ⟨3126280,3444643⟩,
  ⟨3126231,3444599⟩,
  ⟨3126182,3444556⟩,
  ⟨3126132,3444513⟩,
  ⟨3126083,3444470⟩,
  ⟨3126034,3444427⟩,
  ⟨3125985,3444384⟩,
  ⟨3125935,3444340⟩,
  ⟨3125886,3444297⟩,
  ⟨3125837,3444254⟩,
  ⟨3125788,3444211⟩,
  ⟨3125738,3444168⟩,
  ⟨3125689,3444125⟩,
  ⟨3125640,3444081⟩,
  ⟨3125591,3444038⟩,
  ⟨3125541,3443995⟩,
  ⟨3125492,3443952⟩,
  ⟨3125443,3443909⟩,
  ⟨3125393,3443866⟩,
  ⟨3125344,3443823⟩,
  ⟨3125295,3443779⟩,
  ⟨3125246,3443736⟩,
  ⟨3125197,3443693⟩,
  ⟨3125147,3443650⟩
]

theorem screenExample100000Block12512_12544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12512 screenExample100000Boundary12544 screenExample100000Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 12512 screenExample100000Rows12512_12544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows12288_12352 : List CellEndpoint := screenExample100000Rows12288_12320++screenExample100000Rows12320_12352
theorem screenExample100000Block12288_12352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12288 screenExample100000Boundary12352 screenExample100000Rows12288_12352 :=
  screenExample100000Block12288_12320.append screenExample100000Block12320_12352

def screenExample100000Rows12352_12416 : List CellEndpoint := screenExample100000Rows12352_12384++screenExample100000Rows12384_12416
theorem screenExample100000Block12352_12416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12352 screenExample100000Boundary12416 screenExample100000Rows12352_12416 :=
  screenExample100000Block12352_12384.append screenExample100000Block12384_12416

def screenExample100000Rows12288_12416 : List CellEndpoint := screenExample100000Rows12288_12352++screenExample100000Rows12352_12416
theorem screenExample100000Block12288_12416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12288 screenExample100000Boundary12416 screenExample100000Rows12288_12416 :=
  screenExample100000Block12288_12352.append screenExample100000Block12352_12416

def screenExample100000Rows12416_12480 : List CellEndpoint := screenExample100000Rows12416_12448++screenExample100000Rows12448_12480
theorem screenExample100000Block12416_12480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12416 screenExample100000Boundary12480 screenExample100000Rows12416_12480 :=
  screenExample100000Block12416_12448.append screenExample100000Block12448_12480

def screenExample100000Rows12480_12544 : List CellEndpoint := screenExample100000Rows12480_12512++screenExample100000Rows12512_12544
theorem screenExample100000Block12480_12544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12480 screenExample100000Boundary12544 screenExample100000Rows12480_12544 :=
  screenExample100000Block12480_12512.append screenExample100000Block12512_12544

def screenExample100000Rows12416_12544 : List CellEndpoint := screenExample100000Rows12416_12480++screenExample100000Rows12480_12544
theorem screenExample100000Block12416_12544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12416 screenExample100000Boundary12544 screenExample100000Rows12416_12544 :=
  screenExample100000Block12416_12480.append screenExample100000Block12480_12544

def screenExample100000Rows12288_12544 : List CellEndpoint := screenExample100000Rows12288_12416++screenExample100000Rows12416_12544
theorem screenExample100000Block12288_12544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary12288 screenExample100000Boundary12544 screenExample100000Rows12288_12544 :=
  screenExample100000Block12288_12416.append screenExample100000Block12416_12544

end V8.RealModel.ScreenGrid
