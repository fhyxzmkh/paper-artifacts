import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows13824_13856 : List CellEndpoint := [
  ⟨3176031,3490494⟩,
  ⟨3175987,3490456⟩,
  ⟨3175943,3490417⟩,
  ⟨3175899,3490378⟩,
  ⟨3175855,3490340⟩,
  ⟨3175811,3490301⟩,
  ⟨3175767,3490262⟩,
  ⟨3175723,3490224⟩,
  ⟨3175679,3490185⟩,
  ⟨3175635,3490146⟩,
  ⟨3175591,3490108⟩,
  ⟨3175547,3490069⟩,
  ⟨3175503,3490031⟩,
  ⟨3175459,3489992⟩,
  ⟨3175415,3489953⟩,
  ⟨3175371,3489915⟩,
  ⟨3175327,3489876⟩,
  ⟨3175283,3489837⟩,
  ⟨3175239,3489799⟩,
  ⟨3175195,3489760⟩,
  ⟨3175151,3489722⟩,
  ⟨3175107,3489683⟩,
  ⟨3175063,3489644⟩,
  ⟨3175019,3489606⟩,
  ⟨3174975,3489567⟩,
  ⟨3174931,3489529⟩,
  ⟨3174887,3489490⟩,
  ⟨3174843,3489451⟩,
  ⟨3174799,3489413⟩,
  ⟨3174755,3489374⟩,
  ⟨3174711,3489336⟩,
  ⟨3174667,3489297⟩
]

theorem screenA142000Block13824_13856 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13824 screenA142000Boundary13856 screenA142000Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13824 screenA142000Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13856_13888 : List CellEndpoint := [
  ⟨3174623,3489258⟩,
  ⟨3174579,3489220⟩,
  ⟨3174535,3489181⟩,
  ⟨3174492,3489143⟩,
  ⟨3174448,3489104⟩,
  ⟨3174404,3489066⟩,
  ⟨3174360,3489027⟩,
  ⟨3174316,3488988⟩,
  ⟨3174272,3488950⟩,
  ⟨3174228,3488911⟩,
  ⟨3174184,3488873⟩,
  ⟨3174140,3488834⟩,
  ⟨3174096,3488796⟩,
  ⟨3174052,3488757⟩,
  ⟨3174008,3488719⟩,
  ⟨3173964,3488680⟩,
  ⟨3173920,3488641⟩,
  ⟨3173876,3488603⟩,
  ⟨3173833,3488564⟩,
  ⟨3173789,3488526⟩,
  ⟨3173745,3488487⟩,
  ⟨3173701,3488449⟩,
  ⟨3173657,3488410⟩,
  ⟨3173613,3488372⟩,
  ⟨3173569,3488333⟩,
  ⟨3173525,3488295⟩,
  ⟨3173481,3488256⟩,
  ⟨3173437,3488218⟩,
  ⟨3173394,3488179⟩,
  ⟨3173350,3488141⟩,
  ⟨3173306,3488102⟩,
  ⟨3173262,3488064⟩
]

theorem screenA142000Block13856_13888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13856 screenA142000Boundary13888 screenA142000Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13856 screenA142000Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13888_13920 : List CellEndpoint := [
  ⟨3173218,3488025⟩,
  ⟨3173174,3487987⟩,
  ⟨3173130,3487948⟩,
  ⟨3173086,3487910⟩,
  ⟨3173042,3487871⟩,
  ⟨3172999,3487833⟩,
  ⟨3172955,3487794⟩,
  ⟨3172911,3487756⟩,
  ⟨3172867,3487717⟩,
  ⟨3172823,3487679⟩,
  ⟨3172779,3487640⟩,
  ⟨3172735,3487602⟩,
  ⟨3172692,3487563⟩,
  ⟨3172648,3487525⟩,
  ⟨3172604,3487486⟩,
  ⟨3172560,3487448⟩,
  ⟨3172516,3487409⟩,
  ⟨3172472,3487371⟩,
  ⟨3172428,3487332⟩,
  ⟨3172385,3487294⟩,
  ⟨3172341,3487256⟩,
  ⟨3172297,3487217⟩,
  ⟨3172253,3487179⟩,
  ⟨3172209,3487140⟩,
  ⟨3172165,3487102⟩,
  ⟨3172122,3487063⟩,
  ⟨3172078,3487025⟩,
  ⟨3172034,3486986⟩,
  ⟨3171990,3486948⟩,
  ⟨3171946,3486909⟩,
  ⟨3171903,3486871⟩,
  ⟨3171859,3486833⟩
]

theorem screenA142000Block13888_13920 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13888 screenA142000Boundary13920 screenA142000Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13888 screenA142000Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13920_13952 : List CellEndpoint := [
  ⟨3171815,3486794⟩,
  ⟨3171771,3486756⟩,
  ⟨3171727,3486717⟩,
  ⟨3171683,3486679⟩,
  ⟨3171640,3486641⟩,
  ⟨3171596,3486602⟩,
  ⟨3171552,3486564⟩,
  ⟨3171508,3486525⟩,
  ⟨3171464,3486487⟩,
  ⟨3171421,3486448⟩,
  ⟨3171377,3486410⟩,
  ⟨3171333,3486372⟩,
  ⟨3171289,3486333⟩,
  ⟨3171246,3486295⟩,
  ⟨3171202,3486256⟩,
  ⟨3171158,3486218⟩,
  ⟨3171114,3486180⟩,
  ⟨3171070,3486141⟩,
  ⟨3171027,3486103⟩,
  ⟨3170983,3486065⟩,
  ⟨3170939,3486026⟩,
  ⟨3170895,3485988⟩,
  ⟨3170852,3485949⟩,
  ⟨3170808,3485911⟩,
  ⟨3170764,3485873⟩,
  ⟨3170720,3485834⟩,
  ⟨3170677,3485796⟩,
  ⟨3170633,3485758⟩,
  ⟨3170589,3485719⟩,
  ⟨3170545,3485681⟩,
  ⟨3170502,3485642⟩,
  ⟨3170458,3485604⟩
]

theorem screenA142000Block13920_13952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13920 screenA142000Boundary13952 screenA142000Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13920 screenA142000Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13952_13984 : List CellEndpoint := [
  ⟨3170414,3485566⟩,
  ⟨3170370,3485527⟩,
  ⟨3170327,3485489⟩,
  ⟨3170283,3485451⟩,
  ⟨3170239,3485412⟩,
  ⟨3170196,3485374⟩,
  ⟨3170152,3485336⟩,
  ⟨3170108,3485297⟩,
  ⟨3170064,3485259⟩,
  ⟨3170021,3485221⟩,
  ⟨3169977,3485182⟩,
  ⟨3169933,3485144⟩,
  ⟨3169890,3485106⟩,
  ⟨3169846,3485067⟩,
  ⟨3169802,3485029⟩,
  ⟨3169758,3484991⟩,
  ⟨3169715,3484952⟩,
  ⟨3169671,3484914⟩,
  ⟨3169627,3484876⟩,
  ⟨3169584,3484837⟩,
  ⟨3169540,3484799⟩,
  ⟨3169496,3484761⟩,
  ⟨3169453,3484723⟩,
  ⟨3169409,3484684⟩,
  ⟨3169365,3484646⟩,
  ⟨3169322,3484608⟩,
  ⟨3169278,3484569⟩,
  ⟨3169234,3484531⟩,
  ⟨3169191,3484493⟩,
  ⟨3169147,3484455⟩,
  ⟨3169103,3484416⟩,
  ⟨3169060,3484378⟩
]

theorem screenA142000Block13952_13984 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13952 screenA142000Boundary13984 screenA142000Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13952 screenA142000Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13984_14016 : List CellEndpoint := [
  ⟨3169016,3484340⟩,
  ⟨3168972,3484301⟩,
  ⟨3168929,3484263⟩,
  ⟨3168885,3484225⟩,
  ⟨3168841,3484187⟩,
  ⟨3168798,3484148⟩,
  ⟨3168754,3484110⟩,
  ⟨3168710,3484072⟩,
  ⟨3168667,3484034⟩,
  ⟨3168623,3483995⟩,
  ⟨3168579,3483957⟩,
  ⟨3168536,3483919⟩,
  ⟨3168492,3483881⟩,
  ⟨3168449,3483842⟩,
  ⟨3168405,3483804⟩,
  ⟨3168361,3483766⟩,
  ⟨3168318,3483728⟩,
  ⟨3168274,3483689⟩,
  ⟨3168230,3483651⟩,
  ⟨3168187,3483613⟩,
  ⟨3168143,3483575⟩,
  ⟨3168100,3483536⟩,
  ⟨3168056,3483498⟩,
  ⟨3168012,3483460⟩,
  ⟨3167969,3483422⟩,
  ⟨3167925,3483384⟩,
  ⟨3167882,3483345⟩,
  ⟨3167838,3483307⟩,
  ⟨3167794,3483269⟩,
  ⟨3167751,3483231⟩,
  ⟨3167707,3483193⟩,
  ⟨3167664,3483154⟩
]

theorem screenA142000Block13984_14016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13984 screenA142000Boundary14016 screenA142000Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 13984 screenA142000Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14016_14048 : List CellEndpoint := [
  ⟨3167620,3483116⟩,
  ⟨3167576,3483078⟩,
  ⟨3167533,3483040⟩,
  ⟨3167489,3483002⟩,
  ⟨3167446,3482963⟩,
  ⟨3167402,3482925⟩,
  ⟨3167358,3482887⟩,
  ⟨3167315,3482849⟩,
  ⟨3167271,3482811⟩,
  ⟨3167228,3482772⟩,
  ⟨3167184,3482734⟩,
  ⟨3167141,3482696⟩,
  ⟨3167097,3482658⟩,
  ⟨3167053,3482620⟩,
  ⟨3167010,3482582⟩,
  ⟨3166966,3482543⟩,
  ⟨3166923,3482505⟩,
  ⟨3166879,3482467⟩,
  ⟨3166836,3482429⟩,
  ⟨3166792,3482391⟩,
  ⟨3166749,3482353⟩,
  ⟨3166705,3482314⟩,
  ⟨3166662,3482276⟩,
  ⟨3166618,3482238⟩,
  ⟨3166574,3482200⟩,
  ⟨3166531,3482162⟩,
  ⟨3166487,3482124⟩,
  ⟨3166444,3482086⟩,
  ⟨3166400,3482047⟩,
  ⟨3166357,3482009⟩,
  ⟨3166313,3481971⟩,
  ⟨3166270,3481933⟩
]

theorem screenA142000Block14016_14048 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14016 screenA142000Boundary14048 screenA142000Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14016 screenA142000Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14048_14080 : List CellEndpoint := [
  ⟨3166226,3481895⟩,
  ⟨3166183,3481857⟩,
  ⟨3166139,3481819⟩,
  ⟨3166096,3481781⟩,
  ⟨3166052,3481742⟩,
  ⟨3166009,3481704⟩,
  ⟨3165965,3481666⟩,
  ⟨3165922,3481628⟩,
  ⟨3165878,3481590⟩,
  ⟨3165835,3481552⟩,
  ⟨3165791,3481514⟩,
  ⟨3165748,3481476⟩,
  ⟨3165704,3481438⟩,
  ⟨3165661,3481400⟩,
  ⟨3165617,3481361⟩,
  ⟨3165574,3481323⟩,
  ⟨3165530,3481285⟩,
  ⟨3165487,3481247⟩,
  ⟨3165443,3481209⟩,
  ⟨3165400,3481171⟩,
  ⟨3165356,3481133⟩,
  ⟨3165313,3481095⟩,
  ⟨3165269,3481057⟩,
  ⟨3165226,3481019⟩,
  ⟨3165182,3480981⟩,
  ⟨3165139,3480943⟩,
  ⟨3165096,3480904⟩,
  ⟨3165052,3480866⟩,
  ⟨3165009,3480828⟩,
  ⟨3164965,3480790⟩,
  ⟨3164922,3480752⟩,
  ⟨3164878,3480714⟩
]

theorem screenA142000Block14048_14080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14048 screenA142000Boundary14080 screenA142000Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14048 screenA142000Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14080_14112 : List CellEndpoint := [
  ⟨3164835,3480676⟩,
  ⟨3164791,3480638⟩,
  ⟨3164748,3480600⟩,
  ⟨3164704,3480562⟩,
  ⟨3164661,3480524⟩,
  ⟨3164618,3480486⟩,
  ⟨3164574,3480448⟩,
  ⟨3164531,3480410⟩,
  ⟨3164487,3480372⟩,
  ⟨3164444,3480334⟩,
  ⟨3164400,3480296⟩,
  ⟨3164357,3480258⟩,
  ⟨3164314,3480220⟩,
  ⟨3164270,3480182⟩,
  ⟨3164227,3480144⟩,
  ⟨3164183,3480106⟩,
  ⟨3164140,3480068⟩,
  ⟨3164097,3480030⟩,
  ⟨3164053,3479992⟩,
  ⟨3164010,3479954⟩,
  ⟨3163966,3479916⟩,
  ⟨3163923,3479878⟩,
  ⟨3163880,3479840⟩,
  ⟨3163836,3479802⟩,
  ⟨3163793,3479764⟩,
  ⟨3163749,3479726⟩,
  ⟨3163706,3479688⟩,
  ⟨3163663,3479650⟩,
  ⟨3163619,3479612⟩,
  ⟨3163576,3479574⟩,
  ⟨3163533,3479536⟩,
  ⟨3163489,3479498⟩
]

theorem screenA142000Block14080_14112 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14080 screenA142000Boundary14112 screenA142000Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14080 screenA142000Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14112_14144 : List CellEndpoint := [
  ⟨3163446,3479460⟩,
  ⟨3163402,3479422⟩,
  ⟨3163359,3479384⟩,
  ⟨3163316,3479346⟩,
  ⟨3163272,3479308⟩,
  ⟨3163229,3479270⟩,
  ⟨3163186,3479232⟩,
  ⟨3163142,3479194⟩,
  ⟨3163099,3479156⟩,
  ⟨3163056,3479118⟩,
  ⟨3163012,3479080⟩,
  ⟨3162969,3479042⟩,
  ⟨3162925,3479004⟩,
  ⟨3162882,3478966⟩,
  ⟨3162839,3478928⟩,
  ⟨3162795,3478890⟩,
  ⟨3162752,3478852⟩,
  ⟨3162709,3478815⟩,
  ⟨3162665,3478777⟩,
  ⟨3162622,3478739⟩,
  ⟨3162579,3478701⟩,
  ⟨3162536,3478663⟩,
  ⟨3162492,3478625⟩,
  ⟨3162449,3478587⟩,
  ⟨3162406,3478549⟩,
  ⟨3162362,3478511⟩,
  ⟨3162319,3478473⟩,
  ⟨3162276,3478435⟩,
  ⟨3162232,3478397⟩,
  ⟨3162189,3478359⟩,
  ⟨3162146,3478322⟩,
  ⟨3162102,3478284⟩
]

theorem screenA142000Block14112_14144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14112 screenA142000Boundary14144 screenA142000Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14112 screenA142000Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14144_14176 : List CellEndpoint := [
  ⟨3162059,3478246⟩,
  ⟨3162016,3478208⟩,
  ⟨3161973,3478170⟩,
  ⟨3161929,3478132⟩,
  ⟨3161886,3478094⟩,
  ⟨3161843,3478056⟩,
  ⟨3161799,3478018⟩,
  ⟨3161756,3477980⟩,
  ⟨3161713,3477943⟩,
  ⟨3161670,3477905⟩,
  ⟨3161626,3477867⟩,
  ⟨3161583,3477829⟩,
  ⟨3161540,3477791⟩,
  ⟨3161496,3477753⟩,
  ⟨3161453,3477715⟩,
  ⟨3161410,3477677⟩,
  ⟨3161367,3477640⟩,
  ⟨3161323,3477602⟩,
  ⟨3161280,3477564⟩,
  ⟨3161237,3477526⟩,
  ⟨3161194,3477488⟩,
  ⟨3161150,3477450⟩,
  ⟨3161107,3477412⟩,
  ⟨3161064,3477375⟩,
  ⟨3161021,3477337⟩,
  ⟨3160977,3477299⟩,
  ⟨3160934,3477261⟩,
  ⟨3160891,3477223⟩,
  ⟨3160848,3477185⟩,
  ⟨3160804,3477148⟩,
  ⟨3160761,3477110⟩,
  ⟨3160718,3477072⟩
]

theorem screenA142000Block14144_14176 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14144 screenA142000Boundary14176 screenA142000Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14144 screenA142000Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14176_14208 : List CellEndpoint := [
  ⟨3160675,3477034⟩,
  ⟨3160631,3476996⟩,
  ⟨3160588,3476958⟩,
  ⟨3160545,3476921⟩,
  ⟨3160502,3476883⟩,
  ⟨3160459,3476845⟩,
  ⟨3160415,3476807⟩,
  ⟨3160372,3476769⟩,
  ⟨3160329,3476732⟩,
  ⟨3160286,3476694⟩,
  ⟨3160242,3476656⟩,
  ⟨3160199,3476618⟩,
  ⟨3160156,3476580⟩,
  ⟨3160113,3476543⟩,
  ⟨3160070,3476505⟩,
  ⟨3160026,3476467⟩,
  ⟨3159983,3476429⟩,
  ⟨3159940,3476391⟩,
  ⟨3159897,3476354⟩,
  ⟨3159854,3476316⟩,
  ⟨3159810,3476278⟩,
  ⟨3159767,3476240⟩,
  ⟨3159724,3476202⟩,
  ⟨3159681,3476165⟩,
  ⟨3159638,3476127⟩,
  ⟨3159595,3476089⟩,
  ⟨3159551,3476051⟩,
  ⟨3159508,3476014⟩,
  ⟨3159465,3475976⟩,
  ⟨3159422,3475938⟩,
  ⟨3159379,3475900⟩,
  ⟨3159336,3475863⟩
]

theorem screenA142000Block14176_14208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14176 screenA142000Boundary14208 screenA142000Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14176 screenA142000Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14208_14240 : List CellEndpoint := [
  ⟨3159292,3475825⟩,
  ⟨3159249,3475787⟩,
  ⟨3159206,3475749⟩,
  ⟨3159163,3475712⟩,
  ⟨3159120,3475674⟩,
  ⟨3159077,3475636⟩,
  ⟨3159033,3475598⟩,
  ⟨3158990,3475561⟩,
  ⟨3158947,3475523⟩,
  ⟨3158904,3475485⟩,
  ⟨3158861,3475447⟩,
  ⟨3158818,3475410⟩,
  ⟨3158775,3475372⟩,
  ⟨3158731,3475334⟩,
  ⟨3158688,3475297⟩,
  ⟨3158645,3475259⟩,
  ⟨3158602,3475221⟩,
  ⟨3158559,3475183⟩,
  ⟨3158516,3475146⟩,
  ⟨3158473,3475108⟩,
  ⟨3158430,3475070⟩,
  ⟨3158387,3475033⟩,
  ⟨3158343,3474995⟩,
  ⟨3158300,3474957⟩,
  ⟨3158257,3474919⟩,
  ⟨3158214,3474882⟩,
  ⟨3158171,3474844⟩,
  ⟨3158128,3474806⟩,
  ⟨3158085,3474769⟩,
  ⟨3158042,3474731⟩,
  ⟨3157999,3474693⟩,
  ⟨3157955,3474656⟩
]

theorem screenA142000Block14208_14240 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14208 screenA142000Boundary14240 screenA142000Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14208 screenA142000Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14240_14272 : List CellEndpoint := [
  ⟨3157912,3474618⟩,
  ⟨3157869,3474580⟩,
  ⟨3157826,3474543⟩,
  ⟨3157783,3474505⟩,
  ⟨3157740,3474467⟩,
  ⟨3157697,3474430⟩,
  ⟨3157654,3474392⟩,
  ⟨3157611,3474354⟩,
  ⟨3157568,3474317⟩,
  ⟨3157525,3474279⟩,
  ⟨3157482,3474241⟩,
  ⟨3157439,3474204⟩,
  ⟨3157396,3474166⟩,
  ⟨3157352,3474128⟩,
  ⟨3157309,3474091⟩,
  ⟨3157266,3474053⟩,
  ⟨3157223,3474015⟩,
  ⟨3157180,3473978⟩,
  ⟨3157137,3473940⟩,
  ⟨3157094,3473902⟩,
  ⟨3157051,3473865⟩,
  ⟨3157008,3473827⟩,
  ⟨3156965,3473790⟩,
  ⟨3156922,3473752⟩,
  ⟨3156879,3473714⟩,
  ⟨3156836,3473677⟩,
  ⟨3156793,3473639⟩,
  ⟨3156750,3473601⟩,
  ⟨3156707,3473564⟩,
  ⟨3156664,3473526⟩,
  ⟨3156621,3473489⟩,
  ⟨3156578,3473451⟩
]

theorem screenA142000Block14240_14272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14240 screenA142000Boundary14272 screenA142000Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14240 screenA142000Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14272_14304 : List CellEndpoint := [
  ⟨3156535,3473413⟩,
  ⟨3156492,3473376⟩,
  ⟨3156449,3473338⟩,
  ⟨3156406,3473301⟩,
  ⟨3156363,3473263⟩,
  ⟨3156320,3473225⟩,
  ⟨3156277,3473188⟩,
  ⟨3156234,3473150⟩,
  ⟨3156191,3473113⟩,
  ⟨3156148,3473075⟩,
  ⟨3156105,3473037⟩,
  ⟨3156062,3473000⟩,
  ⟨3156019,3472962⟩,
  ⟨3155976,3472925⟩,
  ⟨3155933,3472887⟩,
  ⟨3155890,3472849⟩,
  ⟨3155847,3472812⟩,
  ⟨3155804,3472774⟩,
  ⟨3155761,3472737⟩,
  ⟨3155718,3472699⟩,
  ⟨3155675,3472662⟩,
  ⟨3155632,3472624⟩,
  ⟨3155589,3472587⟩,
  ⟨3155546,3472549⟩,
  ⟨3155503,3472511⟩,
  ⟨3155460,3472474⟩,
  ⟨3155417,3472436⟩,
  ⟨3155374,3472399⟩,
  ⟨3155331,3472361⟩,
  ⟨3155288,3472324⟩,
  ⟨3155245,3472286⟩,
  ⟨3155202,3472249⟩
]

theorem screenA142000Block14272_14304 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14272 screenA142000Boundary14304 screenA142000Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14272 screenA142000Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14304_14336 : List CellEndpoint := [
  ⟨3155159,3472211⟩,
  ⟨3155116,3472174⟩,
  ⟨3155074,3472136⟩,
  ⟨3155031,3472098⟩,
  ⟨3154988,3472061⟩,
  ⟨3154945,3472023⟩,
  ⟨3154902,3471986⟩,
  ⟨3154859,3471948⟩,
  ⟨3154816,3471911⟩,
  ⟨3154773,3471873⟩,
  ⟨3154730,3471836⟩,
  ⟨3154687,3471798⟩,
  ⟨3154644,3471761⟩,
  ⟨3154601,3471723⟩,
  ⟨3154558,3471686⟩,
  ⟨3154515,3471648⟩,
  ⟨3154472,3471611⟩,
  ⟨3154430,3471573⟩,
  ⟨3154387,3471536⟩,
  ⟨3154344,3471498⟩,
  ⟨3154301,3471461⟩,
  ⟨3154258,3471423⟩,
  ⟨3154215,3471386⟩,
  ⟨3154172,3471348⟩,
  ⟨3154129,3471311⟩,
  ⟨3154086,3471273⟩,
  ⟨3154043,3471236⟩,
  ⟨3154001,3471198⟩,
  ⟨3153958,3471161⟩,
  ⟨3153915,3471124⟩,
  ⟨3153872,3471086⟩,
  ⟨3153829,3471049⟩
]

theorem screenA142000Block14304_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14304 screenA142000Boundary14336 screenA142000Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14304 screenA142000Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows13824_13888 : List CellEndpoint := screenA142000Rows13824_13856++screenA142000Rows13856_13888
theorem screenA142000Block13824_13888 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13824 screenA142000Boundary13888 screenA142000Rows13824_13888 :=
  screenA142000Block13824_13856.append screenA142000Block13856_13888

def screenA142000Rows13888_13952 : List CellEndpoint := screenA142000Rows13888_13920++screenA142000Rows13920_13952
theorem screenA142000Block13888_13952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13888 screenA142000Boundary13952 screenA142000Rows13888_13952 :=
  screenA142000Block13888_13920.append screenA142000Block13920_13952

def screenA142000Rows13824_13952 : List CellEndpoint := screenA142000Rows13824_13888++screenA142000Rows13888_13952
theorem screenA142000Block13824_13952 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13824 screenA142000Boundary13952 screenA142000Rows13824_13952 :=
  screenA142000Block13824_13888.append screenA142000Block13888_13952

def screenA142000Rows13952_14016 : List CellEndpoint := screenA142000Rows13952_13984++screenA142000Rows13984_14016
theorem screenA142000Block13952_14016 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13952 screenA142000Boundary14016 screenA142000Rows13952_14016 :=
  screenA142000Block13952_13984.append screenA142000Block13984_14016

def screenA142000Rows14016_14080 : List CellEndpoint := screenA142000Rows14016_14048++screenA142000Rows14048_14080
theorem screenA142000Block14016_14080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14016 screenA142000Boundary14080 screenA142000Rows14016_14080 :=
  screenA142000Block14016_14048.append screenA142000Block14048_14080

def screenA142000Rows13952_14080 : List CellEndpoint := screenA142000Rows13952_14016++screenA142000Rows14016_14080
theorem screenA142000Block13952_14080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13952 screenA142000Boundary14080 screenA142000Rows13952_14080 :=
  screenA142000Block13952_14016.append screenA142000Block14016_14080

def screenA142000Rows13824_14080 : List CellEndpoint := screenA142000Rows13824_13952++screenA142000Rows13952_14080
theorem screenA142000Block13824_14080 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13824 screenA142000Boundary14080 screenA142000Rows13824_14080 :=
  screenA142000Block13824_13952.append screenA142000Block13952_14080

def screenA142000Rows14080_14144 : List CellEndpoint := screenA142000Rows14080_14112++screenA142000Rows14112_14144
theorem screenA142000Block14080_14144 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14080 screenA142000Boundary14144 screenA142000Rows14080_14144 :=
  screenA142000Block14080_14112.append screenA142000Block14112_14144

def screenA142000Rows14144_14208 : List CellEndpoint := screenA142000Rows14144_14176++screenA142000Rows14176_14208
theorem screenA142000Block14144_14208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14144 screenA142000Boundary14208 screenA142000Rows14144_14208 :=
  screenA142000Block14144_14176.append screenA142000Block14176_14208

def screenA142000Rows14080_14208 : List CellEndpoint := screenA142000Rows14080_14144++screenA142000Rows14144_14208
theorem screenA142000Block14080_14208 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14080 screenA142000Boundary14208 screenA142000Rows14080_14208 :=
  screenA142000Block14080_14144.append screenA142000Block14144_14208

def screenA142000Rows14208_14272 : List CellEndpoint := screenA142000Rows14208_14240++screenA142000Rows14240_14272
theorem screenA142000Block14208_14272 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14208 screenA142000Boundary14272 screenA142000Rows14208_14272 :=
  screenA142000Block14208_14240.append screenA142000Block14240_14272

def screenA142000Rows14272_14336 : List CellEndpoint := screenA142000Rows14272_14304++screenA142000Rows14304_14336
theorem screenA142000Block14272_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14272 screenA142000Boundary14336 screenA142000Rows14272_14336 :=
  screenA142000Block14272_14304.append screenA142000Block14304_14336

def screenA142000Rows14208_14336 : List CellEndpoint := screenA142000Rows14208_14272++screenA142000Rows14272_14336
theorem screenA142000Block14208_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14208 screenA142000Boundary14336 screenA142000Rows14208_14336 :=
  screenA142000Block14208_14272.append screenA142000Block14272_14336

def screenA142000Rows14080_14336 : List CellEndpoint := screenA142000Rows14080_14208++screenA142000Rows14208_14336
theorem screenA142000Block14080_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14080 screenA142000Boundary14336 screenA142000Rows14080_14336 :=
  screenA142000Block14080_14208.append screenA142000Block14208_14336

def screenA142000Rows13824_14336 : List CellEndpoint := screenA142000Rows13824_14080++screenA142000Rows14080_14336
theorem screenA142000Block13824_14336 : GridCertificateBlock screenA142000Parameters screenA142000Boundary13824 screenA142000Boundary14336 screenA142000Rows13824_14336 :=
  screenA142000Block13824_14080.append screenA142000Block14080_14336

end V8.RealModel.ScreenGrid
