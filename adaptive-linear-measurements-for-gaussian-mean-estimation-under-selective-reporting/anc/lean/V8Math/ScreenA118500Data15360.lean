import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows15360_15392 : List CellEndpoint := [
  ⟨3052362,3380427⟩,
  ⟨3052320,3380391⟩,
  ⟨3052279,3380355⟩,
  ⟨3052237,3380320⟩,
  ⟨3052195,3380284⟩,
  ⟨3052154,3380248⟩,
  ⟨3052112,3380212⟩,
  ⟨3052071,3380177⟩,
  ⟨3052029,3380141⟩,
  ⟨3051988,3380105⟩,
  ⟨3051946,3380069⟩,
  ⟨3051905,3380033⟩,
  ⟨3051863,3379998⟩,
  ⟨3051822,3379962⟩,
  ⟨3051780,3379926⟩,
  ⟨3051739,3379890⟩,
  ⟨3051697,3379855⟩,
  ⟨3051656,3379819⟩,
  ⟨3051614,3379783⟩,
  ⟨3051573,3379747⟩,
  ⟨3051531,3379712⟩,
  ⟨3051490,3379676⟩,
  ⟨3051448,3379640⟩,
  ⟨3051406,3379604⟩,
  ⟨3051365,3379569⟩,
  ⟨3051323,3379533⟩,
  ⟨3051282,3379497⟩,
  ⟨3051240,3379462⟩,
  ⟨3051199,3379426⟩,
  ⟨3051157,3379390⟩,
  ⟨3051116,3379354⟩,
  ⟨3051074,3379319⟩
]

theorem screenA118500Block15360_15392 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary15392 screenA118500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15360 screenA118500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15392_15424 : List CellEndpoint := [
  ⟨3051033,3379283⟩,
  ⟨3050991,3379247⟩,
  ⟨3050950,3379211⟩,
  ⟨3050908,3379176⟩,
  ⟨3050867,3379140⟩,
  ⟨3050826,3379104⟩,
  ⟨3050784,3379069⟩,
  ⟨3050743,3379033⟩,
  ⟨3050701,3378997⟩,
  ⟨3050660,3378962⟩,
  ⟨3050618,3378926⟩,
  ⟨3050577,3378890⟩,
  ⟨3050535,3378854⟩,
  ⟨3050494,3378819⟩,
  ⟨3050452,3378783⟩,
  ⟨3050411,3378747⟩,
  ⟨3050369,3378712⟩,
  ⟨3050328,3378676⟩,
  ⟨3050286,3378640⟩,
  ⟨3050245,3378605⟩,
  ⟨3050203,3378569⟩,
  ⟨3050162,3378533⟩,
  ⟨3050121,3378498⟩,
  ⟨3050079,3378462⟩,
  ⟨3050038,3378426⟩,
  ⟨3049996,3378391⟩,
  ⟨3049955,3378355⟩,
  ⟨3049913,3378319⟩,
  ⟨3049872,3378284⟩,
  ⟨3049830,3378248⟩,
  ⟨3049789,3378212⟩,
  ⟨3049748,3378177⟩
]

theorem screenA118500Block15392_15424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15392 screenA118500Boundary15424 screenA118500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15392 screenA118500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15424_15456 : List CellEndpoint := [
  ⟨3049706,3378141⟩,
  ⟨3049665,3378105⟩,
  ⟨3049623,3378070⟩,
  ⟨3049582,3378034⟩,
  ⟨3049540,3377998⟩,
  ⟨3049499,3377963⟩,
  ⟨3049458,3377927⟩,
  ⟨3049416,3377891⟩,
  ⟨3049375,3377856⟩,
  ⟨3049333,3377820⟩,
  ⟨3049292,3377784⟩,
  ⟨3049251,3377749⟩,
  ⟨3049209,3377713⟩,
  ⟨3049168,3377678⟩,
  ⟨3049126,3377642⟩,
  ⟨3049085,3377606⟩,
  ⟨3049044,3377571⟩,
  ⟨3049002,3377535⟩,
  ⟨3048961,3377499⟩,
  ⟨3048919,3377464⟩,
  ⟨3048878,3377428⟩,
  ⟨3048837,3377393⟩,
  ⟨3048795,3377357⟩,
  ⟨3048754,3377321⟩,
  ⟨3048712,3377286⟩,
  ⟨3048671,3377250⟩,
  ⟨3048630,3377215⟩,
  ⟨3048588,3377179⟩,
  ⟨3048547,3377143⟩,
  ⟨3048506,3377108⟩,
  ⟨3048464,3377072⟩,
  ⟨3048423,3377037⟩
]

theorem screenA118500Block15424_15456 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15424 screenA118500Boundary15456 screenA118500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15424 screenA118500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15456_15488 : List CellEndpoint := [
  ⟨3048381,3377001⟩,
  ⟨3048340,3376965⟩,
  ⟨3048299,3376930⟩,
  ⟨3048257,3376894⟩,
  ⟨3048216,3376859⟩,
  ⟨3048175,3376823⟩,
  ⟨3048133,3376787⟩,
  ⟨3048092,3376752⟩,
  ⟨3048051,3376716⟩,
  ⟨3048009,3376681⟩,
  ⟨3047968,3376645⟩,
  ⟨3047926,3376610⟩,
  ⟨3047885,3376574⟩,
  ⟨3047844,3376538⟩,
  ⟨3047802,3376503⟩,
  ⟨3047761,3376467⟩,
  ⟨3047720,3376432⟩,
  ⟨3047678,3376396⟩,
  ⟨3047637,3376361⟩,
  ⟨3047596,3376325⟩,
  ⟨3047554,3376289⟩,
  ⟨3047513,3376254⟩,
  ⟨3047472,3376218⟩,
  ⟨3047430,3376183⟩,
  ⟨3047389,3376147⟩,
  ⟨3047348,3376112⟩,
  ⟨3047306,3376076⟩,
  ⟨3047265,3376041⟩,
  ⟨3047224,3376005⟩,
  ⟨3047183,3375970⟩,
  ⟨3047141,3375934⟩,
  ⟨3047100,3375899⟩
]

theorem screenA118500Block15456_15488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15456 screenA118500Boundary15488 screenA118500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15456 screenA118500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15488_15520 : List CellEndpoint := [
  ⟨3047059,3375863⟩,
  ⟨3047017,3375827⟩,
  ⟨3046976,3375792⟩,
  ⟨3046935,3375756⟩,
  ⟨3046893,3375721⟩,
  ⟨3046852,3375685⟩,
  ⟨3046811,3375650⟩,
  ⟨3046770,3375614⟩,
  ⟨3046728,3375579⟩,
  ⟨3046687,3375543⟩,
  ⟨3046646,3375508⟩,
  ⟨3046604,3375472⟩,
  ⟨3046563,3375437⟩,
  ⟨3046522,3375401⟩,
  ⟨3046481,3375366⟩,
  ⟨3046439,3375330⟩,
  ⟨3046398,3375295⟩,
  ⟨3046357,3375259⟩,
  ⟨3046315,3375224⟩,
  ⟨3046274,3375188⟩,
  ⟨3046233,3375153⟩,
  ⟨3046192,3375117⟩,
  ⟨3046150,3375082⟩,
  ⟨3046109,3375046⟩,
  ⟨3046068,3375011⟩,
  ⟨3046027,3374975⟩,
  ⟨3045985,3374940⟩,
  ⟨3045944,3374904⟩,
  ⟨3045903,3374869⟩,
  ⟨3045862,3374833⟩,
  ⟨3045820,3374798⟩,
  ⟨3045779,3374763⟩
]

theorem screenA118500Block15488_15520 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15488 screenA118500Boundary15520 screenA118500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15488 screenA118500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15520_15552 : List CellEndpoint := [
  ⟨3045738,3374727⟩,
  ⟨3045697,3374692⟩,
  ⟨3045655,3374656⟩,
  ⟨3045614,3374621⟩,
  ⟨3045573,3374585⟩,
  ⟨3045532,3374550⟩,
  ⟨3045490,3374514⟩,
  ⟨3045449,3374479⟩,
  ⟨3045408,3374443⟩,
  ⟨3045367,3374408⟩,
  ⟨3045325,3374372⟩,
  ⟨3045284,3374337⟩,
  ⟨3045243,3374302⟩,
  ⟨3045202,3374266⟩,
  ⟨3045161,3374231⟩,
  ⟨3045119,3374195⟩,
  ⟨3045078,3374160⟩,
  ⟨3045037,3374124⟩,
  ⟨3044996,3374089⟩,
  ⟨3044954,3374054⟩,
  ⟨3044913,3374018⟩,
  ⟨3044872,3373983⟩,
  ⟨3044831,3373947⟩,
  ⟨3044790,3373912⟩,
  ⟨3044748,3373876⟩,
  ⟨3044707,3373841⟩,
  ⟨3044666,3373806⟩,
  ⟨3044625,3373770⟩,
  ⟨3044584,3373735⟩,
  ⟨3044542,3373699⟩,
  ⟨3044501,3373664⟩,
  ⟨3044460,3373629⟩
]

theorem screenA118500Block15520_15552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15520 screenA118500Boundary15552 screenA118500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15520 screenA118500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15552_15584 : List CellEndpoint := [
  ⟨3044419,3373593⟩,
  ⟨3044378,3373558⟩,
  ⟨3044336,3373522⟩,
  ⟨3044295,3373487⟩,
  ⟨3044254,3373452⟩,
  ⟨3044213,3373416⟩,
  ⟨3044172,3373381⟩,
  ⟨3044130,3373345⟩,
  ⟨3044089,3373310⟩,
  ⟨3044048,3373275⟩,
  ⟨3044007,3373239⟩,
  ⟨3043966,3373204⟩,
  ⟨3043925,3373168⟩,
  ⟨3043883,3373133⟩,
  ⟨3043842,3373098⟩,
  ⟨3043801,3373062⟩,
  ⟨3043760,3373027⟩,
  ⟨3043719,3372992⟩,
  ⟨3043678,3372956⟩,
  ⟨3043636,3372921⟩,
  ⟨3043595,3372885⟩,
  ⟨3043554,3372850⟩,
  ⟨3043513,3372815⟩,
  ⟨3043472,3372779⟩,
  ⟨3043431,3372744⟩,
  ⟨3043390,3372709⟩,
  ⟨3043348,3372673⟩,
  ⟨3043307,3372638⟩,
  ⟨3043266,3372603⟩,
  ⟨3043225,3372567⟩,
  ⟨3043184,3372532⟩,
  ⟨3043143,3372497⟩
]

theorem screenA118500Block15552_15584 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15552 screenA118500Boundary15584 screenA118500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15552 screenA118500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15584_15616 : List CellEndpoint := [
  ⟨3043102,3372461⟩,
  ⟨3043061,3372426⟩,
  ⟨3043019,3372390⟩,
  ⟨3042978,3372355⟩,
  ⟨3042937,3372320⟩,
  ⟨3042896,3372284⟩,
  ⟨3042855,3372249⟩,
  ⟨3042814,3372214⟩,
  ⟨3042773,3372179⟩,
  ⟨3042732,3372143⟩,
  ⟨3042690,3372108⟩,
  ⟨3042649,3372073⟩,
  ⟨3042608,3372037⟩,
  ⟨3042567,3372002⟩,
  ⟨3042526,3371967⟩,
  ⟨3042485,3371931⟩,
  ⟨3042444,3371896⟩,
  ⟨3042403,3371861⟩,
  ⟨3042362,3371825⟩,
  ⟨3042321,3371790⟩,
  ⟨3042279,3371755⟩,
  ⟨3042238,3371719⟩,
  ⟨3042197,3371684⟩,
  ⟨3042156,3371649⟩,
  ⟨3042115,3371614⟩,
  ⟨3042074,3371578⟩,
  ⟨3042033,3371543⟩,
  ⟨3041992,3371508⟩,
  ⟨3041951,3371472⟩,
  ⟨3041910,3371437⟩,
  ⟨3041869,3371402⟩,
  ⟨3041828,3371367⟩
]

theorem screenA118500Block15584_15616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15584 screenA118500Boundary15616 screenA118500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15584 screenA118500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15616_15648 : List CellEndpoint := [
  ⟨3041786,3371331⟩,
  ⟨3041745,3371296⟩,
  ⟨3041704,3371261⟩,
  ⟨3041663,3371225⟩,
  ⟨3041622,3371190⟩,
  ⟨3041581,3371155⟩,
  ⟨3041540,3371120⟩,
  ⟨3041499,3371084⟩,
  ⟨3041458,3371049⟩,
  ⟨3041417,3371014⟩,
  ⟨3041376,3370979⟩,
  ⟨3041335,3370943⟩,
  ⟨3041294,3370908⟩,
  ⟨3041253,3370873⟩,
  ⟨3041212,3370838⟩,
  ⟨3041171,3370802⟩,
  ⟨3041130,3370767⟩,
  ⟨3041089,3370732⟩,
  ⟨3041048,3370697⟩,
  ⟨3041007,3370661⟩,
  ⟨3040965,3370626⟩,
  ⟨3040924,3370591⟩,
  ⟨3040883,3370556⟩,
  ⟨3040842,3370520⟩,
  ⟨3040801,3370485⟩,
  ⟨3040760,3370450⟩,
  ⟨3040719,3370415⟩,
  ⟨3040678,3370379⟩,
  ⟨3040637,3370344⟩,
  ⟨3040596,3370309⟩,
  ⟨3040555,3370274⟩,
  ⟨3040514,3370238⟩
]

theorem screenA118500Block15616_15648 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15616 screenA118500Boundary15648 screenA118500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15616 screenA118500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15648_15680 : List CellEndpoint := [
  ⟨3040473,3370203⟩,
  ⟨3040432,3370168⟩,
  ⟨3040391,3370133⟩,
  ⟨3040350,3370098⟩,
  ⟨3040309,3370062⟩,
  ⟨3040268,3370027⟩,
  ⟨3040227,3369992⟩,
  ⟨3040186,3369957⟩,
  ⟨3040145,3369922⟩,
  ⟨3040104,3369886⟩,
  ⟨3040063,3369851⟩,
  ⟨3040022,3369816⟩,
  ⟨3039981,3369781⟩,
  ⟨3039940,3369746⟩,
  ⟨3039899,3369710⟩,
  ⟨3039858,3369675⟩,
  ⟨3039817,3369640⟩,
  ⟨3039776,3369605⟩,
  ⟨3039735,3369570⟩,
  ⟨3039694,3369534⟩,
  ⟨3039653,3369499⟩,
  ⟨3039612,3369464⟩,
  ⟨3039571,3369429⟩,
  ⟨3039530,3369394⟩,
  ⟨3039489,3369359⟩,
  ⟨3039448,3369323⟩,
  ⟨3039408,3369288⟩,
  ⟨3039367,3369253⟩,
  ⟨3039326,3369218⟩,
  ⟨3039285,3369183⟩,
  ⟨3039244,3369148⟩,
  ⟨3039203,3369112⟩
]

theorem screenA118500Block15648_15680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15648 screenA118500Boundary15680 screenA118500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15648 screenA118500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15680_15712 : List CellEndpoint := [
  ⟨3039162,3369077⟩,
  ⟨3039121,3369042⟩,
  ⟨3039080,3369007⟩,
  ⟨3039039,3368972⟩,
  ⟨3038998,3368937⟩,
  ⟨3038957,3368902⟩,
  ⟨3038916,3368866⟩,
  ⟨3038875,3368831⟩,
  ⟨3038834,3368796⟩,
  ⟨3038793,3368761⟩,
  ⟨3038752,3368726⟩,
  ⟨3038711,3368691⟩,
  ⟨3038671,3368656⟩,
  ⟨3038630,3368620⟩,
  ⟨3038589,3368585⟩,
  ⟨3038548,3368550⟩,
  ⟨3038507,3368515⟩,
  ⟨3038466,3368480⟩,
  ⟨3038425,3368445⟩,
  ⟨3038384,3368410⟩,
  ⟨3038343,3368375⟩,
  ⟨3038302,3368339⟩,
  ⟨3038261,3368304⟩,
  ⟨3038220,3368269⟩,
  ⟨3038180,3368234⟩,
  ⟨3038139,3368199⟩,
  ⟨3038098,3368164⟩,
  ⟨3038057,3368129⟩,
  ⟨3038016,3368094⟩,
  ⟨3037975,3368059⟩,
  ⟨3037934,3368023⟩,
  ⟨3037893,3367988⟩
]

theorem screenA118500Block15680_15712 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15680 screenA118500Boundary15712 screenA118500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15680 screenA118500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15712_15744 : List CellEndpoint := [
  ⟨3037852,3367953⟩,
  ⟨3037811,3367918⟩,
  ⟨3037771,3367883⟩,
  ⟨3037730,3367848⟩,
  ⟨3037689,3367813⟩,
  ⟨3037648,3367778⟩,
  ⟨3037607,3367743⟩,
  ⟨3037566,3367708⟩,
  ⟨3037525,3367673⟩,
  ⟨3037484,3367638⟩,
  ⟨3037443,3367602⟩,
  ⟨3037403,3367567⟩,
  ⟨3037362,3367532⟩,
  ⟨3037321,3367497⟩,
  ⟨3037280,3367462⟩,
  ⟨3037239,3367427⟩,
  ⟨3037198,3367392⟩,
  ⟨3037157,3367357⟩,
  ⟨3037116,3367322⟩,
  ⟨3037076,3367287⟩,
  ⟨3037035,3367252⟩,
  ⟨3036994,3367217⟩,
  ⟨3036953,3367182⟩,
  ⟨3036912,3367147⟩,
  ⟨3036871,3367112⟩,
  ⟨3036830,3367077⟩,
  ⟨3036790,3367041⟩,
  ⟨3036749,3367006⟩,
  ⟨3036708,3366971⟩,
  ⟨3036667,3366936⟩,
  ⟨3036626,3366901⟩,
  ⟨3036585,3366866⟩
]

theorem screenA118500Block15712_15744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15712 screenA118500Boundary15744 screenA118500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15712 screenA118500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15744_15776 : List CellEndpoint := [
  ⟨3036545,3366831⟩,
  ⟨3036504,3366796⟩,
  ⟨3036463,3366761⟩,
  ⟨3036422,3366726⟩,
  ⟨3036381,3366691⟩,
  ⟨3036340,3366656⟩,
  ⟨3036300,3366621⟩,
  ⟨3036259,3366586⟩,
  ⟨3036218,3366551⟩,
  ⟨3036177,3366516⟩,
  ⟨3036136,3366481⟩,
  ⟨3036096,3366446⟩,
  ⟨3036055,3366411⟩,
  ⟨3036014,3366376⟩,
  ⟨3035973,3366341⟩,
  ⟨3035932,3366306⟩,
  ⟨3035891,3366271⟩,
  ⟨3035851,3366236⟩,
  ⟨3035810,3366201⟩,
  ⟨3035769,3366166⟩,
  ⟨3035728,3366131⟩,
  ⟨3035687,3366096⟩,
  ⟨3035647,3366061⟩,
  ⟨3035606,3366026⟩,
  ⟨3035565,3365991⟩,
  ⟨3035524,3365956⟩,
  ⟨3035483,3365921⟩,
  ⟨3035443,3365886⟩,
  ⟨3035402,3365851⟩,
  ⟨3035361,3365816⟩,
  ⟨3035320,3365781⟩,
  ⟨3035280,3365746⟩
]

theorem screenA118500Block15744_15776 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15744 screenA118500Boundary15776 screenA118500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15744 screenA118500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15776_15808 : List CellEndpoint := [
  ⟨3035239,3365711⟩,
  ⟨3035198,3365676⟩,
  ⟨3035157,3365641⟩,
  ⟨3035116,3365606⟩,
  ⟨3035076,3365571⟩,
  ⟨3035035,3365536⟩,
  ⟨3034994,3365501⟩,
  ⟨3034953,3365466⟩,
  ⟨3034913,3365431⟩,
  ⟨3034872,3365396⟩,
  ⟨3034831,3365361⟩,
  ⟨3034790,3365327⟩,
  ⟨3034750,3365292⟩,
  ⟨3034709,3365257⟩,
  ⟨3034668,3365222⟩,
  ⟨3034627,3365187⟩,
  ⟨3034586,3365152⟩,
  ⟨3034546,3365117⟩,
  ⟨3034505,3365082⟩,
  ⟨3034464,3365047⟩,
  ⟨3034424,3365012⟩,
  ⟨3034383,3364977⟩,
  ⟨3034342,3364942⟩,
  ⟨3034301,3364907⟩,
  ⟨3034261,3364872⟩,
  ⟨3034220,3364837⟩,
  ⟨3034179,3364802⟩,
  ⟨3034138,3364768⟩,
  ⟨3034098,3364733⟩,
  ⟨3034057,3364698⟩,
  ⟨3034016,3364663⟩,
  ⟨3033975,3364628⟩
]

theorem screenA118500Block15776_15808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15776 screenA118500Boundary15808 screenA118500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15776 screenA118500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15808_15840 : List CellEndpoint := [
  ⟨3033935,3364593⟩,
  ⟨3033894,3364558⟩,
  ⟨3033853,3364523⟩,
  ⟨3033813,3364488⟩,
  ⟨3033772,3364453⟩,
  ⟨3033731,3364418⟩,
  ⟨3033690,3364384⟩,
  ⟨3033650,3364349⟩,
  ⟨3033609,3364314⟩,
  ⟨3033568,3364279⟩,
  ⟨3033528,3364244⟩,
  ⟨3033487,3364209⟩,
  ⟨3033446,3364174⟩,
  ⟨3033406,3364139⟩,
  ⟨3033365,3364104⟩,
  ⟨3033324,3364070⟩,
  ⟨3033283,3364035⟩,
  ⟨3033243,3364000⟩,
  ⟨3033202,3363965⟩,
  ⟨3033161,3363930⟩,
  ⟨3033121,3363895⟩,
  ⟨3033080,3363860⟩,
  ⟨3033039,3363825⟩,
  ⟨3032999,3363790⟩,
  ⟨3032958,3363756⟩,
  ⟨3032917,3363721⟩,
  ⟨3032877,3363686⟩,
  ⟨3032836,3363651⟩,
  ⟨3032795,3363616⟩,
  ⟨3032755,3363581⟩,
  ⟨3032714,3363546⟩,
  ⟨3032673,3363512⟩
]

theorem screenA118500Block15808_15840 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15808 screenA118500Boundary15840 screenA118500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15808 screenA118500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15840_15872 : List CellEndpoint := [
  ⟨3032633,3363477⟩,
  ⟨3032592,3363442⟩,
  ⟨3032551,3363407⟩,
  ⟨3032511,3363372⟩,
  ⟨3032470,3363337⟩,
  ⟨3032429,3363303⟩,
  ⟨3032389,3363268⟩,
  ⟨3032348,3363233⟩,
  ⟨3032307,3363198⟩,
  ⟨3032267,3363163⟩,
  ⟨3032226,3363128⟩,
  ⟨3032186,3363093⟩,
  ⟨3032145,3363059⟩,
  ⟨3032104,3363024⟩,
  ⟨3032064,3362989⟩,
  ⟨3032023,3362954⟩,
  ⟨3031982,3362919⟩,
  ⟨3031942,3362885⟩,
  ⟨3031901,3362850⟩,
  ⟨3031860,3362815⟩,
  ⟨3031820,3362780⟩,
  ⟨3031779,3362745⟩,
  ⟨3031739,3362710⟩,
  ⟨3031698,3362676⟩,
  ⟨3031657,3362641⟩,
  ⟨3031617,3362606⟩,
  ⟨3031576,3362571⟩,
  ⟨3031536,3362536⟩,
  ⟨3031495,3362502⟩,
  ⟨3031454,3362467⟩,
  ⟨3031414,3362432⟩,
  ⟨3031373,3362397⟩
]

theorem screenA118500Block15840_15872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15840 screenA118500Boundary15872 screenA118500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 15840 screenA118500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows15360_15424 : List CellEndpoint := screenA118500Rows15360_15392++screenA118500Rows15392_15424
theorem screenA118500Block15360_15424 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary15424 screenA118500Rows15360_15424 :=
  screenA118500Block15360_15392.append screenA118500Block15392_15424

def screenA118500Rows15424_15488 : List CellEndpoint := screenA118500Rows15424_15456++screenA118500Rows15456_15488
theorem screenA118500Block15424_15488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15424 screenA118500Boundary15488 screenA118500Rows15424_15488 :=
  screenA118500Block15424_15456.append screenA118500Block15456_15488

def screenA118500Rows15360_15488 : List CellEndpoint := screenA118500Rows15360_15424++screenA118500Rows15424_15488
theorem screenA118500Block15360_15488 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary15488 screenA118500Rows15360_15488 :=
  screenA118500Block15360_15424.append screenA118500Block15424_15488

def screenA118500Rows15488_15552 : List CellEndpoint := screenA118500Rows15488_15520++screenA118500Rows15520_15552
theorem screenA118500Block15488_15552 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15488 screenA118500Boundary15552 screenA118500Rows15488_15552 :=
  screenA118500Block15488_15520.append screenA118500Block15520_15552

def screenA118500Rows15552_15616 : List CellEndpoint := screenA118500Rows15552_15584++screenA118500Rows15584_15616
theorem screenA118500Block15552_15616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15552 screenA118500Boundary15616 screenA118500Rows15552_15616 :=
  screenA118500Block15552_15584.append screenA118500Block15584_15616

def screenA118500Rows15488_15616 : List CellEndpoint := screenA118500Rows15488_15552++screenA118500Rows15552_15616
theorem screenA118500Block15488_15616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15488 screenA118500Boundary15616 screenA118500Rows15488_15616 :=
  screenA118500Block15488_15552.append screenA118500Block15552_15616

def screenA118500Rows15360_15616 : List CellEndpoint := screenA118500Rows15360_15488++screenA118500Rows15488_15616
theorem screenA118500Block15360_15616 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary15616 screenA118500Rows15360_15616 :=
  screenA118500Block15360_15488.append screenA118500Block15488_15616

def screenA118500Rows15616_15680 : List CellEndpoint := screenA118500Rows15616_15648++screenA118500Rows15648_15680
theorem screenA118500Block15616_15680 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15616 screenA118500Boundary15680 screenA118500Rows15616_15680 :=
  screenA118500Block15616_15648.append screenA118500Block15648_15680

def screenA118500Rows15680_15744 : List CellEndpoint := screenA118500Rows15680_15712++screenA118500Rows15712_15744
theorem screenA118500Block15680_15744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15680 screenA118500Boundary15744 screenA118500Rows15680_15744 :=
  screenA118500Block15680_15712.append screenA118500Block15712_15744

def screenA118500Rows15616_15744 : List CellEndpoint := screenA118500Rows15616_15680++screenA118500Rows15680_15744
theorem screenA118500Block15616_15744 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15616 screenA118500Boundary15744 screenA118500Rows15616_15744 :=
  screenA118500Block15616_15680.append screenA118500Block15680_15744

def screenA118500Rows15744_15808 : List CellEndpoint := screenA118500Rows15744_15776++screenA118500Rows15776_15808
theorem screenA118500Block15744_15808 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15744 screenA118500Boundary15808 screenA118500Rows15744_15808 :=
  screenA118500Block15744_15776.append screenA118500Block15776_15808

def screenA118500Rows15808_15872 : List CellEndpoint := screenA118500Rows15808_15840++screenA118500Rows15840_15872
theorem screenA118500Block15808_15872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15808 screenA118500Boundary15872 screenA118500Rows15808_15872 :=
  screenA118500Block15808_15840.append screenA118500Block15840_15872

def screenA118500Rows15744_15872 : List CellEndpoint := screenA118500Rows15744_15808++screenA118500Rows15808_15872
theorem screenA118500Block15744_15872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15744 screenA118500Boundary15872 screenA118500Rows15744_15872 :=
  screenA118500Block15744_15808.append screenA118500Block15808_15872

def screenA118500Rows15616_15872 : List CellEndpoint := screenA118500Rows15616_15744++screenA118500Rows15744_15872
theorem screenA118500Block15616_15872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15616 screenA118500Boundary15872 screenA118500Rows15616_15872 :=
  screenA118500Block15616_15744.append screenA118500Block15744_15872

def screenA118500Rows15360_15872 : List CellEndpoint := screenA118500Rows15360_15616++screenA118500Rows15616_15872
theorem screenA118500Block15360_15872 : GridCertificateBlock screenA118500Parameters screenA118500Boundary15360 screenA118500Boundary15872 screenA118500Rows15360_15872 :=
  screenA118500Block15360_15616.append screenA118500Block15616_15872

end V8.RealModel.ScreenGrid
