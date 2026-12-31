import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows13824_13856 : List CellEndpoint := [
  ⟨3421913,3716121⟩,
  ⟨3421872,3716085⟩,
  ⟨3421831,3716048⟩,
  ⟨3421790,3716011⟩,
  ⟨3421749,3715975⟩,
  ⟨3421708,3715938⟩,
  ⟨3421667,3715902⟩,
  ⟨3421626,3715865⟩,
  ⟨3421585,3715829⟩,
  ⟨3421545,3715792⟩,
  ⟨3421504,3715756⟩,
  ⟨3421463,3715719⟩,
  ⟨3421422,3715682⟩,
  ⟨3421381,3715646⟩,
  ⟨3421340,3715609⟩,
  ⟨3421299,3715573⟩,
  ⟨3421258,3715536⟩,
  ⟨3421217,3715500⟩,
  ⟨3421176,3715463⟩,
  ⟨3421135,3715427⟩,
  ⟨3421094,3715390⟩,
  ⟨3421053,3715354⟩,
  ⟨3421013,3715317⟩,
  ⟨3420972,3715281⟩,
  ⟨3420931,3715244⟩,
  ⟨3420890,3715208⟩,
  ⟨3420849,3715171⟩,
  ⟨3420808,3715135⟩,
  ⟨3420767,3715098⟩,
  ⟨3420726,3715062⟩,
  ⟨3420685,3715025⟩,
  ⟨3420645,3714989⟩
]

theorem screenA322300Block13824_13856 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13824 screenA322300Boundary13856 screenA322300Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13824 screenA322300Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13856_13888 : List CellEndpoint := [
  ⟨3420604,3714952⟩,
  ⟨3420563,3714916⟩,
  ⟨3420522,3714879⟩,
  ⟨3420481,3714843⟩,
  ⟨3420440,3714806⟩,
  ⟨3420399,3714770⟩,
  ⟨3420358,3714733⟩,
  ⟨3420318,3714697⟩,
  ⟨3420277,3714660⟩,
  ⟨3420236,3714624⟩,
  ⟨3420195,3714587⟩,
  ⟨3420154,3714551⟩,
  ⟨3420113,3714514⟩,
  ⟨3420072,3714478⟩,
  ⟨3420032,3714441⟩,
  ⟨3419991,3714405⟩,
  ⟨3419950,3714368⟩,
  ⟨3419909,3714332⟩,
  ⟨3419868,3714295⟩,
  ⟨3419827,3714259⟩,
  ⟨3419787,3714222⟩,
  ⟨3419746,3714186⟩,
  ⟨3419705,3714150⟩,
  ⟨3419664,3714113⟩,
  ⟨3419623,3714077⟩,
  ⟨3419582,3714040⟩,
  ⟨3419542,3714004⟩,
  ⟨3419501,3713967⟩,
  ⟨3419460,3713931⟩,
  ⟨3419419,3713894⟩,
  ⟨3419378,3713858⟩,
  ⟨3419337,3713822⟩
]

theorem screenA322300Block13856_13888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13856 screenA322300Boundary13888 screenA322300Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13856 screenA322300Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13888_13920 : List CellEndpoint := [
  ⟨3419297,3713785⟩,
  ⟨3419256,3713749⟩,
  ⟨3419215,3713712⟩,
  ⟨3419174,3713676⟩,
  ⟨3419133,3713640⟩,
  ⟨3419093,3713603⟩,
  ⟨3419052,3713567⟩,
  ⟨3419011,3713530⟩,
  ⟨3418970,3713494⟩,
  ⟨3418930,3713457⟩,
  ⟨3418889,3713421⟩,
  ⟨3418848,3713385⟩,
  ⟨3418807,3713348⟩,
  ⟨3418766,3713312⟩,
  ⟨3418726,3713275⟩,
  ⟨3418685,3713239⟩,
  ⟨3418644,3713203⟩,
  ⟨3418603,3713166⟩,
  ⟨3418563,3713130⟩,
  ⟨3418522,3713094⟩,
  ⟨3418481,3713057⟩,
  ⟨3418440,3713021⟩,
  ⟨3418400,3712984⟩,
  ⟨3418359,3712948⟩,
  ⟨3418318,3712912⟩,
  ⟨3418277,3712875⟩,
  ⟨3418237,3712839⟩,
  ⟨3418196,3712803⟩,
  ⟨3418155,3712766⟩,
  ⟨3418114,3712730⟩,
  ⟨3418074,3712693⟩,
  ⟨3418033,3712657⟩
]

theorem screenA322300Block13888_13920 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13888 screenA322300Boundary13920 screenA322300Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13888 screenA322300Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13920_13952 : List CellEndpoint := [
  ⟨3417992,3712621⟩,
  ⟨3417951,3712584⟩,
  ⟨3417911,3712548⟩,
  ⟨3417870,3712512⟩,
  ⟨3417829,3712475⟩,
  ⟨3417788,3712439⟩,
  ⟨3417748,3712403⟩,
  ⟨3417707,3712366⟩,
  ⟨3417666,3712330⟩,
  ⟨3417626,3712294⟩,
  ⟨3417585,3712257⟩,
  ⟨3417544,3712221⟩,
  ⟨3417504,3712185⟩,
  ⟨3417463,3712148⟩,
  ⟨3417422,3712112⟩,
  ⟨3417381,3712076⟩,
  ⟨3417341,3712039⟩,
  ⟨3417300,3712003⟩,
  ⟨3417259,3711967⟩,
  ⟨3417219,3711930⟩,
  ⟨3417178,3711894⟩,
  ⟨3417137,3711858⟩,
  ⟨3417097,3711822⟩,
  ⟨3417056,3711785⟩,
  ⟨3417015,3711749⟩,
  ⟨3416975,3711713⟩,
  ⟨3416934,3711676⟩,
  ⟨3416893,3711640⟩,
  ⟨3416852,3711604⟩,
  ⟨3416812,3711568⟩,
  ⟨3416771,3711531⟩,
  ⟨3416730,3711495⟩
]

theorem screenA322300Block13920_13952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13920 screenA322300Boundary13952 screenA322300Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13920 screenA322300Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13952_13984 : List CellEndpoint := [
  ⟨3416690,3711459⟩,
  ⟨3416649,3711422⟩,
  ⟨3416608,3711386⟩,
  ⟨3416568,3711350⟩,
  ⟨3416527,3711314⟩,
  ⟨3416487,3711277⟩,
  ⟨3416446,3711241⟩,
  ⟨3416405,3711205⟩,
  ⟨3416365,3711169⟩,
  ⟨3416324,3711132⟩,
  ⟨3416283,3711096⟩,
  ⟨3416243,3711060⟩,
  ⟨3416202,3711023⟩,
  ⟨3416161,3710987⟩,
  ⟨3416121,3710951⟩,
  ⟨3416080,3710915⟩,
  ⟨3416040,3710879⟩,
  ⟨3415999,3710842⟩,
  ⟨3415958,3710806⟩,
  ⟨3415918,3710770⟩,
  ⟨3415877,3710734⟩,
  ⟨3415836,3710697⟩,
  ⟨3415796,3710661⟩,
  ⟨3415755,3710625⟩,
  ⟨3415715,3710589⟩,
  ⟨3415674,3710552⟩,
  ⟨3415633,3710516⟩,
  ⟨3415593,3710480⟩,
  ⟨3415552,3710444⟩,
  ⟨3415512,3710408⟩,
  ⟨3415471,3710371⟩,
  ⟨3415430,3710335⟩
]

theorem screenA322300Block13952_13984 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13952 screenA322300Boundary13984 screenA322300Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13952 screenA322300Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13984_14016 : List CellEndpoint := [
  ⟨3415390,3710299⟩,
  ⟨3415349,3710263⟩,
  ⟨3415309,3710227⟩,
  ⟨3415268,3710190⟩,
  ⟨3415227,3710154⟩,
  ⟨3415187,3710118⟩,
  ⟨3415146,3710082⟩,
  ⟨3415106,3710046⟩,
  ⟨3415065,3710009⟩,
  ⟨3415024,3709973⟩,
  ⟨3414984,3709937⟩,
  ⟨3414943,3709901⟩,
  ⟨3414903,3709865⟩,
  ⟨3414862,3709828⟩,
  ⟨3414822,3709792⟩,
  ⟨3414781,3709756⟩,
  ⟨3414740,3709720⟩,
  ⟨3414700,3709684⟩,
  ⟨3414659,3709648⟩,
  ⟨3414619,3709611⟩,
  ⟨3414578,3709575⟩,
  ⟨3414538,3709539⟩,
  ⟨3414497,3709503⟩,
  ⟨3414457,3709467⟩,
  ⟨3414416,3709431⟩,
  ⟨3414376,3709394⟩,
  ⟨3414335,3709358⟩,
  ⟨3414294,3709322⟩,
  ⟨3414254,3709286⟩,
  ⟨3414213,3709250⟩,
  ⟨3414173,3709214⟩,
  ⟨3414132,3709178⟩
]

theorem screenA322300Block13984_14016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13984 screenA322300Boundary14016 screenA322300Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 13984 screenA322300Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14016_14048 : List CellEndpoint := [
  ⟨3414092,3709142⟩,
  ⟨3414051,3709105⟩,
  ⟨3414011,3709069⟩,
  ⟨3413970,3709033⟩,
  ⟨3413930,3708997⟩,
  ⟨3413889,3708961⟩,
  ⟨3413849,3708925⟩,
  ⟨3413808,3708889⟩,
  ⟨3413768,3708853⟩,
  ⟨3413727,3708816⟩,
  ⟨3413687,3708780⟩,
  ⟨3413646,3708744⟩,
  ⟨3413606,3708708⟩,
  ⟨3413565,3708672⟩,
  ⟨3413525,3708636⟩,
  ⟨3413484,3708600⟩,
  ⟨3413444,3708564⟩,
  ⟨3413403,3708528⟩,
  ⟨3413363,3708491⟩,
  ⟨3413322,3708455⟩,
  ⟨3413282,3708419⟩,
  ⟨3413241,3708383⟩,
  ⟨3413201,3708347⟩,
  ⟨3413160,3708311⟩,
  ⟨3413120,3708275⟩,
  ⟨3413079,3708239⟩,
  ⟨3413039,3708203⟩,
  ⟨3412999,3708167⟩,
  ⟨3412958,3708131⟩,
  ⟨3412918,3708095⟩,
  ⟨3412877,3708059⟩,
  ⟨3412837,3708022⟩
]

theorem screenA322300Block14016_14048 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14016 screenA322300Boundary14048 screenA322300Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14016 screenA322300Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14048_14080 : List CellEndpoint := [
  ⟨3412796,3707986⟩,
  ⟨3412756,3707950⟩,
  ⟨3412715,3707914⟩,
  ⟨3412675,3707878⟩,
  ⟨3412635,3707842⟩,
  ⟨3412594,3707806⟩,
  ⟨3412554,3707770⟩,
  ⟨3412513,3707734⟩,
  ⟨3412473,3707698⟩,
  ⟨3412432,3707662⟩,
  ⟨3412392,3707626⟩,
  ⟨3412352,3707590⟩,
  ⟨3412311,3707554⟩,
  ⟨3412271,3707518⟩,
  ⟨3412230,3707482⟩,
  ⟨3412190,3707446⟩,
  ⟨3412149,3707410⟩,
  ⟨3412109,3707374⟩,
  ⟨3412069,3707338⟩,
  ⟨3412028,3707302⟩,
  ⟨3411988,3707266⟩,
  ⟨3411947,3707230⟩,
  ⟨3411907,3707194⟩,
  ⟨3411867,3707158⟩,
  ⟨3411826,3707122⟩,
  ⟨3411786,3707086⟩,
  ⟨3411745,3707050⟩,
  ⟨3411705,3707014⟩,
  ⟨3411665,3706978⟩,
  ⟨3411624,3706942⟩,
  ⟨3411584,3706906⟩,
  ⟨3411543,3706870⟩
]

theorem screenA322300Block14048_14080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14048 screenA322300Boundary14080 screenA322300Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14048 screenA322300Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14080_14112 : List CellEndpoint := [
  ⟨3411503,3706834⟩,
  ⟨3411463,3706798⟩,
  ⟨3411422,3706762⟩,
  ⟨3411382,3706726⟩,
  ⟨3411342,3706690⟩,
  ⟨3411301,3706654⟩,
  ⟨3411261,3706618⟩,
  ⟨3411221,3706582⟩,
  ⟨3411180,3706546⟩,
  ⟨3411140,3706510⟩,
  ⟨3411099,3706474⟩,
  ⟨3411059,3706438⟩,
  ⟨3411019,3706402⟩,
  ⟨3410978,3706366⟩,
  ⟨3410938,3706330⟩,
  ⟨3410898,3706294⟩,
  ⟨3410857,3706258⟩,
  ⟨3410817,3706222⟩,
  ⟨3410777,3706186⟩,
  ⟨3410736,3706150⟩,
  ⟨3410696,3706114⟩,
  ⟨3410656,3706078⟩,
  ⟨3410615,3706042⟩,
  ⟨3410575,3706006⟩,
  ⟨3410535,3705971⟩,
  ⟨3410494,3705935⟩,
  ⟨3410454,3705899⟩,
  ⟨3410414,3705863⟩,
  ⟨3410373,3705827⟩,
  ⟨3410333,3705791⟩,
  ⟨3410293,3705755⟩,
  ⟨3410252,3705719⟩
]

theorem screenA322300Block14080_14112 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14080 screenA322300Boundary14112 screenA322300Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14080 screenA322300Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14112_14144 : List CellEndpoint := [
  ⟨3410212,3705683⟩,
  ⟨3410172,3705647⟩,
  ⟨3410131,3705611⟩,
  ⟨3410091,3705575⟩,
  ⟨3410051,3705539⟩,
  ⟨3410011,3705504⟩,
  ⟨3409970,3705468⟩,
  ⟨3409930,3705432⟩,
  ⟨3409890,3705396⟩,
  ⟨3409849,3705360⟩,
  ⟨3409809,3705324⟩,
  ⟨3409769,3705288⟩,
  ⟨3409729,3705252⟩,
  ⟨3409688,3705216⟩,
  ⟨3409648,3705180⟩,
  ⟨3409608,3705145⟩,
  ⟨3409567,3705109⟩,
  ⟨3409527,3705073⟩,
  ⟨3409487,3705037⟩,
  ⟨3409447,3705001⟩,
  ⟨3409406,3704965⟩,
  ⟨3409366,3704929⟩,
  ⟨3409326,3704893⟩,
  ⟨3409286,3704858⟩,
  ⟨3409245,3704822⟩,
  ⟨3409205,3704786⟩,
  ⟨3409165,3704750⟩,
  ⟨3409125,3704714⟩,
  ⟨3409084,3704678⟩,
  ⟨3409044,3704642⟩,
  ⟨3409004,3704607⟩,
  ⟨3408964,3704571⟩
]

theorem screenA322300Block14112_14144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14112 screenA322300Boundary14144 screenA322300Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14112 screenA322300Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14144_14176 : List CellEndpoint := [
  ⟨3408923,3704535⟩,
  ⟨3408883,3704499⟩,
  ⟨3408843,3704463⟩,
  ⟨3408803,3704427⟩,
  ⟨3408762,3704392⟩,
  ⟨3408722,3704356⟩,
  ⟨3408682,3704320⟩,
  ⟨3408642,3704284⟩,
  ⟨3408601,3704248⟩,
  ⟨3408561,3704212⟩,
  ⟨3408521,3704177⟩,
  ⟨3408481,3704141⟩,
  ⟨3408441,3704105⟩,
  ⟨3408400,3704069⟩,
  ⟨3408360,3704033⟩,
  ⟨3408320,3703997⟩,
  ⟨3408280,3703962⟩,
  ⟨3408239,3703926⟩,
  ⟨3408199,3703890⟩,
  ⟨3408159,3703854⟩,
  ⟨3408119,3703818⟩,
  ⟨3408079,3703783⟩,
  ⟨3408039,3703747⟩,
  ⟨3407998,3703711⟩,
  ⟨3407958,3703675⟩,
  ⟨3407918,3703639⟩,
  ⟨3407878,3703604⟩,
  ⟨3407838,3703568⟩,
  ⟨3407797,3703532⟩,
  ⟨3407757,3703496⟩,
  ⟨3407717,3703461⟩,
  ⟨3407677,3703425⟩
]

theorem screenA322300Block14144_14176 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14144 screenA322300Boundary14176 screenA322300Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14144 screenA322300Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14176_14208 : List CellEndpoint := [
  ⟨3407637,3703389⟩,
  ⟨3407597,3703353⟩,
  ⟨3407556,3703317⟩,
  ⟨3407516,3703282⟩,
  ⟨3407476,3703246⟩,
  ⟨3407436,3703210⟩,
  ⟨3407396,3703174⟩,
  ⟨3407356,3703139⟩,
  ⟨3407315,3703103⟩,
  ⟨3407275,3703067⟩,
  ⟨3407235,3703031⟩,
  ⟨3407195,3702996⟩,
  ⟨3407155,3702960⟩,
  ⟨3407115,3702924⟩,
  ⟨3407075,3702888⟩,
  ⟨3407034,3702853⟩,
  ⟨3406994,3702817⟩,
  ⟨3406954,3702781⟩,
  ⟨3406914,3702745⟩,
  ⟨3406874,3702710⟩,
  ⟨3406834,3702674⟩,
  ⟨3406794,3702638⟩,
  ⟨3406753,3702602⟩,
  ⟨3406713,3702567⟩,
  ⟨3406673,3702531⟩,
  ⟨3406633,3702495⟩,
  ⟨3406593,3702460⟩,
  ⟨3406553,3702424⟩,
  ⟨3406513,3702388⟩,
  ⟨3406473,3702352⟩,
  ⟨3406433,3702317⟩,
  ⟨3406392,3702281⟩
]

theorem screenA322300Block14176_14208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14176 screenA322300Boundary14208 screenA322300Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14176 screenA322300Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14208_14240 : List CellEndpoint := [
  ⟨3406352,3702245⟩,
  ⟨3406312,3702210⟩,
  ⟨3406272,3702174⟩,
  ⟨3406232,3702138⟩,
  ⟨3406192,3702103⟩,
  ⟨3406152,3702067⟩,
  ⟨3406112,3702031⟩,
  ⟨3406072,3701995⟩,
  ⟨3406032,3701960⟩,
  ⟨3405991,3701924⟩,
  ⟨3405951,3701888⟩,
  ⟨3405911,3701853⟩,
  ⟨3405871,3701817⟩,
  ⟨3405831,3701781⟩,
  ⟨3405791,3701746⟩,
  ⟨3405751,3701710⟩,
  ⟨3405711,3701674⟩,
  ⟨3405671,3701639⟩,
  ⟨3405631,3701603⟩,
  ⟨3405591,3701567⟩,
  ⟨3405551,3701532⟩,
  ⟨3405511,3701496⟩,
  ⟨3405471,3701460⟩,
  ⟨3405431,3701425⟩,
  ⟨3405390,3701389⟩,
  ⟨3405350,3701353⟩,
  ⟨3405310,3701318⟩,
  ⟨3405270,3701282⟩,
  ⟨3405230,3701246⟩,
  ⟨3405190,3701211⟩,
  ⟨3405150,3701175⟩,
  ⟨3405110,3701140⟩
]

theorem screenA322300Block14208_14240 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14208 screenA322300Boundary14240 screenA322300Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14208 screenA322300Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14240_14272 : List CellEndpoint := [
  ⟨3405070,3701104⟩,
  ⟨3405030,3701068⟩,
  ⟨3404990,3701033⟩,
  ⟨3404950,3700997⟩,
  ⟨3404910,3700961⟩,
  ⟨3404870,3700926⟩,
  ⟨3404830,3700890⟩,
  ⟨3404790,3700855⟩,
  ⟨3404750,3700819⟩,
  ⟨3404710,3700783⟩,
  ⟨3404670,3700748⟩,
  ⟨3404630,3700712⟩,
  ⟨3404590,3700676⟩,
  ⟨3404550,3700641⟩,
  ⟨3404510,3700605⟩,
  ⟨3404470,3700570⟩,
  ⟨3404430,3700534⟩,
  ⟨3404390,3700498⟩,
  ⟨3404350,3700463⟩,
  ⟨3404310,3700427⟩,
  ⟨3404270,3700392⟩,
  ⟨3404230,3700356⟩,
  ⟨3404190,3700321⟩,
  ⟨3404150,3700285⟩,
  ⟨3404110,3700249⟩,
  ⟨3404070,3700214⟩,
  ⟨3404030,3700178⟩,
  ⟨3403990,3700143⟩,
  ⟨3403950,3700107⟩,
  ⟨3403910,3700071⟩,
  ⟨3403870,3700036⟩,
  ⟨3403830,3700000⟩
]

theorem screenA322300Block14240_14272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14240 screenA322300Boundary14272 screenA322300Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14240 screenA322300Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14272_14304 : List CellEndpoint := [
  ⟨3403790,3699965⟩,
  ⟨3403750,3699929⟩,
  ⟨3403710,3699894⟩,
  ⟨3403670,3699858⟩,
  ⟨3403630,3699823⟩,
  ⟨3403590,3699787⟩,
  ⟨3403551,3699751⟩,
  ⟨3403511,3699716⟩,
  ⟨3403471,3699680⟩,
  ⟨3403431,3699645⟩,
  ⟨3403391,3699609⟩,
  ⟨3403351,3699574⟩,
  ⟨3403311,3699538⟩,
  ⟨3403271,3699503⟩,
  ⟨3403231,3699467⟩,
  ⟨3403191,3699432⟩,
  ⟨3403151,3699396⟩,
  ⟨3403111,3699361⟩,
  ⟨3403071,3699325⟩,
  ⟨3403031,3699289⟩,
  ⟨3402991,3699254⟩,
  ⟨3402952,3699218⟩,
  ⟨3402912,3699183⟩,
  ⟨3402872,3699147⟩,
  ⟨3402832,3699112⟩,
  ⟨3402792,3699076⟩,
  ⟨3402752,3699041⟩,
  ⟨3402712,3699005⟩,
  ⟨3402672,3698970⟩,
  ⟨3402632,3698934⟩,
  ⟨3402592,3698899⟩,
  ⟨3402552,3698863⟩
]

theorem screenA322300Block14272_14304 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14272 screenA322300Boundary14304 screenA322300Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14272 screenA322300Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows14304_14336 : List CellEndpoint := [
  ⟨3402513,3698828⟩,
  ⟨3402473,3698792⟩,
  ⟨3402433,3698757⟩,
  ⟨3402393,3698721⟩,
  ⟨3402353,3698686⟩,
  ⟨3402313,3698650⟩,
  ⟨3402273,3698615⟩,
  ⟨3402233,3698579⟩,
  ⟨3402193,3698544⟩,
  ⟨3402154,3698509⟩,
  ⟨3402114,3698473⟩,
  ⟨3402074,3698438⟩,
  ⟨3402034,3698402⟩,
  ⟨3401994,3698367⟩,
  ⟨3401954,3698331⟩,
  ⟨3401914,3698296⟩,
  ⟨3401874,3698260⟩,
  ⟨3401835,3698225⟩,
  ⟨3401795,3698189⟩,
  ⟨3401755,3698154⟩,
  ⟨3401715,3698118⟩,
  ⟨3401675,3698083⟩,
  ⟨3401635,3698048⟩,
  ⟨3401596,3698012⟩,
  ⟨3401556,3697977⟩,
  ⟨3401516,3697941⟩,
  ⟨3401476,3697906⟩,
  ⟨3401436,3697870⟩,
  ⟨3401396,3697835⟩,
  ⟨3401356,3697799⟩,
  ⟨3401317,3697764⟩,
  ⟨3401277,3697729⟩
]

theorem screenA322300Block14304_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14304 screenA322300Boundary14336 screenA322300Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 14304 screenA322300Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows13824_13888 : List CellEndpoint := screenA322300Rows13824_13856++screenA322300Rows13856_13888
theorem screenA322300Block13824_13888 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13824 screenA322300Boundary13888 screenA322300Rows13824_13888 :=
  screenA322300Block13824_13856.append screenA322300Block13856_13888

def screenA322300Rows13888_13952 : List CellEndpoint := screenA322300Rows13888_13920++screenA322300Rows13920_13952
theorem screenA322300Block13888_13952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13888 screenA322300Boundary13952 screenA322300Rows13888_13952 :=
  screenA322300Block13888_13920.append screenA322300Block13920_13952

def screenA322300Rows13824_13952 : List CellEndpoint := screenA322300Rows13824_13888++screenA322300Rows13888_13952
theorem screenA322300Block13824_13952 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13824 screenA322300Boundary13952 screenA322300Rows13824_13952 :=
  screenA322300Block13824_13888.append screenA322300Block13888_13952

def screenA322300Rows13952_14016 : List CellEndpoint := screenA322300Rows13952_13984++screenA322300Rows13984_14016
theorem screenA322300Block13952_14016 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13952 screenA322300Boundary14016 screenA322300Rows13952_14016 :=
  screenA322300Block13952_13984.append screenA322300Block13984_14016

def screenA322300Rows14016_14080 : List CellEndpoint := screenA322300Rows14016_14048++screenA322300Rows14048_14080
theorem screenA322300Block14016_14080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14016 screenA322300Boundary14080 screenA322300Rows14016_14080 :=
  screenA322300Block14016_14048.append screenA322300Block14048_14080

def screenA322300Rows13952_14080 : List CellEndpoint := screenA322300Rows13952_14016++screenA322300Rows14016_14080
theorem screenA322300Block13952_14080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13952 screenA322300Boundary14080 screenA322300Rows13952_14080 :=
  screenA322300Block13952_14016.append screenA322300Block14016_14080

def screenA322300Rows13824_14080 : List CellEndpoint := screenA322300Rows13824_13952++screenA322300Rows13952_14080
theorem screenA322300Block13824_14080 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13824 screenA322300Boundary14080 screenA322300Rows13824_14080 :=
  screenA322300Block13824_13952.append screenA322300Block13952_14080

def screenA322300Rows14080_14144 : List CellEndpoint := screenA322300Rows14080_14112++screenA322300Rows14112_14144
theorem screenA322300Block14080_14144 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14080 screenA322300Boundary14144 screenA322300Rows14080_14144 :=
  screenA322300Block14080_14112.append screenA322300Block14112_14144

def screenA322300Rows14144_14208 : List CellEndpoint := screenA322300Rows14144_14176++screenA322300Rows14176_14208
theorem screenA322300Block14144_14208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14144 screenA322300Boundary14208 screenA322300Rows14144_14208 :=
  screenA322300Block14144_14176.append screenA322300Block14176_14208

def screenA322300Rows14080_14208 : List CellEndpoint := screenA322300Rows14080_14144++screenA322300Rows14144_14208
theorem screenA322300Block14080_14208 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14080 screenA322300Boundary14208 screenA322300Rows14080_14208 :=
  screenA322300Block14080_14144.append screenA322300Block14144_14208

def screenA322300Rows14208_14272 : List CellEndpoint := screenA322300Rows14208_14240++screenA322300Rows14240_14272
theorem screenA322300Block14208_14272 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14208 screenA322300Boundary14272 screenA322300Rows14208_14272 :=
  screenA322300Block14208_14240.append screenA322300Block14240_14272

def screenA322300Rows14272_14336 : List CellEndpoint := screenA322300Rows14272_14304++screenA322300Rows14304_14336
theorem screenA322300Block14272_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14272 screenA322300Boundary14336 screenA322300Rows14272_14336 :=
  screenA322300Block14272_14304.append screenA322300Block14304_14336

def screenA322300Rows14208_14336 : List CellEndpoint := screenA322300Rows14208_14272++screenA322300Rows14272_14336
theorem screenA322300Block14208_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14208 screenA322300Boundary14336 screenA322300Rows14208_14336 :=
  screenA322300Block14208_14272.append screenA322300Block14272_14336

def screenA322300Rows14080_14336 : List CellEndpoint := screenA322300Rows14080_14208++screenA322300Rows14208_14336
theorem screenA322300Block14080_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary14080 screenA322300Boundary14336 screenA322300Rows14080_14336 :=
  screenA322300Block14080_14208.append screenA322300Block14208_14336

def screenA322300Rows13824_14336 : List CellEndpoint := screenA322300Rows13824_14080++screenA322300Rows14080_14336
theorem screenA322300Block13824_14336 : GridCertificateBlock screenA322300Parameters screenA322300Boundary13824 screenA322300Boundary14336 screenA322300Rows13824_14336 :=
  screenA322300Block13824_14080.append screenA322300Block14080_14336

end V8.RealModel.ScreenGrid
