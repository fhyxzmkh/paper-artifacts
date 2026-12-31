import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows15360_15392 : List CellEndpoint := [
  ⟨3525765,3814647⟩,
  ⟨3525729,3814615⟩,
  ⟨3525693,3814582⟩,
  ⟨3525656,3814550⟩,
  ⟨3525620,3814518⟩,
  ⟨3525584,3814486⟩,
  ⟨3525548,3814454⟩,
  ⟨3525512,3814422⟩,
  ⟨3525476,3814390⟩,
  ⟨3525440,3814357⟩,
  ⟨3525403,3814325⟩,
  ⟨3525367,3814293⟩,
  ⟨3525331,3814261⟩,
  ⟨3525295,3814229⟩,
  ⟨3525259,3814197⟩,
  ⟨3525223,3814165⟩,
  ⟨3525187,3814132⟩,
  ⟨3525151,3814100⟩,
  ⟨3525114,3814068⟩,
  ⟨3525078,3814036⟩,
  ⟨3525042,3814004⟩,
  ⟨3525006,3813972⟩,
  ⟨3524970,3813940⟩,
  ⟨3524934,3813908⟩,
  ⟨3524898,3813876⟩,
  ⟨3524862,3813843⟩,
  ⟨3524826,3813811⟩,
  ⟨3524789,3813779⟩,
  ⟨3524753,3813747⟩,
  ⟨3524717,3813715⟩,
  ⟨3524681,3813683⟩,
  ⟨3524645,3813651⟩
]

theorem screenB570600Block15360_15392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary15392 screenB570600Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15360 screenB570600Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15392_15424 : List CellEndpoint := [
  ⟨3524609,3813619⟩,
  ⟨3524573,3813587⟩,
  ⟨3524537,3813554⟩,
  ⟨3524501,3813522⟩,
  ⟨3524465,3813490⟩,
  ⟨3524428,3813458⟩,
  ⟨3524392,3813426⟩,
  ⟨3524356,3813394⟩,
  ⟨3524320,3813362⟩,
  ⟨3524284,3813330⟩,
  ⟨3524248,3813298⟩,
  ⟨3524212,3813266⟩,
  ⟨3524176,3813234⟩,
  ⟨3524140,3813202⟩,
  ⟨3524104,3813169⟩,
  ⟨3524068,3813137⟩,
  ⟨3524032,3813105⟩,
  ⟨3523996,3813073⟩,
  ⟨3523960,3813041⟩,
  ⟨3523924,3813009⟩,
  ⟨3523887,3812977⟩,
  ⟨3523851,3812945⟩,
  ⟨3523815,3812913⟩,
  ⟨3523779,3812881⟩,
  ⟨3523743,3812849⟩,
  ⟨3523707,3812817⟩,
  ⟨3523671,3812785⟩,
  ⟨3523635,3812753⟩,
  ⟨3523599,3812721⟩,
  ⟨3523563,3812689⟩,
  ⟨3523527,3812657⟩,
  ⟨3523491,3812625⟩
]

theorem screenB570600Block15392_15424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15392 screenB570600Boundary15424 screenB570600Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15392 screenB570600Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15424_15456 : List CellEndpoint := [
  ⟨3523455,3812593⟩,
  ⟨3523419,3812560⟩,
  ⟨3523383,3812528⟩,
  ⟨3523347,3812496⟩,
  ⟨3523311,3812464⟩,
  ⟨3523275,3812432⟩,
  ⟨3523239,3812400⟩,
  ⟨3523203,3812368⟩,
  ⟨3523167,3812336⟩,
  ⟨3523131,3812304⟩,
  ⟨3523095,3812272⟩,
  ⟨3523059,3812240⟩,
  ⟨3523023,3812208⟩,
  ⟨3522987,3812176⟩,
  ⟨3522951,3812144⟩,
  ⟨3522915,3812112⟩,
  ⟨3522879,3812080⟩,
  ⟨3522843,3812048⟩,
  ⟨3522807,3812016⟩,
  ⟨3522771,3811984⟩,
  ⟨3522735,3811952⟩,
  ⟨3522699,3811920⟩,
  ⟨3522663,3811888⟩,
  ⟨3522627,3811856⟩,
  ⟨3522591,3811824⟩,
  ⟨3522555,3811792⟩,
  ⟨3522519,3811760⟩,
  ⟨3522483,3811728⟩,
  ⟨3522447,3811696⟩,
  ⟨3522411,3811664⟩,
  ⟨3522375,3811632⟩,
  ⟨3522339,3811600⟩
]

theorem screenB570600Block15424_15456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15424 screenB570600Boundary15456 screenB570600Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15424 screenB570600Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15456_15488 : List CellEndpoint := [
  ⟨3522303,3811568⟩,
  ⟨3522267,3811536⟩,
  ⟨3522231,3811504⟩,
  ⟨3522195,3811472⟩,
  ⟨3522159,3811440⟩,
  ⟨3522123,3811408⟩,
  ⟨3522087,3811376⟩,
  ⟨3522051,3811344⟩,
  ⟨3522015,3811312⟩,
  ⟨3521979,3811280⟩,
  ⟨3521943,3811249⟩,
  ⟨3521907,3811217⟩,
  ⟨3521871,3811185⟩,
  ⟨3521835,3811153⟩,
  ⟨3521799,3811121⟩,
  ⟨3521763,3811089⟩,
  ⟨3521727,3811057⟩,
  ⟨3521691,3811025⟩,
  ⟨3521655,3810993⟩,
  ⟨3521619,3810961⟩,
  ⟨3521584,3810929⟩,
  ⟨3521548,3810897⟩,
  ⟨3521512,3810865⟩,
  ⟨3521476,3810833⟩,
  ⟨3521440,3810801⟩,
  ⟨3521404,3810769⟩,
  ⟨3521368,3810737⟩,
  ⟨3521332,3810705⟩,
  ⟨3521296,3810673⟩,
  ⟨3521260,3810642⟩,
  ⟨3521224,3810610⟩,
  ⟨3521188,3810578⟩
]

theorem screenB570600Block15456_15488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15456 screenB570600Boundary15488 screenB570600Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15456 screenB570600Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15488_15520 : List CellEndpoint := [
  ⟨3521152,3810546⟩,
  ⟨3521116,3810514⟩,
  ⟨3521081,3810482⟩,
  ⟨3521045,3810450⟩,
  ⟨3521009,3810418⟩,
  ⟨3520973,3810386⟩,
  ⟨3520937,3810354⟩,
  ⟨3520901,3810322⟩,
  ⟨3520865,3810290⟩,
  ⟨3520829,3810259⟩,
  ⟨3520793,3810227⟩,
  ⟨3520757,3810195⟩,
  ⟨3520722,3810163⟩,
  ⟨3520686,3810131⟩,
  ⟨3520650,3810099⟩,
  ⟨3520614,3810067⟩,
  ⟨3520578,3810035⟩,
  ⟨3520542,3810003⟩,
  ⟨3520506,3809972⟩,
  ⟨3520470,3809940⟩,
  ⟨3520434,3809908⟩,
  ⟨3520399,3809876⟩,
  ⟨3520363,3809844⟩,
  ⟨3520327,3809812⟩,
  ⟨3520291,3809780⟩,
  ⟨3520255,3809748⟩,
  ⟨3520219,3809716⟩,
  ⟨3520183,3809685⟩,
  ⟨3520147,3809653⟩,
  ⟨3520112,3809621⟩,
  ⟨3520076,3809589⟩,
  ⟨3520040,3809557⟩
]

theorem screenB570600Block15488_15520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15488 screenB570600Boundary15520 screenB570600Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15488 screenB570600Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15520_15552 : List CellEndpoint := [
  ⟨3520004,3809525⟩,
  ⟨3519968,3809493⟩,
  ⟨3519932,3809462⟩,
  ⟨3519896,3809430⟩,
  ⟨3519861,3809398⟩,
  ⟨3519825,3809366⟩,
  ⟨3519789,3809334⟩,
  ⟨3519753,3809302⟩,
  ⟨3519717,3809270⟩,
  ⟨3519681,3809239⟩,
  ⟨3519645,3809207⟩,
  ⟨3519610,3809175⟩,
  ⟨3519574,3809143⟩,
  ⟨3519538,3809111⟩,
  ⟨3519502,3809079⟩,
  ⟨3519466,3809048⟩,
  ⟨3519430,3809016⟩,
  ⟨3519395,3808984⟩,
  ⟨3519359,3808952⟩,
  ⟨3519323,3808920⟩,
  ⟨3519287,3808888⟩,
  ⟨3519251,3808857⟩,
  ⟨3519215,3808825⟩,
  ⟨3519180,3808793⟩,
  ⟨3519144,3808761⟩,
  ⟨3519108,3808729⟩,
  ⟨3519072,3808697⟩,
  ⟨3519036,3808666⟩,
  ⟨3519001,3808634⟩,
  ⟨3518965,3808602⟩,
  ⟨3518929,3808570⟩,
  ⟨3518893,3808538⟩
]

theorem screenB570600Block15520_15552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15520 screenB570600Boundary15552 screenB570600Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15520 screenB570600Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15552_15584 : List CellEndpoint := [
  ⟨3518857,3808507⟩,
  ⟨3518822,3808475⟩,
  ⟨3518786,3808443⟩,
  ⟨3518750,3808411⟩,
  ⟨3518714,3808379⟩,
  ⟨3518678,3808348⟩,
  ⟨3518643,3808316⟩,
  ⟨3518607,3808284⟩,
  ⟨3518571,3808252⟩,
  ⟨3518535,3808220⟩,
  ⟨3518499,3808189⟩,
  ⟨3518464,3808157⟩,
  ⟨3518428,3808125⟩,
  ⟨3518392,3808093⟩,
  ⟨3518356,3808061⟩,
  ⟨3518321,3808030⟩,
  ⟨3518285,3807998⟩,
  ⟨3518249,3807966⟩,
  ⟨3518213,3807934⟩,
  ⟨3518177,3807903⟩,
  ⟨3518142,3807871⟩,
  ⟨3518106,3807839⟩,
  ⟨3518070,3807807⟩,
  ⟨3518034,3807776⟩,
  ⟨3517999,3807744⟩,
  ⟨3517963,3807712⟩,
  ⟨3517927,3807680⟩,
  ⟨3517891,3807648⟩,
  ⟨3517856,3807617⟩,
  ⟨3517820,3807585⟩,
  ⟨3517784,3807553⟩,
  ⟨3517748,3807521⟩
]

theorem screenB570600Block15552_15584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15552 screenB570600Boundary15584 screenB570600Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15552 screenB570600Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15584_15616 : List CellEndpoint := [
  ⟨3517713,3807490⟩,
  ⟨3517677,3807458⟩,
  ⟨3517641,3807426⟩,
  ⟨3517605,3807394⟩,
  ⟨3517570,3807363⟩,
  ⟨3517534,3807331⟩,
  ⟨3517498,3807299⟩,
  ⟨3517462,3807268⟩,
  ⟨3517427,3807236⟩,
  ⟨3517391,3807204⟩,
  ⟨3517355,3807172⟩,
  ⟨3517319,3807141⟩,
  ⟨3517284,3807109⟩,
  ⟨3517248,3807077⟩,
  ⟨3517212,3807045⟩,
  ⟨3517177,3807014⟩,
  ⟨3517141,3806982⟩,
  ⟨3517105,3806950⟩,
  ⟨3517069,3806919⟩,
  ⟨3517034,3806887⟩,
  ⟨3516998,3806855⟩,
  ⟨3516962,3806823⟩,
  ⟨3516927,3806792⟩,
  ⟨3516891,3806760⟩,
  ⟨3516855,3806728⟩,
  ⟨3516819,3806697⟩,
  ⟨3516784,3806665⟩,
  ⟨3516748,3806633⟩,
  ⟨3516712,3806601⟩,
  ⟨3516677,3806570⟩,
  ⟨3516641,3806538⟩,
  ⟨3516605,3806506⟩
]

theorem screenB570600Block15584_15616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15584 screenB570600Boundary15616 screenB570600Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15584 screenB570600Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15616_15648 : List CellEndpoint := [
  ⟨3516570,3806475⟩,
  ⟨3516534,3806443⟩,
  ⟨3516498,3806411⟩,
  ⟨3516462,3806380⟩,
  ⟨3516427,3806348⟩,
  ⟨3516391,3806316⟩,
  ⟨3516355,3806285⟩,
  ⟨3516320,3806253⟩,
  ⟨3516284,3806221⟩,
  ⟨3516248,3806190⟩,
  ⟨3516213,3806158⟩,
  ⟨3516177,3806126⟩,
  ⟨3516141,3806095⟩,
  ⟨3516106,3806063⟩,
  ⟨3516070,3806031⟩,
  ⟨3516034,3806000⟩,
  ⟨3515999,3805968⟩,
  ⟨3515963,3805936⟩,
  ⟨3515927,3805905⟩,
  ⟨3515892,3805873⟩,
  ⟨3515856,3805841⟩,
  ⟨3515820,3805810⟩,
  ⟨3515785,3805778⟩,
  ⟨3515749,3805746⟩,
  ⟨3515713,3805715⟩,
  ⟨3515678,3805683⟩,
  ⟨3515642,3805651⟩,
  ⟨3515606,3805620⟩,
  ⟨3515571,3805588⟩,
  ⟨3515535,3805556⟩,
  ⟨3515500,3805525⟩,
  ⟨3515464,3805493⟩
]

theorem screenB570600Block15616_15648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15616 screenB570600Boundary15648 screenB570600Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15616 screenB570600Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15648_15680 : List CellEndpoint := [
  ⟨3515428,3805462⟩,
  ⟨3515393,3805430⟩,
  ⟨3515357,3805398⟩,
  ⟨3515321,3805367⟩,
  ⟨3515286,3805335⟩,
  ⟨3515250,3805303⟩,
  ⟨3515214,3805272⟩,
  ⟨3515179,3805240⟩,
  ⟨3515143,3805209⟩,
  ⟨3515108,3805177⟩,
  ⟨3515072,3805145⟩,
  ⟨3515036,3805114⟩,
  ⟨3515001,3805082⟩,
  ⟨3514965,3805050⟩,
  ⟨3514930,3805019⟩,
  ⟨3514894,3804987⟩,
  ⟨3514858,3804956⟩,
  ⟨3514823,3804924⟩,
  ⟨3514787,3804892⟩,
  ⟨3514752,3804861⟩,
  ⟨3514716,3804829⟩,
  ⟨3514680,3804798⟩,
  ⟨3514645,3804766⟩,
  ⟨3514609,3804734⟩,
  ⟨3514574,3804703⟩,
  ⟨3514538,3804671⟩,
  ⟨3514502,3804640⟩,
  ⟨3514467,3804608⟩,
  ⟨3514431,3804577⟩,
  ⟨3514396,3804545⟩,
  ⟨3514360,3804513⟩,
  ⟨3514324,3804482⟩
]

theorem screenB570600Block15648_15680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15648 screenB570600Boundary15680 screenB570600Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15648 screenB570600Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15680_15712 : List CellEndpoint := [
  ⟨3514289,3804450⟩,
  ⟨3514253,3804419⟩,
  ⟨3514218,3804387⟩,
  ⟨3514182,3804355⟩,
  ⟨3514147,3804324⟩,
  ⟨3514111,3804292⟩,
  ⟨3514075,3804261⟩,
  ⟨3514040,3804229⟩,
  ⟨3514004,3804198⟩,
  ⟨3513969,3804166⟩,
  ⟨3513933,3804135⟩,
  ⟨3513898,3804103⟩,
  ⟨3513862,3804071⟩,
  ⟨3513826,3804040⟩,
  ⟨3513791,3804008⟩,
  ⟨3513755,3803977⟩,
  ⟨3513720,3803945⟩,
  ⟨3513684,3803914⟩,
  ⟨3513649,3803882⟩,
  ⟨3513613,3803851⟩,
  ⟨3513578,3803819⟩,
  ⟨3513542,3803788⟩,
  ⟨3513507,3803756⟩,
  ⟨3513471,3803724⟩,
  ⟨3513436,3803693⟩,
  ⟨3513400,3803661⟩,
  ⟨3513364,3803630⟩,
  ⟨3513329,3803598⟩,
  ⟨3513293,3803567⟩,
  ⟨3513258,3803535⟩,
  ⟨3513222,3803504⟩,
  ⟨3513187,3803472⟩
]

theorem screenB570600Block15680_15712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15680 screenB570600Boundary15712 screenB570600Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15680 screenB570600Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15712_15744 : List CellEndpoint := [
  ⟨3513151,3803441⟩,
  ⟨3513116,3803409⟩,
  ⟨3513080,3803378⟩,
  ⟨3513045,3803346⟩,
  ⟨3513009,3803315⟩,
  ⟨3512974,3803283⟩,
  ⟨3512938,3803252⟩,
  ⟨3512903,3803220⟩,
  ⟨3512867,3803189⟩,
  ⟨3512832,3803157⟩,
  ⟨3512796,3803126⟩,
  ⟨3512761,3803094⟩,
  ⟨3512725,3803063⟩,
  ⟨3512690,3803031⟩,
  ⟨3512654,3803000⟩,
  ⟨3512619,3802968⟩,
  ⟨3512583,3802937⟩,
  ⟨3512548,3802905⟩,
  ⟨3512512,3802874⟩,
  ⟨3512477,3802842⟩,
  ⟨3512441,3802811⟩,
  ⟨3512406,3802779⟩,
  ⟨3512370,3802748⟩,
  ⟨3512335,3802716⟩,
  ⟨3512299,3802685⟩,
  ⟨3512264,3802653⟩,
  ⟨3512228,3802622⟩,
  ⟨3512193,3802590⟩,
  ⟨3512157,3802559⟩,
  ⟨3512122,3802527⟩,
  ⟨3512087,3802496⟩,
  ⟨3512051,3802464⟩
]

theorem screenB570600Block15712_15744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15712 screenB570600Boundary15744 screenB570600Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15712 screenB570600Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15744_15776 : List CellEndpoint := [
  ⟨3512016,3802433⟩,
  ⟨3511980,3802402⟩,
  ⟨3511945,3802370⟩,
  ⟨3511909,3802339⟩,
  ⟨3511874,3802307⟩,
  ⟨3511838,3802276⟩,
  ⟨3511803,3802244⟩,
  ⟨3511767,3802213⟩,
  ⟨3511732,3802181⟩,
  ⟨3511697,3802150⟩,
  ⟨3511661,3802118⟩,
  ⟨3511626,3802087⟩,
  ⟨3511590,3802056⟩,
  ⟨3511555,3802024⟩,
  ⟨3511519,3801993⟩,
  ⟨3511484,3801961⟩,
  ⟨3511448,3801930⟩,
  ⟨3511413,3801898⟩,
  ⟨3511378,3801867⟩,
  ⟨3511342,3801836⟩,
  ⟨3511307,3801804⟩,
  ⟨3511271,3801773⟩,
  ⟨3511236,3801741⟩,
  ⟨3511200,3801710⟩,
  ⟨3511165,3801678⟩,
  ⟨3511130,3801647⟩,
  ⟨3511094,3801616⟩,
  ⟨3511059,3801584⟩,
  ⟨3511023,3801553⟩,
  ⟨3510988,3801521⟩,
  ⟨3510952,3801490⟩,
  ⟨3510917,3801459⟩
]

theorem screenB570600Block15744_15776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15744 screenB570600Boundary15776 screenB570600Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15744 screenB570600Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15776_15808 : List CellEndpoint := [
  ⟨3510882,3801427⟩,
  ⟨3510846,3801396⟩,
  ⟨3510811,3801364⟩,
  ⟨3510775,3801333⟩,
  ⟨3510740,3801302⟩,
  ⟨3510705,3801270⟩,
  ⟨3510669,3801239⟩,
  ⟨3510634,3801207⟩,
  ⟨3510598,3801176⟩,
  ⟨3510563,3801145⟩,
  ⟨3510528,3801113⟩,
  ⟨3510492,3801082⟩,
  ⟨3510457,3801050⟩,
  ⟨3510421,3801019⟩,
  ⟨3510386,3800988⟩,
  ⟨3510351,3800956⟩,
  ⟨3510315,3800925⟩,
  ⟨3510280,3800893⟩,
  ⟨3510244,3800862⟩,
  ⟨3510209,3800831⟩,
  ⟨3510174,3800799⟩,
  ⟨3510138,3800768⟩,
  ⟨3510103,3800737⟩,
  ⟨3510068,3800705⟩,
  ⟨3510032,3800674⟩,
  ⟨3509997,3800643⟩,
  ⟨3509961,3800611⟩,
  ⟨3509926,3800580⟩,
  ⟨3509891,3800548⟩,
  ⟨3509855,3800517⟩,
  ⟨3509820,3800486⟩,
  ⟨3509785,3800454⟩
]

theorem screenB570600Block15776_15808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15776 screenB570600Boundary15808 screenB570600Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15776 screenB570600Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15808_15840 : List CellEndpoint := [
  ⟨3509749,3800423⟩,
  ⟨3509714,3800392⟩,
  ⟨3509679,3800360⟩,
  ⟨3509643,3800329⟩,
  ⟨3509608,3800298⟩,
  ⟨3509572,3800266⟩,
  ⟨3509537,3800235⟩,
  ⟨3509502,3800204⟩,
  ⟨3509466,3800172⟩,
  ⟨3509431,3800141⟩,
  ⟨3509396,3800110⟩,
  ⟨3509360,3800078⟩,
  ⟨3509325,3800047⟩,
  ⟨3509290,3800016⟩,
  ⟨3509254,3799984⟩,
  ⟨3509219,3799953⟩,
  ⟨3509184,3799922⟩,
  ⟨3509148,3799890⟩,
  ⟨3509113,3799859⟩,
  ⟨3509078,3799828⟩,
  ⟨3509042,3799796⟩,
  ⟨3509007,3799765⟩,
  ⟨3508972,3799734⟩,
  ⟨3508936,3799702⟩,
  ⟨3508901,3799671⟩,
  ⟨3508866,3799640⟩,
  ⟨3508831,3799609⟩,
  ⟨3508795,3799577⟩,
  ⟨3508760,3799546⟩,
  ⟨3508725,3799515⟩,
  ⟨3508689,3799483⟩,
  ⟨3508654,3799452⟩
]

theorem screenB570600Block15808_15840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15808 screenB570600Boundary15840 screenB570600Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15808 screenB570600Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15840_15872 : List CellEndpoint := [
  ⟨3508619,3799421⟩,
  ⟨3508583,3799389⟩,
  ⟨3508548,3799358⟩,
  ⟨3508513,3799327⟩,
  ⟨3508478,3799296⟩,
  ⟨3508442,3799264⟩,
  ⟨3508407,3799233⟩,
  ⟨3508372,3799202⟩,
  ⟨3508336,3799170⟩,
  ⟨3508301,3799139⟩,
  ⟨3508266,3799108⟩,
  ⟨3508231,3799077⟩,
  ⟨3508195,3799045⟩,
  ⟨3508160,3799014⟩,
  ⟨3508125,3798983⟩,
  ⟨3508089,3798952⟩,
  ⟨3508054,3798920⟩,
  ⟨3508019,3798889⟩,
  ⟨3507984,3798858⟩,
  ⟨3507948,3798826⟩,
  ⟨3507913,3798795⟩,
  ⟨3507878,3798764⟩,
  ⟨3507843,3798733⟩,
  ⟨3507807,3798701⟩,
  ⟨3507772,3798670⟩,
  ⟨3507737,3798639⟩,
  ⟨3507702,3798608⟩,
  ⟨3507666,3798576⟩,
  ⟨3507631,3798545⟩,
  ⟨3507596,3798514⟩,
  ⟨3507561,3798483⟩,
  ⟨3507525,3798451⟩
]

theorem screenB570600Block15840_15872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15840 screenB570600Boundary15872 screenB570600Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15840 screenB570600Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15872_15904 : List CellEndpoint := [
  ⟨3507490,3798420⟩,
  ⟨3507455,3798389⟩,
  ⟨3507420,3798358⟩,
  ⟨3507384,3798327⟩,
  ⟨3507349,3798295⟩,
  ⟨3507314,3798264⟩,
  ⟨3507279,3798233⟩,
  ⟨3507243,3798202⟩,
  ⟨3507208,3798170⟩,
  ⟨3507173,3798139⟩,
  ⟨3507138,3798108⟩,
  ⟨3507102,3798077⟩,
  ⟨3507067,3798046⟩,
  ⟨3507032,3798014⟩,
  ⟨3506997,3797983⟩,
  ⟨3506962,3797952⟩,
  ⟨3506926,3797921⟩,
  ⟨3506891,3797889⟩,
  ⟨3506856,3797858⟩,
  ⟨3506821,3797827⟩,
  ⟨3506786,3797796⟩,
  ⟨3506750,3797765⟩,
  ⟨3506715,3797733⟩,
  ⟨3506680,3797702⟩,
  ⟨3506645,3797671⟩,
  ⟨3506610,3797640⟩,
  ⟨3506574,3797609⟩,
  ⟨3506539,3797577⟩,
  ⟨3506504,3797546⟩,
  ⟨3506469,3797515⟩,
  ⟨3506434,3797484⟩,
  ⟨3506398,3797453⟩
]

theorem screenB570600Block15872_15904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15872 screenB570600Boundary15904 screenB570600Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15872 screenB570600Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15904_15936 : List CellEndpoint := [
  ⟨3506363,3797422⟩,
  ⟨3506328,3797390⟩,
  ⟨3506293,3797359⟩,
  ⟨3506258,3797328⟩,
  ⟨3506222,3797297⟩,
  ⟨3506187,3797266⟩,
  ⟨3506152,3797234⟩,
  ⟨3506117,3797203⟩,
  ⟨3506082,3797172⟩,
  ⟨3506047,3797141⟩,
  ⟨3506011,3797110⟩,
  ⟨3505976,3797079⟩,
  ⟨3505941,3797047⟩,
  ⟨3505906,3797016⟩,
  ⟨3505871,3796985⟩,
  ⟨3505836,3796954⟩,
  ⟨3505800,3796923⟩,
  ⟨3505765,3796892⟩,
  ⟨3505730,3796861⟩,
  ⟨3505695,3796829⟩,
  ⟨3505660,3796798⟩,
  ⟨3505625,3796767⟩,
  ⟨3505589,3796736⟩,
  ⟨3505554,3796705⟩,
  ⟨3505519,3796674⟩,
  ⟨3505484,3796642⟩,
  ⟨3505449,3796611⟩,
  ⟨3505414,3796580⟩,
  ⟨3505378,3796549⟩,
  ⟨3505343,3796518⟩,
  ⟨3505308,3796487⟩,
  ⟨3505273,3796456⟩
]

theorem screenB570600Block15904_15936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15904 screenB570600Boundary15936 screenB570600Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15904 screenB570600Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15936_15968 : List CellEndpoint := [
  ⟨3505238,3796425⟩,
  ⟨3505203,3796393⟩,
  ⟨3505168,3796362⟩,
  ⟨3505133,3796331⟩,
  ⟨3505097,3796300⟩,
  ⟨3505062,3796269⟩,
  ⟨3505027,3796238⟩,
  ⟨3504992,3796207⟩,
  ⟨3504957,3796176⟩,
  ⟨3504922,3796144⟩,
  ⟨3504887,3796113⟩,
  ⟨3504852,3796082⟩,
  ⟨3504816,3796051⟩,
  ⟨3504781,3796020⟩,
  ⟨3504746,3795989⟩,
  ⟨3504711,3795958⟩,
  ⟨3504676,3795927⟩,
  ⟨3504641,3795896⟩,
  ⟨3504606,3795865⟩,
  ⟨3504571,3795833⟩,
  ⟨3504536,3795802⟩,
  ⟨3504500,3795771⟩,
  ⟨3504465,3795740⟩,
  ⟨3504430,3795709⟩,
  ⟨3504395,3795678⟩,
  ⟨3504360,3795647⟩,
  ⟨3504325,3795616⟩,
  ⟨3504290,3795585⟩,
  ⟨3504255,3795554⟩,
  ⟨3504220,3795523⟩,
  ⟨3504185,3795492⟩,
  ⟨3504149,3795460⟩
]

theorem screenB570600Block15936_15968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15936 screenB570600Boundary15968 screenB570600Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15936 screenB570600Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15968_16000 : List CellEndpoint := [
  ⟨3504114,3795429⟩,
  ⟨3504079,3795398⟩,
  ⟨3504044,3795367⟩,
  ⟨3504009,3795336⟩,
  ⟨3503974,3795305⟩,
  ⟨3503939,3795274⟩,
  ⟨3503904,3795243⟩,
  ⟨3503869,3795212⟩,
  ⟨3503834,3795181⟩,
  ⟨3503799,3795150⟩,
  ⟨3503764,3795119⟩,
  ⟨3503729,3795088⟩,
  ⟨3503694,3795057⟩,
  ⟨3503658,3795026⟩,
  ⟨3503623,3794995⟩,
  ⟨3503588,3794963⟩,
  ⟨3503553,3794932⟩,
  ⟨3503518,3794901⟩,
  ⟨3503483,3794870⟩,
  ⟨3503448,3794839⟩,
  ⟨3503413,3794808⟩,
  ⟨3503378,3794777⟩,
  ⟨3503343,3794746⟩,
  ⟨3503308,3794715⟩,
  ⟨3503273,3794684⟩,
  ⟨3503238,3794653⟩,
  ⟨3503203,3794622⟩,
  ⟨3503168,3794591⟩,
  ⟨3503133,3794560⟩,
  ⟨3503098,3794529⟩,
  ⟨3503063,3794498⟩,
  ⟨3503028,3794467⟩
]

theorem screenB570600Block15968_16000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15968 screenB570600Boundary16000 screenB570600Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 15968 screenB570600Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16000_16032 : List CellEndpoint := [
  ⟨3502993,3794436⟩,
  ⟨3502958,3794405⟩,
  ⟨3502923,3794374⟩,
  ⟨3502888,3794343⟩,
  ⟨3502853,3794312⟩,
  ⟨3502818,3794281⟩,
  ⟨3502783,3794250⟩,
  ⟨3502748,3794219⟩,
  ⟨3502713,3794188⟩,
  ⟨3502678,3794157⟩,
  ⟨3502643,3794126⟩,
  ⟨3502608,3794095⟩,
  ⟨3502572,3794064⟩,
  ⟨3502537,3794033⟩,
  ⟨3502502,3794002⟩,
  ⟨3502467,3793971⟩,
  ⟨3502432,3793940⟩,
  ⟨3502397,3793909⟩,
  ⟨3502362,3793878⟩,
  ⟨3502327,3793847⟩,
  ⟨3502292,3793816⟩,
  ⟨3502258,3793785⟩,
  ⟨3502223,3793754⟩,
  ⟨3502188,3793723⟩,
  ⟨3502153,3793692⟩,
  ⟨3502118,3793661⟩,
  ⟨3502083,3793630⟩,
  ⟨3502048,3793599⟩,
  ⟨3502013,3793568⟩,
  ⟨3501978,3793537⟩,
  ⟨3501943,3793506⟩,
  ⟨3501908,3793475⟩
]

theorem screenB570600Block16000_16032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16000 screenB570600Boundary16032 screenB570600Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16000 screenB570600Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16032_16064 : List CellEndpoint := [
  ⟨3501873,3793444⟩,
  ⟨3501838,3793413⟩,
  ⟨3501803,3793382⟩,
  ⟨3501768,3793351⟩,
  ⟨3501733,3793320⟩,
  ⟨3501698,3793289⟩,
  ⟨3501663,3793259⟩,
  ⟨3501628,3793228⟩,
  ⟨3501593,3793197⟩,
  ⟨3501558,3793166⟩,
  ⟨3501523,3793135⟩,
  ⟨3501488,3793104⟩,
  ⟨3501453,3793073⟩,
  ⟨3501418,3793042⟩,
  ⟨3501383,3793011⟩,
  ⟨3501348,3792980⟩,
  ⟨3501313,3792949⟩,
  ⟨3501278,3792918⟩,
  ⟨3501243,3792887⟩,
  ⟨3501209,3792856⟩,
  ⟨3501174,3792825⟩,
  ⟨3501139,3792794⟩,
  ⟨3501104,3792764⟩,
  ⟨3501069,3792733⟩,
  ⟨3501034,3792702⟩,
  ⟨3500999,3792671⟩,
  ⟨3500964,3792640⟩,
  ⟨3500929,3792609⟩,
  ⟨3500894,3792578⟩,
  ⟨3500859,3792547⟩,
  ⟨3500824,3792516⟩,
  ⟨3500789,3792485⟩
]

theorem screenB570600Block16032_16064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16032 screenB570600Boundary16064 screenB570600Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16032 screenB570600Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16064_16096 : List CellEndpoint := [
  ⟨3500754,3792454⟩,
  ⟨3500720,3792423⟩,
  ⟨3500685,3792393⟩,
  ⟨3500650,3792362⟩,
  ⟨3500615,3792331⟩,
  ⟨3500580,3792300⟩,
  ⟨3500545,3792269⟩,
  ⟨3500510,3792238⟩,
  ⟨3500475,3792207⟩,
  ⟨3500440,3792176⟩,
  ⟨3500405,3792145⟩,
  ⟨3500370,3792114⟩,
  ⟨3500336,3792084⟩,
  ⟨3500301,3792053⟩,
  ⟨3500266,3792022⟩,
  ⟨3500231,3791991⟩,
  ⟨3500196,3791960⟩,
  ⟨3500161,3791929⟩,
  ⟨3500126,3791898⟩,
  ⟨3500091,3791867⟩,
  ⟨3500056,3791837⟩,
  ⟨3500021,3791806⟩,
  ⟨3499987,3791775⟩,
  ⟨3499952,3791744⟩,
  ⟨3499917,3791713⟩,
  ⟨3499882,3791682⟩,
  ⟨3499847,3791651⟩,
  ⟨3499812,3791620⟩,
  ⟨3499777,3791590⟩,
  ⟨3499742,3791559⟩,
  ⟨3499708,3791528⟩,
  ⟨3499673,3791497⟩
]

theorem screenB570600Block16064_16096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16064 screenB570600Boundary16096 screenB570600Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16064 screenB570600Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16096_16128 : List CellEndpoint := [
  ⟨3499638,3791466⟩,
  ⟨3499603,3791435⟩,
  ⟨3499568,3791404⟩,
  ⟨3499533,3791374⟩,
  ⟨3499498,3791343⟩,
  ⟨3499463,3791312⟩,
  ⟨3499429,3791281⟩,
  ⟨3499394,3791250⟩,
  ⟨3499359,3791219⟩,
  ⟨3499324,3791189⟩,
  ⟨3499289,3791158⟩,
  ⟨3499254,3791127⟩,
  ⟨3499220,3791096⟩,
  ⟨3499185,3791065⟩,
  ⟨3499150,3791034⟩,
  ⟨3499115,3791004⟩,
  ⟨3499080,3790973⟩,
  ⟨3499045,3790942⟩,
  ⟨3499010,3790911⟩,
  ⟨3498976,3790880⟩,
  ⟨3498941,3790849⟩,
  ⟨3498906,3790819⟩,
  ⟨3498871,3790788⟩,
  ⟨3498836,3790757⟩,
  ⟨3498801,3790726⟩,
  ⟨3498767,3790695⟩,
  ⟨3498732,3790665⟩,
  ⟨3498697,3790634⟩,
  ⟨3498662,3790603⟩,
  ⟨3498627,3790572⟩,
  ⟨3498593,3790541⟩,
  ⟨3498558,3790510⟩
]

theorem screenB570600Block16096_16128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16096 screenB570600Boundary16128 screenB570600Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16096 screenB570600Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16128_16160 : List CellEndpoint := [
  ⟨3498523,3790480⟩,
  ⟨3498488,3790449⟩,
  ⟨3498453,3790418⟩,
  ⟨3498418,3790387⟩,
  ⟨3498384,3790357⟩,
  ⟨3498349,3790326⟩,
  ⟨3498314,3790295⟩,
  ⟨3498279,3790264⟩,
  ⟨3498244,3790233⟩,
  ⟨3498210,3790203⟩,
  ⟨3498175,3790172⟩,
  ⟨3498140,3790141⟩,
  ⟨3498105,3790110⟩,
  ⟨3498070,3790079⟩,
  ⟨3498036,3790049⟩,
  ⟨3498001,3790018⟩,
  ⟨3497966,3789987⟩,
  ⟨3497931,3789956⟩,
  ⟨3497897,3789926⟩,
  ⟨3497862,3789895⟩,
  ⟨3497827,3789864⟩,
  ⟨3497792,3789833⟩,
  ⟨3497757,3789803⟩,
  ⟨3497723,3789772⟩,
  ⟨3497688,3789741⟩,
  ⟨3497653,3789710⟩,
  ⟨3497618,3789679⟩,
  ⟨3497584,3789649⟩,
  ⟨3497549,3789618⟩,
  ⟨3497514,3789587⟩,
  ⟨3497479,3789556⟩,
  ⟨3497445,3789526⟩
]

theorem screenB570600Block16128_16160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16128 screenB570600Boundary16160 screenB570600Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16128 screenB570600Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16160_16192 : List CellEndpoint := [
  ⟨3497410,3789495⟩,
  ⟨3497375,3789464⟩,
  ⟨3497340,3789433⟩,
  ⟨3497306,3789403⟩,
  ⟨3497271,3789372⟩,
  ⟨3497236,3789341⟩,
  ⟨3497201,3789311⟩,
  ⟨3497167,3789280⟩,
  ⟨3497132,3789249⟩,
  ⟨3497097,3789218⟩,
  ⟨3497062,3789188⟩,
  ⟨3497028,3789157⟩,
  ⟨3496993,3789126⟩,
  ⟨3496958,3789095⟩,
  ⟨3496923,3789065⟩,
  ⟨3496889,3789034⟩,
  ⟨3496854,3789003⟩,
  ⟨3496819,3788973⟩,
  ⟨3496784,3788942⟩,
  ⟨3496750,3788911⟩,
  ⟨3496715,3788880⟩,
  ⟨3496680,3788850⟩,
  ⟨3496646,3788819⟩,
  ⟨3496611,3788788⟩,
  ⟨3496576,3788758⟩,
  ⟨3496541,3788727⟩,
  ⟨3496507,3788696⟩,
  ⟨3496472,3788665⟩,
  ⟨3496437,3788635⟩,
  ⟨3496403,3788604⟩,
  ⟨3496368,3788573⟩,
  ⟨3496333,3788543⟩
]

theorem screenB570600Block16160_16192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16160 screenB570600Boundary16192 screenB570600Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16160 screenB570600Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16192_16224 : List CellEndpoint := [
  ⟨3496298,3788512⟩,
  ⟨3496264,3788481⟩,
  ⟨3496229,3788451⟩,
  ⟨3496194,3788420⟩,
  ⟨3496160,3788389⟩,
  ⟨3496125,3788359⟩,
  ⟨3496090,3788328⟩,
  ⟨3496056,3788297⟩,
  ⟨3496021,3788266⟩,
  ⟨3495986,3788236⟩,
  ⟨3495951,3788205⟩,
  ⟨3495917,3788174⟩,
  ⟨3495882,3788144⟩,
  ⟨3495847,3788113⟩,
  ⟨3495813,3788082⟩,
  ⟨3495778,3788052⟩,
  ⟨3495743,3788021⟩,
  ⟨3495709,3787990⟩,
  ⟨3495674,3787960⟩,
  ⟨3495639,3787929⟩,
  ⟨3495605,3787898⟩,
  ⟨3495570,3787868⟩,
  ⟨3495535,3787837⟩,
  ⟨3495501,3787806⟩,
  ⟨3495466,3787776⟩,
  ⟨3495431,3787745⟩,
  ⟨3495397,3787715⟩,
  ⟨3495362,3787684⟩,
  ⟨3495327,3787653⟩,
  ⟨3495293,3787623⟩,
  ⟨3495258,3787592⟩,
  ⟨3495223,3787561⟩
]

theorem screenB570600Block16192_16224 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16192 screenB570600Boundary16224 screenB570600Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16192 screenB570600Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16224_16256 : List CellEndpoint := [
  ⟨3495189,3787531⟩,
  ⟨3495154,3787500⟩,
  ⟨3495119,3787469⟩,
  ⟨3495085,3787439⟩,
  ⟨3495050,3787408⟩,
  ⟨3495015,3787377⟩,
  ⟨3494981,3787347⟩,
  ⟨3494946,3787316⟩,
  ⟨3494912,3787286⟩,
  ⟨3494877,3787255⟩,
  ⟨3494842,3787224⟩,
  ⟨3494808,3787194⟩,
  ⟨3494773,3787163⟩,
  ⟨3494738,3787133⟩,
  ⟨3494704,3787102⟩,
  ⟨3494669,3787071⟩,
  ⟨3494634,3787041⟩,
  ⟨3494600,3787010⟩,
  ⟨3494565,3786979⟩,
  ⟨3494531,3786949⟩,
  ⟨3494496,3786918⟩,
  ⟨3494461,3786888⟩,
  ⟨3494427,3786857⟩,
  ⟨3494392,3786826⟩,
  ⟨3494357,3786796⟩,
  ⟨3494323,3786765⟩,
  ⟨3494288,3786735⟩,
  ⟨3494254,3786704⟩,
  ⟨3494219,3786673⟩,
  ⟨3494184,3786643⟩,
  ⟨3494150,3786612⟩,
  ⟨3494115,3786582⟩
]

theorem screenB570600Block16224_16256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16224 screenB570600Boundary16256 screenB570600Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16224 screenB570600Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16256_16288 : List CellEndpoint := [
  ⟨3494081,3786551⟩,
  ⟨3494046,3786520⟩,
  ⟨3494011,3786490⟩,
  ⟨3493977,3786459⟩,
  ⟨3493942,3786429⟩,
  ⟨3493908,3786398⟩,
  ⟨3493873,3786368⟩,
  ⟨3493838,3786337⟩,
  ⟨3493804,3786306⟩,
  ⟨3493769,3786276⟩,
  ⟨3493735,3786245⟩,
  ⟨3493700,3786215⟩,
  ⟨3493665,3786184⟩,
  ⟨3493631,3786154⟩,
  ⟨3493596,3786123⟩,
  ⟨3493562,3786092⟩,
  ⟨3493527,3786062⟩,
  ⟨3493493,3786031⟩,
  ⟨3493458,3786001⟩,
  ⟨3493423,3785970⟩,
  ⟨3493389,3785940⟩,
  ⟨3493354,3785909⟩,
  ⟨3493320,3785879⟩,
  ⟨3493285,3785848⟩,
  ⟨3493251,3785818⟩,
  ⟨3493216,3785787⟩,
  ⟨3493181,3785756⟩,
  ⟨3493147,3785726⟩,
  ⟨3493112,3785695⟩,
  ⟨3493078,3785665⟩,
  ⟨3493043,3785634⟩,
  ⟨3493009,3785604⟩
]

theorem screenB570600Block16256_16288 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16256 screenB570600Boundary16288 screenB570600Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16256 screenB570600Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16288_16320 : List CellEndpoint := [
  ⟨3492974,3785573⟩,
  ⟨3492940,3785543⟩,
  ⟨3492905,3785512⟩,
  ⟨3492870,3785482⟩,
  ⟨3492836,3785451⟩,
  ⟨3492801,3785421⟩,
  ⟨3492767,3785390⟩,
  ⟨3492732,3785360⟩,
  ⟨3492698,3785329⟩,
  ⟨3492663,3785298⟩,
  ⟨3492629,3785268⟩,
  ⟨3492594,3785237⟩,
  ⟨3492560,3785207⟩,
  ⟨3492525,3785176⟩,
  ⟨3492491,3785146⟩,
  ⟨3492456,3785115⟩,
  ⟨3492421,3785085⟩,
  ⟨3492387,3785054⟩,
  ⟨3492352,3785024⟩,
  ⟨3492318,3784993⟩,
  ⟨3492283,3784963⟩,
  ⟨3492249,3784932⟩,
  ⟨3492214,3784902⟩,
  ⟨3492180,3784871⟩,
  ⟨3492145,3784841⟩,
  ⟨3492111,3784810⟩,
  ⟨3492076,3784780⟩,
  ⟨3492042,3784749⟩,
  ⟨3492007,3784719⟩,
  ⟨3491973,3784688⟩,
  ⟨3491938,3784658⟩,
  ⟨3491904,3784627⟩
]

theorem screenB570600Block16288_16320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16288 screenB570600Boundary16320 screenB570600Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16288 screenB570600Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16320_16352 : List CellEndpoint := [
  ⟨3491869,3784597⟩,
  ⟨3491835,3784567⟩,
  ⟨3491800,3784536⟩,
  ⟨3491766,3784506⟩,
  ⟨3491731,3784475⟩,
  ⟨3491697,3784445⟩,
  ⟨3491662,3784414⟩,
  ⟨3491628,3784384⟩,
  ⟨3491593,3784353⟩,
  ⟨3491559,3784323⟩,
  ⟨3491524,3784292⟩,
  ⟨3491490,3784262⟩,
  ⟨3491455,3784231⟩,
  ⟨3491421,3784201⟩,
  ⟨3491387,3784170⟩,
  ⟨3491352,3784140⟩,
  ⟨3491318,3784110⟩,
  ⟨3491283,3784079⟩,
  ⟨3491249,3784049⟩,
  ⟨3491214,3784018⟩,
  ⟨3491180,3783988⟩,
  ⟨3491145,3783957⟩,
  ⟨3491111,3783927⟩,
  ⟨3491076,3783896⟩,
  ⟨3491042,3783866⟩,
  ⟨3491007,3783836⟩,
  ⟨3490973,3783805⟩,
  ⟨3490938,3783775⟩,
  ⟨3490904,3783744⟩,
  ⟨3490870,3783714⟩,
  ⟨3490835,3783683⟩,
  ⟨3490801,3783653⟩
]

theorem screenB570600Block16320_16352 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16320 screenB570600Boundary16352 screenB570600Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16320 screenB570600Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows16352_16384 : List CellEndpoint := [
  ⟨3490766,3783622⟩,
  ⟨3490732,3783592⟩,
  ⟨3490697,3783562⟩,
  ⟨3490663,3783531⟩,
  ⟨3490628,3783501⟩,
  ⟨3490594,3783470⟩,
  ⟨3490560,3783440⟩,
  ⟨3490525,3783410⟩,
  ⟨3490491,3783379⟩,
  ⟨3490456,3783349⟩,
  ⟨3490422,3783318⟩,
  ⟨3490387,3783288⟩,
  ⟨3490353,3783257⟩,
  ⟨3490319,3783227⟩,
  ⟨3490284,3783197⟩,
  ⟨3490250,3783166⟩,
  ⟨3490215,3783136⟩,
  ⟨3490181,3783105⟩,
  ⟨3490147,3783075⟩,
  ⟨3490112,3783045⟩,
  ⟨3490078,3783014⟩,
  ⟨3490043,3782984⟩,
  ⟨3490009,3782953⟩,
  ⟨3489974,3782923⟩,
  ⟨3489940,3782893⟩,
  ⟨3489906,3782862⟩,
  ⟨3489871,3782832⟩,
  ⟨3489837,3782802⟩,
  ⟨3489802,3782771⟩,
  ⟨3489768,3782741⟩,
  ⟨3489734,3782710⟩,
  ⟨3489699,3782680⟩
]

theorem screenB570600Block16352_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16352 screenB570600Boundary16384 screenB570600Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 16352 screenB570600Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows15360_15424 : List CellEndpoint := screenB570600Rows15360_15392++screenB570600Rows15392_15424
theorem screenB570600Block15360_15424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary15424 screenB570600Rows15360_15424 :=
  screenB570600Block15360_15392.append screenB570600Block15392_15424

def screenB570600Rows15424_15488 : List CellEndpoint := screenB570600Rows15424_15456++screenB570600Rows15456_15488
theorem screenB570600Block15424_15488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15424 screenB570600Boundary15488 screenB570600Rows15424_15488 :=
  screenB570600Block15424_15456.append screenB570600Block15456_15488

def screenB570600Rows15360_15488 : List CellEndpoint := screenB570600Rows15360_15424++screenB570600Rows15424_15488
theorem screenB570600Block15360_15488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary15488 screenB570600Rows15360_15488 :=
  screenB570600Block15360_15424.append screenB570600Block15424_15488

def screenB570600Rows15488_15552 : List CellEndpoint := screenB570600Rows15488_15520++screenB570600Rows15520_15552
theorem screenB570600Block15488_15552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15488 screenB570600Boundary15552 screenB570600Rows15488_15552 :=
  screenB570600Block15488_15520.append screenB570600Block15520_15552

def screenB570600Rows15552_15616 : List CellEndpoint := screenB570600Rows15552_15584++screenB570600Rows15584_15616
theorem screenB570600Block15552_15616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15552 screenB570600Boundary15616 screenB570600Rows15552_15616 :=
  screenB570600Block15552_15584.append screenB570600Block15584_15616

def screenB570600Rows15488_15616 : List CellEndpoint := screenB570600Rows15488_15552++screenB570600Rows15552_15616
theorem screenB570600Block15488_15616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15488 screenB570600Boundary15616 screenB570600Rows15488_15616 :=
  screenB570600Block15488_15552.append screenB570600Block15552_15616

def screenB570600Rows15360_15616 : List CellEndpoint := screenB570600Rows15360_15488++screenB570600Rows15488_15616
theorem screenB570600Block15360_15616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary15616 screenB570600Rows15360_15616 :=
  screenB570600Block15360_15488.append screenB570600Block15488_15616

def screenB570600Rows15616_15680 : List CellEndpoint := screenB570600Rows15616_15648++screenB570600Rows15648_15680
theorem screenB570600Block15616_15680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15616 screenB570600Boundary15680 screenB570600Rows15616_15680 :=
  screenB570600Block15616_15648.append screenB570600Block15648_15680

def screenB570600Rows15680_15744 : List CellEndpoint := screenB570600Rows15680_15712++screenB570600Rows15712_15744
theorem screenB570600Block15680_15744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15680 screenB570600Boundary15744 screenB570600Rows15680_15744 :=
  screenB570600Block15680_15712.append screenB570600Block15712_15744

def screenB570600Rows15616_15744 : List CellEndpoint := screenB570600Rows15616_15680++screenB570600Rows15680_15744
theorem screenB570600Block15616_15744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15616 screenB570600Boundary15744 screenB570600Rows15616_15744 :=
  screenB570600Block15616_15680.append screenB570600Block15680_15744

def screenB570600Rows15744_15808 : List CellEndpoint := screenB570600Rows15744_15776++screenB570600Rows15776_15808
theorem screenB570600Block15744_15808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15744 screenB570600Boundary15808 screenB570600Rows15744_15808 :=
  screenB570600Block15744_15776.append screenB570600Block15776_15808

def screenB570600Rows15808_15872 : List CellEndpoint := screenB570600Rows15808_15840++screenB570600Rows15840_15872
theorem screenB570600Block15808_15872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15808 screenB570600Boundary15872 screenB570600Rows15808_15872 :=
  screenB570600Block15808_15840.append screenB570600Block15840_15872

def screenB570600Rows15744_15872 : List CellEndpoint := screenB570600Rows15744_15808++screenB570600Rows15808_15872
theorem screenB570600Block15744_15872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15744 screenB570600Boundary15872 screenB570600Rows15744_15872 :=
  screenB570600Block15744_15808.append screenB570600Block15808_15872

def screenB570600Rows15616_15872 : List CellEndpoint := screenB570600Rows15616_15744++screenB570600Rows15744_15872
theorem screenB570600Block15616_15872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15616 screenB570600Boundary15872 screenB570600Rows15616_15872 :=
  screenB570600Block15616_15744.append screenB570600Block15744_15872

def screenB570600Rows15360_15872 : List CellEndpoint := screenB570600Rows15360_15616++screenB570600Rows15616_15872
theorem screenB570600Block15360_15872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary15872 screenB570600Rows15360_15872 :=
  screenB570600Block15360_15616.append screenB570600Block15616_15872

def screenB570600Rows15872_15936 : List CellEndpoint := screenB570600Rows15872_15904++screenB570600Rows15904_15936
theorem screenB570600Block15872_15936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15872 screenB570600Boundary15936 screenB570600Rows15872_15936 :=
  screenB570600Block15872_15904.append screenB570600Block15904_15936

def screenB570600Rows15936_16000 : List CellEndpoint := screenB570600Rows15936_15968++screenB570600Rows15968_16000
theorem screenB570600Block15936_16000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15936 screenB570600Boundary16000 screenB570600Rows15936_16000 :=
  screenB570600Block15936_15968.append screenB570600Block15968_16000

def screenB570600Rows15872_16000 : List CellEndpoint := screenB570600Rows15872_15936++screenB570600Rows15936_16000
theorem screenB570600Block15872_16000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15872 screenB570600Boundary16000 screenB570600Rows15872_16000 :=
  screenB570600Block15872_15936.append screenB570600Block15936_16000

def screenB570600Rows16000_16064 : List CellEndpoint := screenB570600Rows16000_16032++screenB570600Rows16032_16064
theorem screenB570600Block16000_16064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16000 screenB570600Boundary16064 screenB570600Rows16000_16064 :=
  screenB570600Block16000_16032.append screenB570600Block16032_16064

def screenB570600Rows16064_16128 : List CellEndpoint := screenB570600Rows16064_16096++screenB570600Rows16096_16128
theorem screenB570600Block16064_16128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16064 screenB570600Boundary16128 screenB570600Rows16064_16128 :=
  screenB570600Block16064_16096.append screenB570600Block16096_16128

def screenB570600Rows16000_16128 : List CellEndpoint := screenB570600Rows16000_16064++screenB570600Rows16064_16128
theorem screenB570600Block16000_16128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16000 screenB570600Boundary16128 screenB570600Rows16000_16128 :=
  screenB570600Block16000_16064.append screenB570600Block16064_16128

def screenB570600Rows15872_16128 : List CellEndpoint := screenB570600Rows15872_16000++screenB570600Rows16000_16128
theorem screenB570600Block15872_16128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15872 screenB570600Boundary16128 screenB570600Rows15872_16128 :=
  screenB570600Block15872_16000.append screenB570600Block16000_16128

def screenB570600Rows16128_16192 : List CellEndpoint := screenB570600Rows16128_16160++screenB570600Rows16160_16192
theorem screenB570600Block16128_16192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16128 screenB570600Boundary16192 screenB570600Rows16128_16192 :=
  screenB570600Block16128_16160.append screenB570600Block16160_16192

def screenB570600Rows16192_16256 : List CellEndpoint := screenB570600Rows16192_16224++screenB570600Rows16224_16256
theorem screenB570600Block16192_16256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16192 screenB570600Boundary16256 screenB570600Rows16192_16256 :=
  screenB570600Block16192_16224.append screenB570600Block16224_16256

def screenB570600Rows16128_16256 : List CellEndpoint := screenB570600Rows16128_16192++screenB570600Rows16192_16256
theorem screenB570600Block16128_16256 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16128 screenB570600Boundary16256 screenB570600Rows16128_16256 :=
  screenB570600Block16128_16192.append screenB570600Block16192_16256

def screenB570600Rows16256_16320 : List CellEndpoint := screenB570600Rows16256_16288++screenB570600Rows16288_16320
theorem screenB570600Block16256_16320 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16256 screenB570600Boundary16320 screenB570600Rows16256_16320 :=
  screenB570600Block16256_16288.append screenB570600Block16288_16320

def screenB570600Rows16320_16384 : List CellEndpoint := screenB570600Rows16320_16352++screenB570600Rows16352_16384
theorem screenB570600Block16320_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16320 screenB570600Boundary16384 screenB570600Rows16320_16384 :=
  screenB570600Block16320_16352.append screenB570600Block16352_16384

def screenB570600Rows16256_16384 : List CellEndpoint := screenB570600Rows16256_16320++screenB570600Rows16320_16384
theorem screenB570600Block16256_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16256 screenB570600Boundary16384 screenB570600Rows16256_16384 :=
  screenB570600Block16256_16320.append screenB570600Block16320_16384

def screenB570600Rows16128_16384 : List CellEndpoint := screenB570600Rows16128_16256++screenB570600Rows16256_16384
theorem screenB570600Block16128_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary16128 screenB570600Boundary16384 screenB570600Rows16128_16384 :=
  screenB570600Block16128_16256.append screenB570600Block16256_16384

def screenB570600Rows15872_16384 : List CellEndpoint := screenB570600Rows15872_16128++screenB570600Rows16128_16384
theorem screenB570600Block15872_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15872 screenB570600Boundary16384 screenB570600Rows15872_16384 :=
  screenB570600Block15872_16128.append screenB570600Block16128_16384

def screenB570600Rows15360_16384 : List CellEndpoint := screenB570600Rows15360_15872++screenB570600Rows15872_16384
theorem screenB570600Block15360_16384 : GridCertificateBlock screenB570600Parameters screenB570600Boundary15360 screenB570600Boundary16384 screenB570600Rows15360_16384 :=
  screenB570600Block15360_15872.append screenB570600Block15872_16384

end V8.RealModel.ScreenGrid
