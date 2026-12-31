import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows08192_08224 : List CellEndpoint := [
  ⟨3702336,3972767⟩,
  ⟨3702273,3972709⟩,
  ⟨3702211,3972651⟩,
  ⟨3702149,3972593⟩,
  ⟨3702087,3972535⟩,
  ⟨3702024,3972477⟩,
  ⟨3701962,3972419⟩,
  ⟨3701900,3972360⟩,
  ⟨3701837,3972302⟩,
  ⟨3701775,3972244⟩,
  ⟨3701713,3972186⟩,
  ⟨3701651,3972128⟩,
  ⟨3701588,3972070⟩,
  ⟨3701526,3972012⟩,
  ⟨3701464,3971954⟩,
  ⟨3701402,3971896⟩,
  ⟨3701340,3971838⟩,
  ⟨3701277,3971780⟩,
  ⟨3701215,3971722⟩,
  ⟨3701153,3971664⟩,
  ⟨3701091,3971606⟩,
  ⟨3701029,3971548⟩,
  ⟨3700966,3971490⟩,
  ⟨3700904,3971432⟩,
  ⟨3700842,3971374⟩,
  ⟨3700780,3971316⟩,
  ⟨3700718,3971258⟩,
  ⟨3700656,3971200⟩,
  ⟨3700593,3971142⟩,
  ⟨3700531,3971084⟩,
  ⟨3700469,3971026⟩,
  ⟨3700407,3970968⟩
]

theorem screenA322300Block08192_08224 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary08224 screenA322300Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8192 screenA322300Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08224_08256 : List CellEndpoint := [
  ⟨3700345,3970910⟩,
  ⟨3700283,3970852⟩,
  ⟨3700221,3970794⟩,
  ⟨3700159,3970736⟩,
  ⟨3700097,3970679⟩,
  ⟨3700035,3970621⟩,
  ⟨3699972,3970563⟩,
  ⟨3699910,3970505⟩,
  ⟨3699848,3970447⟩,
  ⟨3699786,3970389⟩,
  ⟨3699724,3970331⟩,
  ⟨3699662,3970273⟩,
  ⟨3699600,3970215⟩,
  ⟨3699538,3970158⟩,
  ⟨3699476,3970100⟩,
  ⟨3699414,3970042⟩,
  ⟨3699352,3969984⟩,
  ⟨3699290,3969926⟩,
  ⟨3699228,3969868⟩,
  ⟨3699166,3969811⟩,
  ⟨3699104,3969753⟩,
  ⟨3699042,3969695⟩,
  ⟨3698980,3969637⟩,
  ⟨3698918,3969579⟩,
  ⟨3698856,3969522⟩,
  ⟨3698794,3969464⟩,
  ⟨3698732,3969406⟩,
  ⟨3698670,3969348⟩,
  ⟨3698608,3969291⟩,
  ⟨3698547,3969233⟩,
  ⟨3698485,3969175⟩,
  ⟨3698423,3969117⟩
]

theorem screenA322300Block08224_08256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08224 screenA322300Boundary08256 screenA322300Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8224 screenA322300Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08256_08288 : List CellEndpoint := [
  ⟨3698361,3969060⟩,
  ⟨3698299,3969002⟩,
  ⟨3698237,3968944⟩,
  ⟨3698175,3968886⟩,
  ⟨3698113,3968829⟩,
  ⟨3698051,3968771⟩,
  ⟨3697990,3968713⟩,
  ⟨3697928,3968656⟩,
  ⟨3697866,3968598⟩,
  ⟨3697804,3968540⟩,
  ⟨3697742,3968483⟩,
  ⟨3697680,3968425⟩,
  ⟨3697618,3968367⟩,
  ⟨3697557,3968310⟩,
  ⟨3697495,3968252⟩,
  ⟨3697433,3968194⟩,
  ⟨3697371,3968137⟩,
  ⟨3697309,3968079⟩,
  ⟨3697248,3968021⟩,
  ⟨3697186,3967964⟩,
  ⟨3697124,3967906⟩,
  ⟨3697062,3967849⟩,
  ⟨3697001,3967791⟩,
  ⟨3696939,3967733⟩,
  ⟨3696877,3967676⟩,
  ⟨3696815,3967618⟩,
  ⟨3696754,3967561⟩,
  ⟨3696692,3967503⟩,
  ⟨3696630,3967446⟩,
  ⟨3696568,3967388⟩,
  ⟨3696507,3967330⟩,
  ⟨3696445,3967273⟩
]

theorem screenA322300Block08256_08288 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08256 screenA322300Boundary08288 screenA322300Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8256 screenA322300Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08288_08320 : List CellEndpoint := [
  ⟨3696383,3967215⟩,
  ⟨3696322,3967158⟩,
  ⟨3696260,3967100⟩,
  ⟨3696198,3967043⟩,
  ⟨3696137,3966985⟩,
  ⟨3696075,3966928⟩,
  ⟨3696013,3966870⟩,
  ⟨3695952,3966813⟩,
  ⟨3695890,3966755⟩,
  ⟨3695828,3966698⟩,
  ⟨3695767,3966640⟩,
  ⟨3695705,3966583⟩,
  ⟨3695643,3966525⟩,
  ⟨3695582,3966468⟩,
  ⟨3695520,3966411⟩,
  ⟨3695459,3966353⟩,
  ⟨3695397,3966296⟩,
  ⟨3695335,3966238⟩,
  ⟨3695274,3966181⟩,
  ⟨3695212,3966123⟩,
  ⟨3695151,3966066⟩,
  ⟨3695089,3966009⟩,
  ⟨3695027,3965951⟩,
  ⟨3694966,3965894⟩,
  ⟨3694904,3965836⟩,
  ⟨3694843,3965779⟩,
  ⟨3694781,3965722⟩,
  ⟨3694720,3965664⟩,
  ⟨3694658,3965607⟩,
  ⟨3694597,3965550⟩,
  ⟨3694535,3965492⟩,
  ⟨3694474,3965435⟩
]

theorem screenA322300Block08288_08320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08288 screenA322300Boundary08320 screenA322300Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8288 screenA322300Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08320_08352 : List CellEndpoint := [
  ⟨3694412,3965377⟩,
  ⟨3694351,3965320⟩,
  ⟨3694289,3965263⟩,
  ⟨3694228,3965206⟩,
  ⟨3694166,3965148⟩,
  ⟨3694105,3965091⟩,
  ⟨3694043,3965034⟩,
  ⟨3693982,3964976⟩,
  ⟨3693920,3964919⟩,
  ⟨3693859,3964862⟩,
  ⟨3693797,3964804⟩,
  ⟨3693736,3964747⟩,
  ⟨3693674,3964690⟩,
  ⟨3693613,3964633⟩,
  ⟨3693552,3964575⟩,
  ⟨3693490,3964518⟩,
  ⟨3693429,3964461⟩,
  ⟨3693367,3964404⟩,
  ⟨3693306,3964346⟩,
  ⟨3693245,3964289⟩,
  ⟨3693183,3964232⟩,
  ⟨3693122,3964175⟩,
  ⟨3693060,3964118⟩,
  ⟨3692999,3964060⟩,
  ⟨3692938,3964003⟩,
  ⟨3692876,3963946⟩,
  ⟨3692815,3963889⟩,
  ⟨3692754,3963832⟩,
  ⟨3692692,3963774⟩,
  ⟨3692631,3963717⟩,
  ⟨3692570,3963660⟩,
  ⟨3692508,3963603⟩
]

theorem screenA322300Block08320_08352 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08320 screenA322300Boundary08352 screenA322300Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8320 screenA322300Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08352_08384 : List CellEndpoint := [
  ⟨3692447,3963546⟩,
  ⟨3692386,3963489⟩,
  ⟨3692324,3963432⟩,
  ⟨3692263,3963375⟩,
  ⟨3692202,3963317⟩,
  ⟨3692141,3963260⟩,
  ⟨3692079,3963203⟩,
  ⟨3692018,3963146⟩,
  ⟨3691957,3963089⟩,
  ⟨3691896,3963032⟩,
  ⟨3691834,3962975⟩,
  ⟨3691773,3962918⟩,
  ⟨3691712,3962861⟩,
  ⟨3691651,3962804⟩,
  ⟨3691589,3962747⟩,
  ⟨3691528,3962689⟩,
  ⟨3691467,3962632⟩,
  ⟨3691406,3962575⟩,
  ⟨3691345,3962518⟩,
  ⟨3691283,3962461⟩,
  ⟨3691222,3962404⟩,
  ⟨3691161,3962347⟩,
  ⟨3691100,3962290⟩,
  ⟨3691039,3962233⟩,
  ⟨3690978,3962176⟩,
  ⟨3690916,3962119⟩,
  ⟨3690855,3962062⟩,
  ⟨3690794,3962005⟩,
  ⟨3690733,3961948⟩,
  ⟨3690672,3961891⟩,
  ⟨3690611,3961834⟩,
  ⟨3690550,3961777⟩
]

theorem screenA322300Block08352_08384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08352 screenA322300Boundary08384 screenA322300Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8352 screenA322300Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08384_08416 : List CellEndpoint := [
  ⟨3690489,3961721⟩,
  ⟨3690427,3961664⟩,
  ⟨3690366,3961607⟩,
  ⟨3690305,3961550⟩,
  ⟨3690244,3961493⟩,
  ⟨3690183,3961436⟩,
  ⟨3690122,3961379⟩,
  ⟨3690061,3961322⟩,
  ⟨3690000,3961265⟩,
  ⟨3689939,3961208⟩,
  ⟨3689878,3961151⟩,
  ⟨3689817,3961095⟩,
  ⟨3689756,3961038⟩,
  ⟨3689695,3960981⟩,
  ⟨3689634,3960924⟩,
  ⟨3689573,3960867⟩,
  ⟨3689512,3960810⟩,
  ⟨3689451,3960753⟩,
  ⟨3689390,3960697⟩,
  ⟨3689329,3960640⟩,
  ⟨3689268,3960583⟩,
  ⟨3689207,3960526⟩,
  ⟨3689146,3960469⟩,
  ⟨3689085,3960412⟩,
  ⟨3689024,3960356⟩,
  ⟨3688963,3960299⟩,
  ⟨3688902,3960242⟩,
  ⟨3688841,3960185⟩,
  ⟨3688780,3960128⟩,
  ⟨3688719,3960072⟩,
  ⟨3688658,3960015⟩,
  ⟨3688597,3959958⟩
]

theorem screenA322300Block08384_08416 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08384 screenA322300Boundary08416 screenA322300Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8384 screenA322300Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08416_08448 : List CellEndpoint := [
  ⟨3688537,3959901⟩,
  ⟨3688476,3959845⟩,
  ⟨3688415,3959788⟩,
  ⟨3688354,3959731⟩,
  ⟨3688293,3959674⟩,
  ⟨3688232,3959618⟩,
  ⟨3688171,3959561⟩,
  ⟨3688110,3959504⟩,
  ⟨3688049,3959448⟩,
  ⟨3687989,3959391⟩,
  ⟨3687928,3959334⟩,
  ⟨3687867,3959277⟩,
  ⟨3687806,3959221⟩,
  ⟨3687745,3959164⟩,
  ⟨3687684,3959107⟩,
  ⟨3687624,3959051⟩,
  ⟨3687563,3958994⟩,
  ⟨3687502,3958937⟩,
  ⟨3687441,3958881⟩,
  ⟨3687380,3958824⟩,
  ⟨3687319,3958768⟩,
  ⟨3687259,3958711⟩,
  ⟨3687198,3958654⟩,
  ⟨3687137,3958598⟩,
  ⟨3687076,3958541⟩,
  ⟨3687016,3958484⟩,
  ⟨3686955,3958428⟩,
  ⟨3686894,3958371⟩,
  ⟨3686833,3958315⟩,
  ⟨3686773,3958258⟩,
  ⟨3686712,3958202⟩,
  ⟨3686651,3958145⟩
]

theorem screenA322300Block08416_08448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08416 screenA322300Boundary08448 screenA322300Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8416 screenA322300Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08448_08480 : List CellEndpoint := [
  ⟨3686590,3958088⟩,
  ⟨3686530,3958032⟩,
  ⟨3686469,3957975⟩,
  ⟨3686408,3957919⟩,
  ⟨3686347,3957862⟩,
  ⟨3686287,3957806⟩,
  ⟨3686226,3957749⟩,
  ⟨3686165,3957693⟩,
  ⟨3686105,3957636⟩,
  ⟨3686044,3957580⟩,
  ⟨3685983,3957523⟩,
  ⟨3685923,3957467⟩,
  ⟨3685862,3957410⟩,
  ⟨3685801,3957354⟩,
  ⟨3685741,3957297⟩,
  ⟨3685680,3957241⟩,
  ⟨3685620,3957184⟩,
  ⟨3685559,3957128⟩,
  ⟨3685498,3957071⟩,
  ⟨3685438,3957015⟩,
  ⟨3685377,3956958⟩,
  ⟨3685317,3956902⟩,
  ⟨3685256,3956846⟩,
  ⟨3685195,3956789⟩,
  ⟨3685135,3956733⟩,
  ⟨3685074,3956676⟩,
  ⟨3685014,3956620⟩,
  ⟨3684953,3956563⟩,
  ⟨3684893,3956507⟩,
  ⟨3684832,3956451⟩,
  ⟨3684771,3956394⟩,
  ⟨3684711,3956338⟩
]

theorem screenA322300Block08448_08480 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08448 screenA322300Boundary08480 screenA322300Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8448 screenA322300Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08480_08512 : List CellEndpoint := [
  ⟨3684650,3956282⟩,
  ⟨3684590,3956225⟩,
  ⟨3684529,3956169⟩,
  ⟨3684469,3956112⟩,
  ⟨3684408,3956056⟩,
  ⟨3684348,3956000⟩,
  ⟨3684287,3955943⟩,
  ⟨3684227,3955887⟩,
  ⟨3684166,3955831⟩,
  ⟨3684106,3955774⟩,
  ⟨3684045,3955718⟩,
  ⟨3683985,3955662⟩,
  ⟨3683925,3955606⟩,
  ⟨3683864,3955549⟩,
  ⟨3683804,3955493⟩,
  ⟨3683743,3955437⟩,
  ⟨3683683,3955380⟩,
  ⟨3683622,3955324⟩,
  ⟨3683562,3955268⟩,
  ⟨3683502,3955212⟩,
  ⟨3683441,3955155⟩,
  ⟨3683381,3955099⟩,
  ⟨3683320,3955043⟩,
  ⟨3683260,3954987⟩,
  ⟨3683200,3954930⟩,
  ⟨3683139,3954874⟩,
  ⟨3683079,3954818⟩,
  ⟨3683018,3954762⟩,
  ⟨3682958,3954705⟩,
  ⟨3682898,3954649⟩,
  ⟨3682837,3954593⟩,
  ⟨3682777,3954537⟩
]

theorem screenA322300Block08480_08512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08480 screenA322300Boundary08512 screenA322300Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8480 screenA322300Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08512_08544 : List CellEndpoint := [
  ⟨3682717,3954481⟩,
  ⟨3682656,3954425⟩,
  ⟨3682596,3954368⟩,
  ⟨3682536,3954312⟩,
  ⟨3682476,3954256⟩,
  ⟨3682415,3954200⟩,
  ⟨3682355,3954144⟩,
  ⟨3682295,3954088⟩,
  ⟨3682234,3954031⟩,
  ⟨3682174,3953975⟩,
  ⟨3682114,3953919⟩,
  ⟨3682054,3953863⟩,
  ⟨3681993,3953807⟩,
  ⟨3681933,3953751⟩,
  ⟨3681873,3953695⟩,
  ⟨3681813,3953639⟩,
  ⟨3681752,3953583⟩,
  ⟨3681692,3953526⟩,
  ⟨3681632,3953470⟩,
  ⟨3681572,3953414⟩,
  ⟨3681511,3953358⟩,
  ⟨3681451,3953302⟩,
  ⟨3681391,3953246⟩,
  ⟨3681331,3953190⟩,
  ⟨3681271,3953134⟩,
  ⟨3681210,3953078⟩,
  ⟨3681150,3953022⟩,
  ⟨3681090,3952966⟩,
  ⟨3681030,3952910⟩,
  ⟨3680970,3952854⟩,
  ⟨3680910,3952798⟩,
  ⟨3680849,3952742⟩
]

theorem screenA322300Block08512_08544 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08512 screenA322300Boundary08544 screenA322300Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8512 screenA322300Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08544_08576 : List CellEndpoint := [
  ⟨3680789,3952686⟩,
  ⟨3680729,3952630⟩,
  ⟨3680669,3952574⟩,
  ⟨3680609,3952518⟩,
  ⟨3680549,3952462⟩,
  ⟨3680489,3952406⟩,
  ⟨3680428,3952350⟩,
  ⟨3680368,3952294⟩,
  ⟨3680308,3952238⟩,
  ⟨3680248,3952182⟩,
  ⟨3680188,3952126⟩,
  ⟨3680128,3952070⟩,
  ⟨3680068,3952014⟩,
  ⟨3680008,3951958⟩,
  ⟨3679948,3951903⟩,
  ⟨3679888,3951847⟩,
  ⟨3679828,3951791⟩,
  ⟨3679768,3951735⟩,
  ⟨3679708,3951679⟩,
  ⟨3679647,3951623⟩,
  ⟨3679587,3951567⟩,
  ⟨3679527,3951511⟩,
  ⟨3679467,3951455⟩,
  ⟨3679407,3951400⟩,
  ⟨3679347,3951344⟩,
  ⟨3679287,3951288⟩,
  ⟨3679227,3951232⟩,
  ⟨3679167,3951176⟩,
  ⟨3679107,3951120⟩,
  ⟨3679047,3951065⟩,
  ⟨3678987,3951009⟩,
  ⟨3678927,3950953⟩
]

theorem screenA322300Block08544_08576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08544 screenA322300Boundary08576 screenA322300Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8544 screenA322300Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08576_08608 : List CellEndpoint := [
  ⟨3678867,3950897⟩,
  ⟨3678808,3950841⟩,
  ⟨3678748,3950786⟩,
  ⟨3678688,3950730⟩,
  ⟨3678628,3950674⟩,
  ⟨3678568,3950618⟩,
  ⟨3678508,3950562⟩,
  ⟨3678448,3950507⟩,
  ⟨3678388,3950451⟩,
  ⟨3678328,3950395⟩,
  ⟨3678268,3950339⟩,
  ⟨3678208,3950284⟩,
  ⟨3678148,3950228⟩,
  ⟨3678088,3950172⟩,
  ⟨3678029,3950116⟩,
  ⟨3677969,3950061⟩,
  ⟨3677909,3950005⟩,
  ⟨3677849,3949949⟩,
  ⟨3677789,3949894⟩,
  ⟨3677729,3949838⟩,
  ⟨3677669,3949782⟩,
  ⟨3677610,3949726⟩,
  ⟨3677550,3949671⟩,
  ⟨3677490,3949615⟩,
  ⟨3677430,3949559⟩,
  ⟨3677370,3949504⟩,
  ⟨3677311,3949448⟩,
  ⟨3677251,3949392⟩,
  ⟨3677191,3949337⟩,
  ⟨3677131,3949281⟩,
  ⟨3677071,3949225⟩,
  ⟨3677012,3949170⟩
]

theorem screenA322300Block08576_08608 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08576 screenA322300Boundary08608 screenA322300Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8576 screenA322300Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08608_08640 : List CellEndpoint := [
  ⟨3676952,3949114⟩,
  ⟨3676892,3949059⟩,
  ⟨3676832,3949003⟩,
  ⟨3676773,3948947⟩,
  ⟨3676713,3948892⟩,
  ⟨3676653,3948836⟩,
  ⟨3676593,3948781⟩,
  ⟨3676534,3948725⟩,
  ⟨3676474,3948669⟩,
  ⟨3676414,3948614⟩,
  ⟨3676354,3948558⟩,
  ⟨3676295,3948503⟩,
  ⟨3676235,3948447⟩,
  ⟨3676175,3948392⟩,
  ⟨3676116,3948336⟩,
  ⟨3676056,3948281⟩,
  ⟨3675996,3948225⟩,
  ⟨3675937,3948169⟩,
  ⟨3675877,3948114⟩,
  ⟨3675817,3948058⟩,
  ⟨3675758,3948003⟩,
  ⟨3675698,3947947⟩,
  ⟨3675638,3947892⟩,
  ⟨3675579,3947836⟩,
  ⟨3675519,3947781⟩,
  ⟨3675459,3947725⟩,
  ⟨3675400,3947670⟩,
  ⟨3675340,3947615⟩,
  ⟨3675281,3947559⟩,
  ⟨3675221,3947504⟩,
  ⟨3675161,3947448⟩,
  ⟨3675102,3947393⟩
]

theorem screenA322300Block08608_08640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08608 screenA322300Boundary08640 screenA322300Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8608 screenA322300Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08640_08672 : List CellEndpoint := [
  ⟨3675042,3947337⟩,
  ⟨3674983,3947282⟩,
  ⟨3674923,3947226⟩,
  ⟨3674864,3947171⟩,
  ⟨3674804,3947116⟩,
  ⟨3674744,3947060⟩,
  ⟨3674685,3947005⟩,
  ⟨3674625,3946949⟩,
  ⟨3674566,3946894⟩,
  ⟨3674506,3946839⟩,
  ⟨3674447,3946783⟩,
  ⟨3674387,3946728⟩,
  ⟨3674328,3946672⟩,
  ⟨3674268,3946617⟩,
  ⟨3674209,3946562⟩,
  ⟨3674149,3946506⟩,
  ⟨3674090,3946451⟩,
  ⟨3674030,3946396⟩,
  ⟨3673971,3946340⟩,
  ⟨3673911,3946285⟩,
  ⟨3673852,3946230⟩,
  ⟨3673792,3946174⟩,
  ⟨3673733,3946119⟩,
  ⟨3673673,3946064⟩,
  ⟨3673614,3946008⟩,
  ⟨3673554,3945953⟩,
  ⟨3673495,3945898⟩,
  ⟨3673436,3945842⟩,
  ⟨3673376,3945787⟩,
  ⟨3673317,3945732⟩,
  ⟨3673257,3945677⟩,
  ⟨3673198,3945621⟩
]

theorem screenA322300Block08640_08672 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08640 screenA322300Boundary08672 screenA322300Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8640 screenA322300Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08672_08704 : List CellEndpoint := [
  ⟨3673139,3945566⟩,
  ⟨3673079,3945511⟩,
  ⟨3673020,3945456⟩,
  ⟨3672960,3945400⟩,
  ⟨3672901,3945345⟩,
  ⟨3672842,3945290⟩,
  ⟨3672782,3945235⟩,
  ⟨3672723,3945179⟩,
  ⟨3672663,3945124⟩,
  ⟨3672604,3945069⟩,
  ⟨3672545,3945014⟩,
  ⟨3672485,3944959⟩,
  ⟨3672426,3944903⟩,
  ⟨3672367,3944848⟩,
  ⟨3672307,3944793⟩,
  ⟨3672248,3944738⟩,
  ⟨3672189,3944683⟩,
  ⟨3672129,3944628⟩,
  ⟨3672070,3944572⟩,
  ⟨3672011,3944517⟩,
  ⟨3671952,3944462⟩,
  ⟨3671892,3944407⟩,
  ⟨3671833,3944352⟩,
  ⟨3671774,3944297⟩,
  ⟨3671714,3944242⟩,
  ⟨3671655,3944186⟩,
  ⟨3671596,3944131⟩,
  ⟨3671537,3944076⟩,
  ⟨3671477,3944021⟩,
  ⟨3671418,3943966⟩,
  ⟨3671359,3943911⟩,
  ⟨3671300,3943856⟩
]

theorem screenA322300Block08672_08704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08672 screenA322300Boundary08704 screenA322300Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 8672 screenA322300Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows08192_08256 : List CellEndpoint := screenA322300Rows08192_08224++screenA322300Rows08224_08256
theorem screenA322300Block08192_08256 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary08256 screenA322300Rows08192_08256 :=
  screenA322300Block08192_08224.append screenA322300Block08224_08256

def screenA322300Rows08256_08320 : List CellEndpoint := screenA322300Rows08256_08288++screenA322300Rows08288_08320
theorem screenA322300Block08256_08320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08256 screenA322300Boundary08320 screenA322300Rows08256_08320 :=
  screenA322300Block08256_08288.append screenA322300Block08288_08320

def screenA322300Rows08192_08320 : List CellEndpoint := screenA322300Rows08192_08256++screenA322300Rows08256_08320
theorem screenA322300Block08192_08320 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary08320 screenA322300Rows08192_08320 :=
  screenA322300Block08192_08256.append screenA322300Block08256_08320

def screenA322300Rows08320_08384 : List CellEndpoint := screenA322300Rows08320_08352++screenA322300Rows08352_08384
theorem screenA322300Block08320_08384 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08320 screenA322300Boundary08384 screenA322300Rows08320_08384 :=
  screenA322300Block08320_08352.append screenA322300Block08352_08384

def screenA322300Rows08384_08448 : List CellEndpoint := screenA322300Rows08384_08416++screenA322300Rows08416_08448
theorem screenA322300Block08384_08448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08384 screenA322300Boundary08448 screenA322300Rows08384_08448 :=
  screenA322300Block08384_08416.append screenA322300Block08416_08448

def screenA322300Rows08320_08448 : List CellEndpoint := screenA322300Rows08320_08384++screenA322300Rows08384_08448
theorem screenA322300Block08320_08448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08320 screenA322300Boundary08448 screenA322300Rows08320_08448 :=
  screenA322300Block08320_08384.append screenA322300Block08384_08448

def screenA322300Rows08192_08448 : List CellEndpoint := screenA322300Rows08192_08320++screenA322300Rows08320_08448
theorem screenA322300Block08192_08448 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary08448 screenA322300Rows08192_08448 :=
  screenA322300Block08192_08320.append screenA322300Block08320_08448

def screenA322300Rows08448_08512 : List CellEndpoint := screenA322300Rows08448_08480++screenA322300Rows08480_08512
theorem screenA322300Block08448_08512 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08448 screenA322300Boundary08512 screenA322300Rows08448_08512 :=
  screenA322300Block08448_08480.append screenA322300Block08480_08512

def screenA322300Rows08512_08576 : List CellEndpoint := screenA322300Rows08512_08544++screenA322300Rows08544_08576
theorem screenA322300Block08512_08576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08512 screenA322300Boundary08576 screenA322300Rows08512_08576 :=
  screenA322300Block08512_08544.append screenA322300Block08544_08576

def screenA322300Rows08448_08576 : List CellEndpoint := screenA322300Rows08448_08512++screenA322300Rows08512_08576
theorem screenA322300Block08448_08576 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08448 screenA322300Boundary08576 screenA322300Rows08448_08576 :=
  screenA322300Block08448_08512.append screenA322300Block08512_08576

def screenA322300Rows08576_08640 : List CellEndpoint := screenA322300Rows08576_08608++screenA322300Rows08608_08640
theorem screenA322300Block08576_08640 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08576 screenA322300Boundary08640 screenA322300Rows08576_08640 :=
  screenA322300Block08576_08608.append screenA322300Block08608_08640

def screenA322300Rows08640_08704 : List CellEndpoint := screenA322300Rows08640_08672++screenA322300Rows08672_08704
theorem screenA322300Block08640_08704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08640 screenA322300Boundary08704 screenA322300Rows08640_08704 :=
  screenA322300Block08640_08672.append screenA322300Block08672_08704

def screenA322300Rows08576_08704 : List CellEndpoint := screenA322300Rows08576_08640++screenA322300Rows08640_08704
theorem screenA322300Block08576_08704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08576 screenA322300Boundary08704 screenA322300Rows08576_08704 :=
  screenA322300Block08576_08640.append screenA322300Block08640_08704

def screenA322300Rows08448_08704 : List CellEndpoint := screenA322300Rows08448_08576++screenA322300Rows08576_08704
theorem screenA322300Block08448_08704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08448 screenA322300Boundary08704 screenA322300Rows08448_08704 :=
  screenA322300Block08448_08576.append screenA322300Block08576_08704

def screenA322300Rows08192_08704 : List CellEndpoint := screenA322300Rows08192_08448++screenA322300Rows08448_08704
theorem screenA322300Block08192_08704 : GridCertificateBlock screenA322300Parameters screenA322300Boundary08192 screenA322300Boundary08704 screenA322300Rows08192_08704 :=
  screenA322300Block08192_08448.append screenA322300Block08448_08704

end V8.RealModel.ScreenGrid
