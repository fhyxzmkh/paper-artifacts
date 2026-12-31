import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows13312_13344 : List CellEndpoint := [
  ⟨3228433,3538772⟩,
  ⟨3228388,3538732⟩,
  ⟨3228343,3538693⟩,
  ⟨3228298,3538653⟩,
  ⟨3228253,3538613⟩,
  ⟨3228208,3538574⟩,
  ⟨3228163,3538534⟩,
  ⟨3228118,3538495⟩,
  ⟨3228073,3538455⟩,
  ⟨3228028,3538415⟩,
  ⟨3227983,3538376⟩,
  ⟨3227938,3538336⟩,
  ⟨3227893,3538296⟩,
  ⟨3227848,3538257⟩,
  ⟨3227803,3538217⟩,
  ⟨3227758,3538177⟩,
  ⟨3227713,3538138⟩,
  ⟨3227668,3538098⟩,
  ⟨3227623,3538059⟩,
  ⟨3227578,3538019⟩,
  ⟨3227533,3537979⟩,
  ⟨3227488,3537940⟩,
  ⟨3227443,3537900⟩,
  ⟨3227398,3537861⟩,
  ⟨3227353,3537821⟩,
  ⟨3227308,3537781⟩,
  ⟨3227263,3537742⟩,
  ⟨3227218,3537702⟩,
  ⟨3227173,3537663⟩,
  ⟨3227128,3537623⟩,
  ⟨3227083,3537583⟩,
  ⟨3227038,3537544⟩
]

theorem screenA156000Block13312_13344 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary13344 screenA156000Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13312 screenA156000Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13344_13376 : List CellEndpoint := [
  ⟨3226993,3537504⟩,
  ⟨3226948,3537465⟩,
  ⟨3226903,3537425⟩,
  ⟨3226858,3537385⟩,
  ⟨3226813,3537346⟩,
  ⟨3226768,3537306⟩,
  ⟨3226723,3537267⟩,
  ⟨3226678,3537227⟩,
  ⟨3226633,3537188⟩,
  ⟨3226589,3537148⟩,
  ⟨3226544,3537109⟩,
  ⟨3226499,3537069⟩,
  ⟨3226454,3537029⟩,
  ⟨3226409,3536990⟩,
  ⟨3226364,3536950⟩,
  ⟨3226319,3536911⟩,
  ⟨3226274,3536871⟩,
  ⟨3226229,3536832⟩,
  ⟨3226184,3536792⟩,
  ⟨3226139,3536753⟩,
  ⟨3226094,3536713⟩,
  ⟨3226049,3536674⟩,
  ⟨3226004,3536634⟩,
  ⟨3225960,3536595⟩,
  ⟨3225915,3536555⟩,
  ⟨3225870,3536516⟩,
  ⟨3225825,3536476⟩,
  ⟨3225780,3536436⟩,
  ⟨3225735,3536397⟩,
  ⟨3225690,3536357⟩,
  ⟨3225645,3536318⟩,
  ⟨3225600,3536278⟩
]

theorem screenA156000Block13344_13376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13344 screenA156000Boundary13376 screenA156000Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13344 screenA156000Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13376_13408 : List CellEndpoint := [
  ⟨3225555,3536239⟩,
  ⟨3225511,3536199⟩,
  ⟨3225466,3536160⟩,
  ⟨3225421,3536120⟩,
  ⟨3225376,3536081⟩,
  ⟨3225331,3536042⟩,
  ⟨3225286,3536002⟩,
  ⟨3225241,3535963⟩,
  ⟨3225196,3535923⟩,
  ⟨3225152,3535884⟩,
  ⟨3225107,3535844⟩,
  ⟨3225062,3535805⟩,
  ⟨3225017,3535765⟩,
  ⟨3224972,3535726⟩,
  ⟨3224927,3535686⟩,
  ⟨3224882,3535647⟩,
  ⟨3224837,3535607⟩,
  ⟨3224793,3535568⟩,
  ⟨3224748,3535528⟩,
  ⟨3224703,3535489⟩,
  ⟨3224658,3535450⟩,
  ⟨3224613,3535410⟩,
  ⟨3224568,3535371⟩,
  ⟨3224524,3535331⟩,
  ⟨3224479,3535292⟩,
  ⟨3224434,3535252⟩,
  ⟨3224389,3535213⟩,
  ⟨3224344,3535173⟩,
  ⟨3224299,3535134⟩,
  ⟨3224255,3535095⟩,
  ⟨3224210,3535055⟩,
  ⟨3224165,3535016⟩
]

theorem screenA156000Block13376_13408 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13376 screenA156000Boundary13408 screenA156000Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13376 screenA156000Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13408_13440 : List CellEndpoint := [
  ⟨3224120,3534976⟩,
  ⟨3224075,3534937⟩,
  ⟨3224031,3534898⟩,
  ⟨3223986,3534858⟩,
  ⟨3223941,3534819⟩,
  ⟨3223896,3534779⟩,
  ⟨3223851,3534740⟩,
  ⟨3223807,3534701⟩,
  ⟨3223762,3534661⟩,
  ⟨3223717,3534622⟩,
  ⟨3223672,3534582⟩,
  ⟨3223627,3534543⟩,
  ⟨3223583,3534504⟩,
  ⟨3223538,3534464⟩,
  ⟨3223493,3534425⟩,
  ⟨3223448,3534385⟩,
  ⟨3223404,3534346⟩,
  ⟨3223359,3534307⟩,
  ⟨3223314,3534267⟩,
  ⟨3223269,3534228⟩,
  ⟨3223224,3534189⟩,
  ⟨3223180,3534149⟩,
  ⟨3223135,3534110⟩,
  ⟨3223090,3534070⟩,
  ⟨3223045,3534031⟩,
  ⟨3223001,3533992⟩,
  ⟨3222956,3533952⟩,
  ⟨3222911,3533913⟩,
  ⟨3222866,3533874⟩,
  ⟨3222822,3533834⟩,
  ⟨3222777,3533795⟩,
  ⟨3222732,3533756⟩
]

theorem screenA156000Block13408_13440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13408 screenA156000Boundary13440 screenA156000Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13408 screenA156000Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13440_13472 : List CellEndpoint := [
  ⟨3222687,3533716⟩,
  ⟨3222643,3533677⟩,
  ⟨3222598,3533638⟩,
  ⟨3222553,3533598⟩,
  ⟨3222509,3533559⟩,
  ⟨3222464,3533520⟩,
  ⟨3222419,3533480⟩,
  ⟨3222374,3533441⟩,
  ⟨3222330,3533402⟩,
  ⟨3222285,3533362⟩,
  ⟨3222240,3533323⟩,
  ⟨3222196,3533284⟩,
  ⟨3222151,3533245⟩,
  ⟨3222106,3533205⟩,
  ⟨3222061,3533166⟩,
  ⟨3222017,3533127⟩,
  ⟨3221972,3533087⟩,
  ⟨3221927,3533048⟩,
  ⟨3221883,3533009⟩,
  ⟨3221838,3532969⟩,
  ⟨3221793,3532930⟩,
  ⟨3221749,3532891⟩,
  ⟨3221704,3532852⟩,
  ⟨3221659,3532812⟩,
  ⟨3221615,3532773⟩,
  ⟨3221570,3532734⟩,
  ⟨3221525,3532695⟩,
  ⟨3221481,3532655⟩,
  ⟨3221436,3532616⟩,
  ⟨3221391,3532577⟩,
  ⟨3221347,3532537⟩,
  ⟨3221302,3532498⟩
]

theorem screenA156000Block13440_13472 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13440 screenA156000Boundary13472 screenA156000Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13440 screenA156000Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13472_13504 : List CellEndpoint := [
  ⟨3221257,3532459⟩,
  ⟨3221213,3532420⟩,
  ⟨3221168,3532380⟩,
  ⟨3221123,3532341⟩,
  ⟨3221079,3532302⟩,
  ⟨3221034,3532263⟩,
  ⟨3220989,3532223⟩,
  ⟨3220945,3532184⟩,
  ⟨3220900,3532145⟩,
  ⟨3220856,3532106⟩,
  ⟨3220811,3532067⟩,
  ⟨3220766,3532027⟩,
  ⟨3220722,3531988⟩,
  ⟨3220677,3531949⟩,
  ⟨3220632,3531910⟩,
  ⟨3220588,3531870⟩,
  ⟨3220543,3531831⟩,
  ⟨3220499,3531792⟩,
  ⟨3220454,3531753⟩,
  ⟨3220409,3531714⟩,
  ⟨3220365,3531674⟩,
  ⟨3220320,3531635⟩,
  ⟨3220276,3531596⟩,
  ⟨3220231,3531557⟩,
  ⟨3220186,3531518⟩,
  ⟨3220142,3531478⟩,
  ⟨3220097,3531439⟩,
  ⟨3220053,3531400⟩,
  ⟨3220008,3531361⟩,
  ⟨3219963,3531322⟩,
  ⟨3219919,3531283⟩,
  ⟨3219874,3531243⟩
]

theorem screenA156000Block13472_13504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13472 screenA156000Boundary13504 screenA156000Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13472 screenA156000Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13504_13536 : List CellEndpoint := [
  ⟨3219830,3531204⟩,
  ⟨3219785,3531165⟩,
  ⟨3219741,3531126⟩,
  ⟨3219696,3531087⟩,
  ⟨3219651,3531047⟩,
  ⟨3219607,3531008⟩,
  ⟨3219562,3530969⟩,
  ⟨3219518,3530930⟩,
  ⟨3219473,3530891⟩,
  ⟨3219429,3530852⟩,
  ⟨3219384,3530813⟩,
  ⟨3219340,3530773⟩,
  ⟨3219295,3530734⟩,
  ⟨3219250,3530695⟩,
  ⟨3219206,3530656⟩,
  ⟨3219161,3530617⟩,
  ⟨3219117,3530578⟩,
  ⟨3219072,3530539⟩,
  ⟨3219028,3530499⟩,
  ⟨3218983,3530460⟩,
  ⟨3218939,3530421⟩,
  ⟨3218894,3530382⟩,
  ⟨3218850,3530343⟩,
  ⟨3218805,3530304⟩,
  ⟨3218761,3530265⟩,
  ⟨3218716,3530226⟩,
  ⟨3218672,3530187⟩,
  ⟨3218627,3530147⟩,
  ⟨3218583,3530108⟩,
  ⟨3218538,3530069⟩,
  ⟨3218494,3530030⟩,
  ⟨3218449,3529991⟩
]

theorem screenA156000Block13504_13536 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13504 screenA156000Boundary13536 screenA156000Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13504 screenA156000Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13536_13568 : List CellEndpoint := [
  ⟨3218405,3529952⟩,
  ⟨3218360,3529913⟩,
  ⟨3218316,3529874⟩,
  ⟨3218271,3529835⟩,
  ⟨3218227,3529796⟩,
  ⟨3218182,3529756⟩,
  ⟨3218138,3529717⟩,
  ⟨3218093,3529678⟩,
  ⟨3218049,3529639⟩,
  ⟨3218004,3529600⟩,
  ⟨3217960,3529561⟩,
  ⟨3217915,3529522⟩,
  ⟨3217871,3529483⟩,
  ⟨3217826,3529444⟩,
  ⟨3217782,3529405⟩,
  ⟨3217737,3529366⟩,
  ⟨3217693,3529327⟩,
  ⟨3217648,3529288⟩,
  ⟨3217604,3529249⟩,
  ⟨3217560,3529210⟩,
  ⟨3217515,3529171⟩,
  ⟨3217471,3529132⟩,
  ⟨3217426,3529093⟩,
  ⟨3217382,3529053⟩,
  ⟨3217337,3529014⟩,
  ⟨3217293,3528975⟩,
  ⟨3217248,3528936⟩,
  ⟨3217204,3528897⟩,
  ⟨3217160,3528858⟩,
  ⟨3217115,3528819⟩,
  ⟨3217071,3528780⟩,
  ⟨3217026,3528741⟩
]

theorem screenA156000Block13536_13568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13536 screenA156000Boundary13568 screenA156000Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13536 screenA156000Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13568_13600 : List CellEndpoint := [
  ⟨3216982,3528702⟩,
  ⟨3216937,3528663⟩,
  ⟨3216893,3528624⟩,
  ⟨3216849,3528585⟩,
  ⟨3216804,3528546⟩,
  ⟨3216760,3528507⟩,
  ⟨3216715,3528468⟩,
  ⟨3216671,3528429⟩,
  ⟨3216627,3528390⟩,
  ⟨3216582,3528351⟩,
  ⟨3216538,3528312⟩,
  ⟨3216493,3528273⟩,
  ⟨3216449,3528234⟩,
  ⟨3216405,3528195⟩,
  ⟨3216360,3528156⟩,
  ⟨3216316,3528117⟩,
  ⟨3216271,3528078⟩,
  ⟨3216227,3528039⟩,
  ⟨3216183,3528000⟩,
  ⟨3216138,3527961⟩,
  ⟨3216094,3527923⟩,
  ⟨3216050,3527884⟩,
  ⟨3216005,3527845⟩,
  ⟨3215961,3527806⟩,
  ⟨3215916,3527767⟩,
  ⟨3215872,3527728⟩,
  ⟨3215828,3527689⟩,
  ⟨3215783,3527650⟩,
  ⟨3215739,3527611⟩,
  ⟨3215695,3527572⟩,
  ⟨3215650,3527533⟩,
  ⟨3215606,3527494⟩
]

theorem screenA156000Block13568_13600 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13568 screenA156000Boundary13600 screenA156000Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13568 screenA156000Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13600_13632 : List CellEndpoint := [
  ⟨3215562,3527455⟩,
  ⟨3215517,3527416⟩,
  ⟨3215473,3527377⟩,
  ⟨3215429,3527338⟩,
  ⟨3215384,3527299⟩,
  ⟨3215340,3527261⟩,
  ⟨3215296,3527222⟩,
  ⟨3215251,3527183⟩,
  ⟨3215207,3527144⟩,
  ⟨3215163,3527105⟩,
  ⟨3215118,3527066⟩,
  ⟨3215074,3527027⟩,
  ⟨3215030,3526988⟩,
  ⟨3214985,3526949⟩,
  ⟨3214941,3526910⟩,
  ⟨3214897,3526871⟩,
  ⟨3214852,3526833⟩,
  ⟨3214808,3526794⟩,
  ⟨3214764,3526755⟩,
  ⟨3214719,3526716⟩,
  ⟨3214675,3526677⟩,
  ⟨3214631,3526638⟩,
  ⟨3214587,3526599⟩,
  ⟨3214542,3526560⟩,
  ⟨3214498,3526521⟩,
  ⟨3214454,3526483⟩,
  ⟨3214409,3526444⟩,
  ⟨3214365,3526405⟩,
  ⟨3214321,3526366⟩,
  ⟨3214277,3526327⟩,
  ⟨3214232,3526288⟩,
  ⟨3214188,3526249⟩
]

theorem screenA156000Block13600_13632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13600 screenA156000Boundary13632 screenA156000Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13600 screenA156000Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13632_13664 : List CellEndpoint := [
  ⟨3214144,3526211⟩,
  ⟨3214100,3526172⟩,
  ⟨3214055,3526133⟩,
  ⟨3214011,3526094⟩,
  ⟨3213967,3526055⟩,
  ⟨3213922,3526016⟩,
  ⟨3213878,3525978⟩,
  ⟨3213834,3525939⟩,
  ⟨3213790,3525900⟩,
  ⟨3213745,3525861⟩,
  ⟨3213701,3525822⟩,
  ⟨3213657,3525783⟩,
  ⟨3213613,3525745⟩,
  ⟨3213569,3525706⟩,
  ⟨3213524,3525667⟩,
  ⟨3213480,3525628⟩,
  ⟨3213436,3525589⟩,
  ⟨3213392,3525550⟩,
  ⟨3213347,3525512⟩,
  ⟨3213303,3525473⟩,
  ⟨3213259,3525434⟩,
  ⟨3213215,3525395⟩,
  ⟨3213171,3525356⟩,
  ⟨3213126,3525318⟩,
  ⟨3213082,3525279⟩,
  ⟨3213038,3525240⟩,
  ⟨3212994,3525201⟩,
  ⟨3212950,3525162⟩,
  ⟨3212905,3525124⟩,
  ⟨3212861,3525085⟩,
  ⟨3212817,3525046⟩,
  ⟨3212773,3525007⟩
]

theorem screenA156000Block13632_13664 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13632 screenA156000Boundary13664 screenA156000Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13632 screenA156000Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13664_13696 : List CellEndpoint := [
  ⟨3212729,3524969⟩,
  ⟨3212684,3524930⟩,
  ⟨3212640,3524891⟩,
  ⟨3212596,3524852⟩,
  ⟨3212552,3524813⟩,
  ⟨3212508,3524775⟩,
  ⟨3212463,3524736⟩,
  ⟨3212419,3524697⟩,
  ⟨3212375,3524658⟩,
  ⟨3212331,3524620⟩,
  ⟨3212287,3524581⟩,
  ⟨3212243,3524542⟩,
  ⟨3212198,3524503⟩,
  ⟨3212154,3524465⟩,
  ⟨3212110,3524426⟩,
  ⟨3212066,3524387⟩,
  ⟨3212022,3524348⟩,
  ⟨3211978,3524310⟩,
  ⟨3211934,3524271⟩,
  ⟨3211889,3524232⟩,
  ⟨3211845,3524194⟩,
  ⟨3211801,3524155⟩,
  ⟨3211757,3524116⟩,
  ⟨3211713,3524077⟩,
  ⟨3211669,3524039⟩,
  ⟨3211625,3524000⟩,
  ⟨3211581,3523961⟩,
  ⟨3211536,3523923⟩,
  ⟨3211492,3523884⟩,
  ⟨3211448,3523845⟩,
  ⟨3211404,3523806⟩,
  ⟨3211360,3523768⟩
]

theorem screenA156000Block13664_13696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13664 screenA156000Boundary13696 screenA156000Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13664 screenA156000Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13696_13728 : List CellEndpoint := [
  ⟨3211316,3523729⟩,
  ⟨3211272,3523690⟩,
  ⟨3211228,3523652⟩,
  ⟨3211183,3523613⟩,
  ⟨3211139,3523574⟩,
  ⟨3211095,3523536⟩,
  ⟨3211051,3523497⟩,
  ⟨3211007,3523458⟩,
  ⟨3210963,3523420⟩,
  ⟨3210919,3523381⟩,
  ⟨3210875,3523342⟩,
  ⟨3210831,3523304⟩,
  ⟨3210787,3523265⟩,
  ⟨3210743,3523226⟩,
  ⟨3210698,3523188⟩,
  ⟨3210654,3523149⟩,
  ⟨3210610,3523110⟩,
  ⟨3210566,3523072⟩,
  ⟨3210522,3523033⟩,
  ⟨3210478,3522994⟩,
  ⟨3210434,3522956⟩,
  ⟨3210390,3522917⟩,
  ⟨3210346,3522878⟩,
  ⟨3210302,3522840⟩,
  ⟨3210258,3522801⟩,
  ⟨3210214,3522762⟩,
  ⟨3210170,3522724⟩,
  ⟨3210126,3522685⟩,
  ⟨3210081,3522647⟩,
  ⟨3210037,3522608⟩,
  ⟨3209993,3522569⟩,
  ⟨3209949,3522531⟩
]

theorem screenA156000Block13696_13728 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13696 screenA156000Boundary13728 screenA156000Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13696 screenA156000Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13728_13760 : List CellEndpoint := [
  ⟨3209905,3522492⟩,
  ⟨3209861,3522453⟩,
  ⟨3209817,3522415⟩,
  ⟨3209773,3522376⟩,
  ⟨3209729,3522338⟩,
  ⟨3209685,3522299⟩,
  ⟨3209641,3522260⟩,
  ⟨3209597,3522222⟩,
  ⟨3209553,3522183⟩,
  ⟨3209509,3522145⟩,
  ⟨3209465,3522106⟩,
  ⟨3209421,3522067⟩,
  ⟨3209377,3522029⟩,
  ⟨3209333,3521990⟩,
  ⟨3209289,3521952⟩,
  ⟨3209245,3521913⟩,
  ⟨3209201,3521874⟩,
  ⟨3209157,3521836⟩,
  ⟨3209113,3521797⟩,
  ⟨3209069,3521759⟩,
  ⟨3209025,3521720⟩,
  ⟨3208981,3521682⟩,
  ⟨3208937,3521643⟩,
  ⟨3208893,3521604⟩,
  ⟨3208849,3521566⟩,
  ⟨3208805,3521527⟩,
  ⟨3208761,3521489⟩,
  ⟨3208717,3521450⟩,
  ⟨3208673,3521412⟩,
  ⟨3208629,3521373⟩,
  ⟨3208585,3521335⟩,
  ⟨3208541,3521296⟩
]

theorem screenA156000Block13728_13760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13728 screenA156000Boundary13760 screenA156000Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13728 screenA156000Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13760_13792 : List CellEndpoint := [
  ⟨3208497,3521258⟩,
  ⟨3208453,3521219⟩,
  ⟨3208409,3521180⟩,
  ⟨3208365,3521142⟩,
  ⟨3208321,3521103⟩,
  ⟨3208277,3521065⟩,
  ⟨3208233,3521026⟩,
  ⟨3208189,3520988⟩,
  ⟨3208146,3520949⟩,
  ⟨3208102,3520911⟩,
  ⟨3208058,3520872⟩,
  ⟨3208014,3520834⟩,
  ⟨3207970,3520795⟩,
  ⟨3207926,3520757⟩,
  ⟨3207882,3520718⟩,
  ⟨3207838,3520680⟩,
  ⟨3207794,3520641⟩,
  ⟨3207750,3520603⟩,
  ⟨3207706,3520564⟩,
  ⟨3207662,3520526⟩,
  ⟨3207618,3520487⟩,
  ⟨3207574,3520449⟩,
  ⟨3207531,3520410⟩,
  ⟨3207487,3520372⟩,
  ⟨3207443,3520333⟩,
  ⟨3207399,3520295⟩,
  ⟨3207355,3520256⟩,
  ⟨3207311,3520218⟩,
  ⟨3207267,3520179⟩,
  ⟨3207223,3520141⟩,
  ⟨3207179,3520102⟩,
  ⟨3207135,3520064⟩
]

theorem screenA156000Block13760_13792 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13760 screenA156000Boundary13792 screenA156000Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13760 screenA156000Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13792_13824 : List CellEndpoint := [
  ⟨3207092,3520026⟩,
  ⟨3207048,3519987⟩,
  ⟨3207004,3519949⟩,
  ⟨3206960,3519910⟩,
  ⟨3206916,3519872⟩,
  ⟨3206872,3519833⟩,
  ⟨3206828,3519795⟩,
  ⟨3206784,3519756⟩,
  ⟨3206741,3519718⟩,
  ⟨3206697,3519679⟩,
  ⟨3206653,3519641⟩,
  ⟨3206609,3519603⟩,
  ⟨3206565,3519564⟩,
  ⟨3206521,3519526⟩,
  ⟨3206477,3519487⟩,
  ⟨3206434,3519449⟩,
  ⟨3206390,3519410⟩,
  ⟨3206346,3519372⟩,
  ⟨3206302,3519334⟩,
  ⟨3206258,3519295⟩,
  ⟨3206214,3519257⟩,
  ⟨3206171,3519218⟩,
  ⟨3206127,3519180⟩,
  ⟨3206083,3519142⟩,
  ⟨3206039,3519103⟩,
  ⟨3205995,3519065⟩,
  ⟨3205951,3519026⟩,
  ⟨3205908,3518988⟩,
  ⟨3205864,3518950⟩,
  ⟨3205820,3518911⟩,
  ⟨3205776,3518873⟩,
  ⟨3205732,3518834⟩
]

theorem screenA156000Block13792_13824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13792 screenA156000Boundary13824 screenA156000Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 13792 screenA156000Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows13312_13376 : List CellEndpoint := screenA156000Rows13312_13344++screenA156000Rows13344_13376
theorem screenA156000Block13312_13376 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary13376 screenA156000Rows13312_13376 :=
  screenA156000Block13312_13344.append screenA156000Block13344_13376

def screenA156000Rows13376_13440 : List CellEndpoint := screenA156000Rows13376_13408++screenA156000Rows13408_13440
theorem screenA156000Block13376_13440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13376 screenA156000Boundary13440 screenA156000Rows13376_13440 :=
  screenA156000Block13376_13408.append screenA156000Block13408_13440

def screenA156000Rows13312_13440 : List CellEndpoint := screenA156000Rows13312_13376++screenA156000Rows13376_13440
theorem screenA156000Block13312_13440 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary13440 screenA156000Rows13312_13440 :=
  screenA156000Block13312_13376.append screenA156000Block13376_13440

def screenA156000Rows13440_13504 : List CellEndpoint := screenA156000Rows13440_13472++screenA156000Rows13472_13504
theorem screenA156000Block13440_13504 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13440 screenA156000Boundary13504 screenA156000Rows13440_13504 :=
  screenA156000Block13440_13472.append screenA156000Block13472_13504

def screenA156000Rows13504_13568 : List CellEndpoint := screenA156000Rows13504_13536++screenA156000Rows13536_13568
theorem screenA156000Block13504_13568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13504 screenA156000Boundary13568 screenA156000Rows13504_13568 :=
  screenA156000Block13504_13536.append screenA156000Block13536_13568

def screenA156000Rows13440_13568 : List CellEndpoint := screenA156000Rows13440_13504++screenA156000Rows13504_13568
theorem screenA156000Block13440_13568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13440 screenA156000Boundary13568 screenA156000Rows13440_13568 :=
  screenA156000Block13440_13504.append screenA156000Block13504_13568

def screenA156000Rows13312_13568 : List CellEndpoint := screenA156000Rows13312_13440++screenA156000Rows13440_13568
theorem screenA156000Block13312_13568 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary13568 screenA156000Rows13312_13568 :=
  screenA156000Block13312_13440.append screenA156000Block13440_13568

def screenA156000Rows13568_13632 : List CellEndpoint := screenA156000Rows13568_13600++screenA156000Rows13600_13632
theorem screenA156000Block13568_13632 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13568 screenA156000Boundary13632 screenA156000Rows13568_13632 :=
  screenA156000Block13568_13600.append screenA156000Block13600_13632

def screenA156000Rows13632_13696 : List CellEndpoint := screenA156000Rows13632_13664++screenA156000Rows13664_13696
theorem screenA156000Block13632_13696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13632 screenA156000Boundary13696 screenA156000Rows13632_13696 :=
  screenA156000Block13632_13664.append screenA156000Block13664_13696

def screenA156000Rows13568_13696 : List CellEndpoint := screenA156000Rows13568_13632++screenA156000Rows13632_13696
theorem screenA156000Block13568_13696 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13568 screenA156000Boundary13696 screenA156000Rows13568_13696 :=
  screenA156000Block13568_13632.append screenA156000Block13632_13696

def screenA156000Rows13696_13760 : List CellEndpoint := screenA156000Rows13696_13728++screenA156000Rows13728_13760
theorem screenA156000Block13696_13760 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13696 screenA156000Boundary13760 screenA156000Rows13696_13760 :=
  screenA156000Block13696_13728.append screenA156000Block13728_13760

def screenA156000Rows13760_13824 : List CellEndpoint := screenA156000Rows13760_13792++screenA156000Rows13792_13824
theorem screenA156000Block13760_13824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13760 screenA156000Boundary13824 screenA156000Rows13760_13824 :=
  screenA156000Block13760_13792.append screenA156000Block13792_13824

def screenA156000Rows13696_13824 : List CellEndpoint := screenA156000Rows13696_13760++screenA156000Rows13760_13824
theorem screenA156000Block13696_13824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13696 screenA156000Boundary13824 screenA156000Rows13696_13824 :=
  screenA156000Block13696_13760.append screenA156000Block13760_13824

def screenA156000Rows13568_13824 : List CellEndpoint := screenA156000Rows13568_13696++screenA156000Rows13696_13824
theorem screenA156000Block13568_13824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13568 screenA156000Boundary13824 screenA156000Rows13568_13824 :=
  screenA156000Block13568_13696.append screenA156000Block13696_13824

def screenA156000Rows13312_13824 : List CellEndpoint := screenA156000Rows13312_13568++screenA156000Rows13568_13824
theorem screenA156000Block13312_13824 : GridCertificateBlock screenA156000Parameters screenA156000Boundary13312 screenA156000Boundary13824 screenA156000Rows13312_13824 :=
  screenA156000Block13312_13568.append screenA156000Block13568_13824

end V8.RealModel.ScreenGrid
