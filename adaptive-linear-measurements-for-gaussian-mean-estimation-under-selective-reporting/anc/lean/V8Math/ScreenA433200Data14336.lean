import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows14336_14368 : List CellEndpoint := [
  ⟨3486265,3777338⟩,
  ⟨3486226,3777303⟩,
  ⟨3486187,3777268⟩,
  ⟨3486148,3777234⟩,
  ⟨3486109,3777199⟩,
  ⟨3486069,3777164⟩,
  ⟨3486030,3777130⟩,
  ⟨3485991,3777095⟩,
  ⟨3485952,3777060⟩,
  ⟨3485913,3777025⟩,
  ⟨3485874,3776991⟩,
  ⟨3485835,3776956⟩,
  ⟨3485796,3776921⟩,
  ⟨3485757,3776886⟩,
  ⟨3485718,3776852⟩,
  ⟨3485679,3776817⟩,
  ⟨3485640,3776782⟩,
  ⟨3485601,3776747⟩,
  ⟨3485562,3776713⟩,
  ⟨3485523,3776678⟩,
  ⟨3485484,3776643⟩,
  ⟨3485445,3776609⟩,
  ⟨3485406,3776574⟩,
  ⟨3485367,3776539⟩,
  ⟨3485328,3776504⟩,
  ⟨3485289,3776470⟩,
  ⟨3485250,3776435⟩,
  ⟨3485211,3776400⟩,
  ⟨3485172,3776366⟩,
  ⟨3485133,3776331⟩,
  ⟨3485094,3776296⟩,
  ⟨3485055,3776262⟩
]

theorem screenA433200Block14336_14368 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary14368 screenA433200Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14336 screenA433200Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14368_14400 : List CellEndpoint := [
  ⟨3485016,3776227⟩,
  ⟨3484977,3776192⟩,
  ⟨3484938,3776157⟩,
  ⟨3484899,3776123⟩,
  ⟨3484860,3776088⟩,
  ⟨3484821,3776053⟩,
  ⟨3484782,3776019⟩,
  ⟨3484743,3775984⟩,
  ⟨3484704,3775949⟩,
  ⟨3484665,3775915⟩,
  ⟨3484626,3775880⟩,
  ⟨3484587,3775845⟩,
  ⟨3484548,3775811⟩,
  ⟨3484509,3775776⟩,
  ⟨3484470,3775741⟩,
  ⟨3484431,3775707⟩,
  ⟨3484392,3775672⟩,
  ⟨3484353,3775637⟩,
  ⟨3484314,3775603⟩,
  ⟨3484275,3775568⟩,
  ⟨3484236,3775534⟩,
  ⟨3484197,3775499⟩,
  ⟨3484158,3775464⟩,
  ⟨3484119,3775430⟩,
  ⟨3484080,3775395⟩,
  ⟨3484041,3775360⟩,
  ⟨3484002,3775326⟩,
  ⟨3483964,3775291⟩,
  ⟨3483925,3775256⟩,
  ⟨3483886,3775222⟩,
  ⟨3483847,3775187⟩,
  ⟨3483808,3775153⟩
]

theorem screenA433200Block14368_14400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14368 screenA433200Boundary14400 screenA433200Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14368 screenA433200Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14400_14432 : List CellEndpoint := [
  ⟨3483769,3775118⟩,
  ⟨3483730,3775083⟩,
  ⟨3483691,3775049⟩,
  ⟨3483652,3775014⟩,
  ⟨3483613,3774979⟩,
  ⟨3483574,3774945⟩,
  ⟨3483535,3774910⟩,
  ⟨3483496,3774876⟩,
  ⟨3483457,3774841⟩,
  ⟨3483418,3774806⟩,
  ⟨3483380,3774772⟩,
  ⟨3483341,3774737⟩,
  ⟨3483302,3774703⟩,
  ⟨3483263,3774668⟩,
  ⟨3483224,3774633⟩,
  ⟨3483185,3774599⟩,
  ⟨3483146,3774564⟩,
  ⟨3483107,3774530⟩,
  ⟨3483068,3774495⟩,
  ⟨3483029,3774460⟩,
  ⟨3482991,3774426⟩,
  ⟨3482952,3774391⟩,
  ⟨3482913,3774357⟩,
  ⟨3482874,3774322⟩,
  ⟨3482835,3774288⟩,
  ⟨3482796,3774253⟩,
  ⟨3482757,3774218⟩,
  ⟨3482718,3774184⟩,
  ⟨3482679,3774149⟩,
  ⟨3482641,3774115⟩,
  ⟨3482602,3774080⟩,
  ⟨3482563,3774046⟩
]

theorem screenA433200Block14400_14432 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14400 screenA433200Boundary14432 screenA433200Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14400 screenA433200Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14432_14464 : List CellEndpoint := [
  ⟨3482524,3774011⟩,
  ⟨3482485,3773977⟩,
  ⟨3482446,3773942⟩,
  ⟨3482407,3773907⟩,
  ⟨3482369,3773873⟩,
  ⟨3482330,3773838⟩,
  ⟨3482291,3773804⟩,
  ⟨3482252,3773769⟩,
  ⟨3482213,3773735⟩,
  ⟨3482174,3773700⟩,
  ⟨3482135,3773666⟩,
  ⟨3482097,3773631⟩,
  ⟨3482058,3773597⟩,
  ⟨3482019,3773562⟩,
  ⟨3481980,3773528⟩,
  ⟨3481941,3773493⟩,
  ⟨3481902,3773459⟩,
  ⟨3481864,3773424⟩,
  ⟨3481825,3773390⟩,
  ⟨3481786,3773355⟩,
  ⟨3481747,3773320⟩,
  ⟨3481708,3773286⟩,
  ⟨3481669,3773251⟩,
  ⟨3481631,3773217⟩,
  ⟨3481592,3773182⟩,
  ⟨3481553,3773148⟩,
  ⟨3481514,3773113⟩,
  ⟨3481475,3773079⟩,
  ⟨3481437,3773044⟩,
  ⟨3481398,3773010⟩,
  ⟨3481359,3772975⟩,
  ⟨3481320,3772941⟩
]

theorem screenA433200Block14432_14464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14432 screenA433200Boundary14464 screenA433200Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14432 screenA433200Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14464_14496 : List CellEndpoint := [
  ⟨3481281,3772906⟩,
  ⟨3481243,3772872⟩,
  ⟨3481204,3772838⟩,
  ⟨3481165,3772803⟩,
  ⟨3481126,3772769⟩,
  ⟨3481087,3772734⟩,
  ⟨3481049,3772700⟩,
  ⟨3481010,3772665⟩,
  ⟨3480971,3772631⟩,
  ⟨3480932,3772596⟩,
  ⟨3480894,3772562⟩,
  ⟨3480855,3772527⟩,
  ⟨3480816,3772493⟩,
  ⟨3480777,3772458⟩,
  ⟨3480738,3772424⟩,
  ⟨3480700,3772389⟩,
  ⟨3480661,3772355⟩,
  ⟨3480622,3772321⟩,
  ⟨3480583,3772286⟩,
  ⟨3480545,3772252⟩,
  ⟨3480506,3772217⟩,
  ⟨3480467,3772183⟩,
  ⟨3480428,3772148⟩,
  ⟨3480390,3772114⟩,
  ⟨3480351,3772079⟩,
  ⟨3480312,3772045⟩,
  ⟨3480273,3772011⟩,
  ⟨3480235,3771976⟩,
  ⟨3480196,3771942⟩,
  ⟨3480157,3771907⟩,
  ⟨3480118,3771873⟩,
  ⟨3480080,3771838⟩
]

theorem screenA433200Block14464_14496 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14464 screenA433200Boundary14496 screenA433200Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14464 screenA433200Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14496_14528 : List CellEndpoint := [
  ⟨3480041,3771804⟩,
  ⟨3480002,3771770⟩,
  ⟨3479963,3771735⟩,
  ⟨3479925,3771701⟩,
  ⟨3479886,3771666⟩,
  ⟨3479847,3771632⟩,
  ⟨3479809,3771598⟩,
  ⟨3479770,3771563⟩,
  ⟨3479731,3771529⟩,
  ⟨3479692,3771494⟩,
  ⟨3479654,3771460⟩,
  ⟨3479615,3771426⟩,
  ⟨3479576,3771391⟩,
  ⟨3479538,3771357⟩,
  ⟨3479499,3771322⟩,
  ⟨3479460,3771288⟩,
  ⟨3479421,3771254⟩,
  ⟨3479383,3771219⟩,
  ⟨3479344,3771185⟩,
  ⟨3479305,3771150⟩,
  ⟨3479267,3771116⟩,
  ⟨3479228,3771082⟩,
  ⟨3479189,3771047⟩,
  ⟨3479151,3771013⟩,
  ⟨3479112,3770979⟩,
  ⟨3479073,3770944⟩,
  ⟨3479035,3770910⟩,
  ⟨3478996,3770875⟩,
  ⟨3478957,3770841⟩,
  ⟨3478919,3770807⟩,
  ⟨3478880,3770772⟩,
  ⟨3478841,3770738⟩
]

theorem screenA433200Block14496_14528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14496 screenA433200Boundary14528 screenA433200Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14496 screenA433200Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14528_14560 : List CellEndpoint := [
  ⟨3478803,3770704⟩,
  ⟨3478764,3770669⟩,
  ⟨3478725,3770635⟩,
  ⟨3478687,3770601⟩,
  ⟨3478648,3770566⟩,
  ⟨3478609,3770532⟩,
  ⟨3478571,3770498⟩,
  ⟨3478532,3770463⟩,
  ⟨3478493,3770429⟩,
  ⟨3478455,3770395⟩,
  ⟨3478416,3770360⟩,
  ⟨3478377,3770326⟩,
  ⟨3478339,3770292⟩,
  ⟨3478300,3770257⟩,
  ⟨3478261,3770223⟩,
  ⟨3478223,3770189⟩,
  ⟨3478184,3770154⟩,
  ⟨3478145,3770120⟩,
  ⟨3478107,3770086⟩,
  ⟨3478068,3770051⟩,
  ⟨3478030,3770017⟩,
  ⟨3477991,3769983⟩,
  ⟨3477952,3769948⟩,
  ⟨3477914,3769914⟩,
  ⟨3477875,3769880⟩,
  ⟨3477836,3769846⟩,
  ⟨3477798,3769811⟩,
  ⟨3477759,3769777⟩,
  ⟨3477721,3769743⟩,
  ⟨3477682,3769708⟩,
  ⟨3477643,3769674⟩,
  ⟨3477605,3769640⟩
]

theorem screenA433200Block14528_14560 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14528 screenA433200Boundary14560 screenA433200Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14528 screenA433200Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14560_14592 : List CellEndpoint := [
  ⟨3477566,3769605⟩,
  ⟨3477528,3769571⟩,
  ⟨3477489,3769537⟩,
  ⟨3477450,3769503⟩,
  ⟨3477412,3769468⟩,
  ⟨3477373,3769434⟩,
  ⟨3477335,3769400⟩,
  ⟨3477296,3769366⟩,
  ⟨3477257,3769331⟩,
  ⟨3477219,3769297⟩,
  ⟨3477180,3769263⟩,
  ⟨3477142,3769228⟩,
  ⟨3477103,3769194⟩,
  ⟨3477065,3769160⟩,
  ⟨3477026,3769126⟩,
  ⟨3476987,3769091⟩,
  ⟨3476949,3769057⟩,
  ⟨3476910,3769023⟩,
  ⟨3476872,3768989⟩,
  ⟨3476833,3768954⟩,
  ⟨3476795,3768920⟩,
  ⟨3476756,3768886⟩,
  ⟨3476717,3768852⟩,
  ⟨3476679,3768817⟩,
  ⟨3476640,3768783⟩,
  ⟨3476602,3768749⟩,
  ⟨3476563,3768715⟩,
  ⟨3476525,3768681⟩,
  ⟨3476486,3768646⟩,
  ⟨3476448,3768612⟩,
  ⟨3476409,3768578⟩,
  ⟨3476371,3768544⟩
]

theorem screenA433200Block14560_14592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14560 screenA433200Boundary14592 screenA433200Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14560 screenA433200Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14592_14624 : List CellEndpoint := [
  ⟨3476332,3768509⟩,
  ⟨3476293,3768475⟩,
  ⟨3476255,3768441⟩,
  ⟨3476216,3768407⟩,
  ⟨3476178,3768373⟩,
  ⟨3476139,3768338⟩,
  ⟨3476101,3768304⟩,
  ⟨3476062,3768270⟩,
  ⟨3476024,3768236⟩,
  ⟨3475985,3768202⟩,
  ⟨3475947,3768167⟩,
  ⟨3475908,3768133⟩,
  ⟨3475870,3768099⟩,
  ⟨3475831,3768065⟩,
  ⟨3475793,3768031⟩,
  ⟨3475754,3767996⟩,
  ⟨3475716,3767962⟩,
  ⟨3475677,3767928⟩,
  ⟨3475639,3767894⟩,
  ⟨3475600,3767860⟩,
  ⟨3475562,3767825⟩,
  ⟨3475523,3767791⟩,
  ⟨3475485,3767757⟩,
  ⟨3475446,3767723⟩,
  ⟨3475408,3767689⟩,
  ⟨3475369,3767655⟩,
  ⟨3475331,3767620⟩,
  ⟨3475292,3767586⟩,
  ⟨3475254,3767552⟩,
  ⟨3475215,3767518⟩,
  ⟨3475177,3767484⟩,
  ⟨3475138,3767450⟩
]

theorem screenA433200Block14592_14624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14592 screenA433200Boundary14624 screenA433200Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14592 screenA433200Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14624_14656 : List CellEndpoint := [
  ⟨3475100,3767415⟩,
  ⟨3475061,3767381⟩,
  ⟨3475023,3767347⟩,
  ⟨3474984,3767313⟩,
  ⟨3474946,3767279⟩,
  ⟨3474907,3767245⟩,
  ⟨3474869,3767211⟩,
  ⟨3474831,3767176⟩,
  ⟨3474792,3767142⟩,
  ⟨3474754,3767108⟩,
  ⟨3474715,3767074⟩,
  ⟨3474677,3767040⟩,
  ⟨3474638,3767006⟩,
  ⟨3474600,3766972⟩,
  ⟨3474561,3766938⟩,
  ⟨3474523,3766903⟩,
  ⟨3474485,3766869⟩,
  ⟨3474446,3766835⟩,
  ⟨3474408,3766801⟩,
  ⟨3474369,3766767⟩,
  ⟨3474331,3766733⟩,
  ⟨3474292,3766699⟩,
  ⟨3474254,3766665⟩,
  ⟨3474216,3766631⟩,
  ⟨3474177,3766596⟩,
  ⟨3474139,3766562⟩,
  ⟨3474100,3766528⟩,
  ⟨3474062,3766494⟩,
  ⟨3474023,3766460⟩,
  ⟨3473985,3766426⟩,
  ⟨3473947,3766392⟩,
  ⟨3473908,3766358⟩
]

theorem screenA433200Block14624_14656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14624 screenA433200Boundary14656 screenA433200Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14624 screenA433200Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14656_14688 : List CellEndpoint := [
  ⟨3473870,3766324⟩,
  ⟨3473831,3766290⟩,
  ⟨3473793,3766255⟩,
  ⟨3473755,3766221⟩,
  ⟨3473716,3766187⟩,
  ⟨3473678,3766153⟩,
  ⟨3473639,3766119⟩,
  ⟨3473601,3766085⟩,
  ⟨3473563,3766051⟩,
  ⟨3473524,3766017⟩,
  ⟨3473486,3765983⟩,
  ⟨3473447,3765949⟩,
  ⟨3473409,3765915⟩,
  ⟨3473371,3765881⟩,
  ⟨3473332,3765847⟩,
  ⟨3473294,3765813⟩,
  ⟨3473256,3765778⟩,
  ⟨3473217,3765744⟩,
  ⟨3473179,3765710⟩,
  ⟨3473140,3765676⟩,
  ⟨3473102,3765642⟩,
  ⟨3473064,3765608⟩,
  ⟨3473025,3765574⟩,
  ⟨3472987,3765540⟩,
  ⟨3472949,3765506⟩,
  ⟨3472910,3765472⟩,
  ⟨3472872,3765438⟩,
  ⟨3472833,3765404⟩,
  ⟨3472795,3765370⟩,
  ⟨3472757,3765336⟩,
  ⟨3472718,3765302⟩,
  ⟨3472680,3765268⟩
]

theorem screenA433200Block14656_14688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14656 screenA433200Boundary14688 screenA433200Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14656 screenA433200Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14688_14720 : List CellEndpoint := [
  ⟨3472642,3765234⟩,
  ⟨3472603,3765200⟩,
  ⟨3472565,3765166⟩,
  ⟨3472527,3765132⟩,
  ⟨3472488,3765098⟩,
  ⟨3472450,3765064⟩,
  ⟨3472412,3765030⟩,
  ⟨3472373,3764996⟩,
  ⟨3472335,3764962⟩,
  ⟨3472297,3764928⟩,
  ⟨3472258,3764894⟩,
  ⟨3472220,3764860⟩,
  ⟨3472182,3764826⟩,
  ⟨3472143,3764792⟩,
  ⟨3472105,3764758⟩,
  ⟨3472067,3764724⟩,
  ⟨3472028,3764690⟩,
  ⟨3471990,3764656⟩,
  ⟨3471952,3764622⟩,
  ⟨3471914,3764588⟩,
  ⟨3471875,3764554⟩,
  ⟨3471837,3764520⟩,
  ⟨3471799,3764486⟩,
  ⟨3471760,3764452⟩,
  ⟨3471722,3764418⟩,
  ⟨3471684,3764384⟩,
  ⟨3471645,3764350⟩,
  ⟨3471607,3764316⟩,
  ⟨3471569,3764282⟩,
  ⟨3471531,3764248⟩,
  ⟨3471492,3764214⟩,
  ⟨3471454,3764180⟩
]

theorem screenA433200Block14688_14720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14688 screenA433200Boundary14720 screenA433200Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14688 screenA433200Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14720_14752 : List CellEndpoint := [
  ⟨3471416,3764146⟩,
  ⟨3471377,3764112⟩,
  ⟨3471339,3764078⟩,
  ⟨3471301,3764044⟩,
  ⟨3471263,3764010⟩,
  ⟨3471224,3763976⟩,
  ⟨3471186,3763943⟩,
  ⟨3471148,3763909⟩,
  ⟨3471110,3763875⟩,
  ⟨3471071,3763841⟩,
  ⟨3471033,3763807⟩,
  ⟨3470995,3763773⟩,
  ⟨3470957,3763739⟩,
  ⟨3470918,3763705⟩,
  ⟨3470880,3763671⟩,
  ⟨3470842,3763637⟩,
  ⟨3470804,3763603⟩,
  ⟨3470765,3763569⟩,
  ⟨3470727,3763535⟩,
  ⟨3470689,3763501⟩,
  ⟨3470651,3763468⟩,
  ⟨3470612,3763434⟩,
  ⟨3470574,3763400⟩,
  ⟨3470536,3763366⟩,
  ⟨3470498,3763332⟩,
  ⟨3470459,3763298⟩,
  ⟨3470421,3763264⟩,
  ⟨3470383,3763230⟩,
  ⟨3470345,3763196⟩,
  ⟨3470307,3763162⟩,
  ⟨3470268,3763128⟩,
  ⟨3470230,3763095⟩
]

theorem screenA433200Block14720_14752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14720 screenA433200Boundary14752 screenA433200Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14720 screenA433200Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14752_14784 : List CellEndpoint := [
  ⟨3470192,3763061⟩,
  ⟨3470154,3763027⟩,
  ⟨3470115,3762993⟩,
  ⟨3470077,3762959⟩,
  ⟨3470039,3762925⟩,
  ⟨3470001,3762891⟩,
  ⟨3469963,3762857⟩,
  ⟨3469924,3762823⟩,
  ⟨3469886,3762790⟩,
  ⟨3469848,3762756⟩,
  ⟨3469810,3762722⟩,
  ⟨3469772,3762688⟩,
  ⟨3469733,3762654⟩,
  ⟨3469695,3762620⟩,
  ⟨3469657,3762586⟩,
  ⟨3469619,3762553⟩,
  ⟨3469581,3762519⟩,
  ⟨3469543,3762485⟩,
  ⟨3469504,3762451⟩,
  ⟨3469466,3762417⟩,
  ⟨3469428,3762383⟩,
  ⟨3469390,3762349⟩,
  ⟨3469352,3762316⟩,
  ⟨3469313,3762282⟩,
  ⟨3469275,3762248⟩,
  ⟨3469237,3762214⟩,
  ⟨3469199,3762180⟩,
  ⟨3469161,3762146⟩,
  ⟨3469123,3762112⟩,
  ⟨3469085,3762079⟩,
  ⟨3469046,3762045⟩,
  ⟨3469008,3762011⟩
]

theorem screenA433200Block14752_14784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14752 screenA433200Boundary14784 screenA433200Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14752 screenA433200Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14784_14816 : List CellEndpoint := [
  ⟨3468970,3761977⟩,
  ⟨3468932,3761943⟩,
  ⟨3468894,3761910⟩,
  ⟨3468856,3761876⟩,
  ⟨3468817,3761842⟩,
  ⟨3468779,3761808⟩,
  ⟨3468741,3761774⟩,
  ⟨3468703,3761740⟩,
  ⟨3468665,3761707⟩,
  ⟨3468627,3761673⟩,
  ⟨3468589,3761639⟩,
  ⟨3468551,3761605⟩,
  ⟨3468512,3761571⟩,
  ⟨3468474,3761538⟩,
  ⟨3468436,3761504⟩,
  ⟨3468398,3761470⟩,
  ⟨3468360,3761436⟩,
  ⟨3468322,3761402⟩,
  ⟨3468284,3761369⟩,
  ⟨3468246,3761335⟩,
  ⟨3468207,3761301⟩,
  ⟨3468169,3761267⟩,
  ⟨3468131,3761233⟩,
  ⟨3468093,3761200⟩,
  ⟨3468055,3761166⟩,
  ⟨3468017,3761132⟩,
  ⟨3467979,3761098⟩,
  ⟨3467941,3761065⟩,
  ⟨3467903,3761031⟩,
  ⟨3467865,3760997⟩,
  ⟨3467826,3760963⟩,
  ⟨3467788,3760930⟩
]

theorem screenA433200Block14784_14816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14784 screenA433200Boundary14816 screenA433200Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14784 screenA433200Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14816_14848 : List CellEndpoint := [
  ⟨3467750,3760896⟩,
  ⟨3467712,3760862⟩,
  ⟨3467674,3760828⟩,
  ⟨3467636,3760794⟩,
  ⟨3467598,3760761⟩,
  ⟨3467560,3760727⟩,
  ⟨3467522,3760693⟩,
  ⟨3467484,3760659⟩,
  ⟨3467446,3760626⟩,
  ⟨3467408,3760592⟩,
  ⟨3467369,3760558⟩,
  ⟨3467331,3760524⟩,
  ⟨3467293,3760491⟩,
  ⟨3467255,3760457⟩,
  ⟨3467217,3760423⟩,
  ⟨3467179,3760390⟩,
  ⟨3467141,3760356⟩,
  ⟨3467103,3760322⟩,
  ⟨3467065,3760288⟩,
  ⟨3467027,3760255⟩,
  ⟨3466989,3760221⟩,
  ⟨3466951,3760187⟩,
  ⟨3466913,3760153⟩,
  ⟨3466875,3760120⟩,
  ⟨3466837,3760086⟩,
  ⟨3466799,3760052⟩,
  ⟨3466761,3760019⟩,
  ⟨3466723,3759985⟩,
  ⟨3466685,3759951⟩,
  ⟨3466646,3759917⟩,
  ⟨3466608,3759884⟩,
  ⟨3466570,3759850⟩
]

theorem screenA433200Block14816_14848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14816 screenA433200Boundary14848 screenA433200Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 14816 screenA433200Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows14336_14400 : List CellEndpoint := screenA433200Rows14336_14368++screenA433200Rows14368_14400
theorem screenA433200Block14336_14400 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary14400 screenA433200Rows14336_14400 :=
  screenA433200Block14336_14368.append screenA433200Block14368_14400

def screenA433200Rows14400_14464 : List CellEndpoint := screenA433200Rows14400_14432++screenA433200Rows14432_14464
theorem screenA433200Block14400_14464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14400 screenA433200Boundary14464 screenA433200Rows14400_14464 :=
  screenA433200Block14400_14432.append screenA433200Block14432_14464

def screenA433200Rows14336_14464 : List CellEndpoint := screenA433200Rows14336_14400++screenA433200Rows14400_14464
theorem screenA433200Block14336_14464 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary14464 screenA433200Rows14336_14464 :=
  screenA433200Block14336_14400.append screenA433200Block14400_14464

def screenA433200Rows14464_14528 : List CellEndpoint := screenA433200Rows14464_14496++screenA433200Rows14496_14528
theorem screenA433200Block14464_14528 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14464 screenA433200Boundary14528 screenA433200Rows14464_14528 :=
  screenA433200Block14464_14496.append screenA433200Block14496_14528

def screenA433200Rows14528_14592 : List CellEndpoint := screenA433200Rows14528_14560++screenA433200Rows14560_14592
theorem screenA433200Block14528_14592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14528 screenA433200Boundary14592 screenA433200Rows14528_14592 :=
  screenA433200Block14528_14560.append screenA433200Block14560_14592

def screenA433200Rows14464_14592 : List CellEndpoint := screenA433200Rows14464_14528++screenA433200Rows14528_14592
theorem screenA433200Block14464_14592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14464 screenA433200Boundary14592 screenA433200Rows14464_14592 :=
  screenA433200Block14464_14528.append screenA433200Block14528_14592

def screenA433200Rows14336_14592 : List CellEndpoint := screenA433200Rows14336_14464++screenA433200Rows14464_14592
theorem screenA433200Block14336_14592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary14592 screenA433200Rows14336_14592 :=
  screenA433200Block14336_14464.append screenA433200Block14464_14592

def screenA433200Rows14592_14656 : List CellEndpoint := screenA433200Rows14592_14624++screenA433200Rows14624_14656
theorem screenA433200Block14592_14656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14592 screenA433200Boundary14656 screenA433200Rows14592_14656 :=
  screenA433200Block14592_14624.append screenA433200Block14624_14656

def screenA433200Rows14656_14720 : List CellEndpoint := screenA433200Rows14656_14688++screenA433200Rows14688_14720
theorem screenA433200Block14656_14720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14656 screenA433200Boundary14720 screenA433200Rows14656_14720 :=
  screenA433200Block14656_14688.append screenA433200Block14688_14720

def screenA433200Rows14592_14720 : List CellEndpoint := screenA433200Rows14592_14656++screenA433200Rows14656_14720
theorem screenA433200Block14592_14720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14592 screenA433200Boundary14720 screenA433200Rows14592_14720 :=
  screenA433200Block14592_14656.append screenA433200Block14656_14720

def screenA433200Rows14720_14784 : List CellEndpoint := screenA433200Rows14720_14752++screenA433200Rows14752_14784
theorem screenA433200Block14720_14784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14720 screenA433200Boundary14784 screenA433200Rows14720_14784 :=
  screenA433200Block14720_14752.append screenA433200Block14752_14784

def screenA433200Rows14784_14848 : List CellEndpoint := screenA433200Rows14784_14816++screenA433200Rows14816_14848
theorem screenA433200Block14784_14848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14784 screenA433200Boundary14848 screenA433200Rows14784_14848 :=
  screenA433200Block14784_14816.append screenA433200Block14816_14848

def screenA433200Rows14720_14848 : List CellEndpoint := screenA433200Rows14720_14784++screenA433200Rows14784_14848
theorem screenA433200Block14720_14848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14720 screenA433200Boundary14848 screenA433200Rows14720_14848 :=
  screenA433200Block14720_14784.append screenA433200Block14784_14848

def screenA433200Rows14592_14848 : List CellEndpoint := screenA433200Rows14592_14720++screenA433200Rows14720_14848
theorem screenA433200Block14592_14848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14592 screenA433200Boundary14848 screenA433200Rows14592_14848 :=
  screenA433200Block14592_14720.append screenA433200Block14720_14848

def screenA433200Rows14336_14848 : List CellEndpoint := screenA433200Rows14336_14592++screenA433200Rows14592_14848
theorem screenA433200Block14336_14848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary14336 screenA433200Boundary14848 screenA433200Rows14336_14848 :=
  screenA433200Block14336_14592.append screenA433200Block14592_14848

end V8.RealModel.ScreenGrid
