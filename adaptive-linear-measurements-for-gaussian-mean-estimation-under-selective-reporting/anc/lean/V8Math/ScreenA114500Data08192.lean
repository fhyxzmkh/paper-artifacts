import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows08192_08224 : List CellEndpoint := [
  ⟨3413102,3702926⟩,
  ⟨3413035,3702864⟩,
  ⟨3412967,3702802⟩,
  ⟨3412900,3702740⟩,
  ⟨3412833,3702678⟩,
  ⟨3412766,3702616⟩,
  ⟨3412699,3702554⟩,
  ⟨3412631,3702492⟩,
  ⟨3412564,3702430⟩,
  ⟨3412497,3702369⟩,
  ⟨3412430,3702307⟩,
  ⟨3412363,3702245⟩,
  ⟨3412295,3702183⟩,
  ⟨3412228,3702121⟩,
  ⟨3412161,3702059⟩,
  ⟨3412094,3701998⟩,
  ⟨3412027,3701936⟩,
  ⟨3411960,3701874⟩,
  ⟨3411893,3701812⟩,
  ⟨3411826,3701750⟩,
  ⟨3411758,3701689⟩,
  ⟨3411691,3701627⟩,
  ⟨3411624,3701565⟩,
  ⟨3411557,3701503⟩,
  ⟨3411490,3701441⟩,
  ⟨3411423,3701380⟩,
  ⟨3411356,3701318⟩,
  ⟨3411289,3701256⟩,
  ⟨3411222,3701195⟩,
  ⟨3411155,3701133⟩,
  ⟨3411088,3701071⟩,
  ⟨3411021,3701009⟩
]

theorem screenA114500Block08192_08224 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary08224 screenA114500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8192 screenA114500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08224_08256 : List CellEndpoint := [
  ⟨3410954,3700948⟩,
  ⟨3410887,3700886⟩,
  ⟨3410820,3700824⟩,
  ⟨3410753,3700763⟩,
  ⟨3410686,3700701⟩,
  ⟨3410619,3700639⟩,
  ⟨3410552,3700578⟩,
  ⟨3410485,3700516⟩,
  ⟨3410418,3700454⟩,
  ⟨3410351,3700393⟩,
  ⟨3410284,3700331⟩,
  ⟨3410217,3700269⟩,
  ⟨3410150,3700208⟩,
  ⟨3410083,3700146⟩,
  ⟨3410016,3700084⟩,
  ⟨3409949,3700023⟩,
  ⟨3409882,3699961⟩,
  ⟨3409815,3699900⟩,
  ⟨3409748,3699838⟩,
  ⟨3409681,3699777⟩,
  ⟨3409615,3699715⟩,
  ⟨3409548,3699653⟩,
  ⟨3409481,3699592⟩,
  ⟨3409414,3699530⟩,
  ⟨3409347,3699469⟩,
  ⟨3409280,3699407⟩,
  ⟨3409213,3699346⟩,
  ⟨3409146,3699284⟩,
  ⟨3409080,3699223⟩,
  ⟨3409013,3699161⟩,
  ⟨3408946,3699100⟩,
  ⟨3408879,3699038⟩
]

theorem screenA114500Block08224_08256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08224 screenA114500Boundary08256 screenA114500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8224 screenA114500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08256_08288 : List CellEndpoint := [
  ⟨3408812,3698977⟩,
  ⟨3408746,3698915⟩,
  ⟨3408679,3698854⟩,
  ⟨3408612,3698792⟩,
  ⟨3408545,3698731⟩,
  ⟨3408478,3698669⟩,
  ⟨3408412,3698608⟩,
  ⟨3408345,3698546⟩,
  ⟨3408278,3698485⟩,
  ⟨3408211,3698423⟩,
  ⟨3408145,3698362⟩,
  ⟨3408078,3698301⟩,
  ⟨3408011,3698239⟩,
  ⟨3407944,3698178⟩,
  ⟨3407878,3698116⟩,
  ⟨3407811,3698055⟩,
  ⟨3407744,3697994⟩,
  ⟨3407677,3697932⟩,
  ⟨3407611,3697871⟩,
  ⟨3407544,3697809⟩,
  ⟨3407477,3697748⟩,
  ⟨3407411,3697687⟩,
  ⟨3407344,3697625⟩,
  ⟨3407277,3697564⟩,
  ⟨3407211,3697503⟩,
  ⟨3407144,3697441⟩,
  ⟨3407077,3697380⟩,
  ⟨3407011,3697319⟩,
  ⟨3406944,3697257⟩,
  ⟨3406878,3697196⟩,
  ⟨3406811,3697135⟩,
  ⟨3406744,3697073⟩
]

theorem screenA114500Block08256_08288 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08256 screenA114500Boundary08288 screenA114500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8256 screenA114500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08288_08320 : List CellEndpoint := [
  ⟨3406678,3697012⟩,
  ⟨3406611,3696951⟩,
  ⟨3406545,3696890⟩,
  ⟨3406478,3696828⟩,
  ⟨3406411,3696767⟩,
  ⟨3406345,3696706⟩,
  ⟨3406278,3696645⟩,
  ⟨3406212,3696583⟩,
  ⟨3406145,3696522⟩,
  ⟨3406079,3696461⟩,
  ⟨3406012,3696400⟩,
  ⟨3405945,3696338⟩,
  ⟨3405879,3696277⟩,
  ⟨3405812,3696216⟩,
  ⟨3405746,3696155⟩,
  ⟨3405679,3696094⟩,
  ⟨3405613,3696032⟩,
  ⟨3405546,3695971⟩,
  ⟨3405480,3695910⟩,
  ⟨3405413,3695849⟩,
  ⟨3405347,3695788⟩,
  ⟨3405280,3695727⟩,
  ⟨3405214,3695665⟩,
  ⟨3405148,3695604⟩,
  ⟨3405081,3695543⟩,
  ⟨3405015,3695482⟩,
  ⟨3404948,3695421⟩,
  ⟨3404882,3695360⟩,
  ⟨3404815,3695299⟩,
  ⟨3404749,3695238⟩,
  ⟨3404683,3695177⟩,
  ⟨3404616,3695115⟩
]

theorem screenA114500Block08288_08320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08288 screenA114500Boundary08320 screenA114500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8288 screenA114500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08320_08352 : List CellEndpoint := [
  ⟨3404550,3695054⟩,
  ⟨3404483,3694993⟩,
  ⟨3404417,3694932⟩,
  ⟨3404351,3694871⟩,
  ⟨3404284,3694810⟩,
  ⟨3404218,3694749⟩,
  ⟨3404151,3694688⟩,
  ⟨3404085,3694627⟩,
  ⟨3404019,3694566⟩,
  ⟨3403952,3694505⟩,
  ⟨3403886,3694444⟩,
  ⟨3403820,3694383⟩,
  ⟨3403753,3694322⟩,
  ⟨3403687,3694261⟩,
  ⟨3403621,3694200⟩,
  ⟨3403555,3694139⟩,
  ⟨3403488,3694078⟩,
  ⟨3403422,3694017⟩,
  ⟨3403356,3693956⟩,
  ⟨3403289,3693895⟩,
  ⟨3403223,3693834⟩,
  ⟨3403157,3693773⟩,
  ⟨3403091,3693712⟩,
  ⟨3403024,3693651⟩,
  ⟨3402958,3693590⟩,
  ⟨3402892,3693529⟩,
  ⟨3402826,3693469⟩,
  ⟨3402759,3693408⟩,
  ⟨3402693,3693347⟩,
  ⟨3402627,3693286⟩,
  ⟨3402561,3693225⟩,
  ⟨3402495,3693164⟩
]

theorem screenA114500Block08320_08352 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08320 screenA114500Boundary08352 screenA114500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8320 screenA114500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08352_08384 : List CellEndpoint := [
  ⟨3402428,3693103⟩,
  ⟨3402362,3693042⟩,
  ⟨3402296,3692981⟩,
  ⟨3402230,3692921⟩,
  ⟨3402164,3692860⟩,
  ⟨3402098,3692799⟩,
  ⟨3402031,3692738⟩,
  ⟨3401965,3692677⟩,
  ⟨3401899,3692616⟩,
  ⟨3401833,3692556⟩,
  ⟨3401767,3692495⟩,
  ⟨3401701,3692434⟩,
  ⟨3401635,3692373⟩,
  ⟨3401569,3692312⟩,
  ⟨3401503,3692252⟩,
  ⟨3401436,3692191⟩,
  ⟨3401370,3692130⟩,
  ⟨3401304,3692069⟩,
  ⟨3401238,3692009⟩,
  ⟨3401172,3691948⟩,
  ⟨3401106,3691887⟩,
  ⟨3401040,3691826⟩,
  ⟨3400974,3691766⟩,
  ⟨3400908,3691705⟩,
  ⟨3400842,3691644⟩,
  ⟨3400776,3691583⟩,
  ⟨3400710,3691523⟩,
  ⟨3400644,3691462⟩,
  ⟨3400578,3691401⟩,
  ⟨3400512,3691341⟩,
  ⟨3400446,3691280⟩,
  ⟨3400380,3691219⟩
]

theorem screenA114500Block08352_08384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08352 screenA114500Boundary08384 screenA114500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8352 screenA114500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08384_08416 : List CellEndpoint := [
  ⟨3400314,3691159⟩,
  ⟨3400248,3691098⟩,
  ⟨3400182,3691037⟩,
  ⟨3400116,3690977⟩,
  ⟨3400050,3690916⟩,
  ⟨3399984,3690855⟩,
  ⟨3399918,3690795⟩,
  ⟨3399852,3690734⟩,
  ⟨3399786,3690673⟩,
  ⟨3399720,3690613⟩,
  ⟨3399654,3690552⟩,
  ⟨3399588,3690492⟩,
  ⟨3399522,3690431⟩,
  ⟨3399456,3690370⟩,
  ⟨3399391,3690310⟩,
  ⟨3399325,3690249⟩,
  ⟨3399259,3690189⟩,
  ⟨3399193,3690128⟩,
  ⟨3399127,3690068⟩,
  ⟨3399061,3690007⟩,
  ⟨3398995,3689946⟩,
  ⟨3398930,3689886⟩,
  ⟨3398864,3689825⟩,
  ⟨3398798,3689765⟩,
  ⟨3398732,3689704⟩,
  ⟨3398666,3689644⟩,
  ⟨3398600,3689583⟩,
  ⟨3398535,3689523⟩,
  ⟨3398469,3689462⟩,
  ⟨3398403,3689402⟩,
  ⟨3398337,3689341⟩,
  ⟨3398271,3689281⟩
]

theorem screenA114500Block08384_08416 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08384 screenA114500Boundary08416 screenA114500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8384 screenA114500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08416_08448 : List CellEndpoint := [
  ⟨3398206,3689220⟩,
  ⟨3398140,3689160⟩,
  ⟨3398074,3689100⟩,
  ⟨3398008,3689039⟩,
  ⟨3397942,3688979⟩,
  ⟨3397877,3688918⟩,
  ⟨3397811,3688858⟩,
  ⟨3397745,3688797⟩,
  ⟨3397679,3688737⟩,
  ⟨3397614,3688677⟩,
  ⟨3397548,3688616⟩,
  ⟨3397482,3688556⟩,
  ⟨3397417,3688495⟩,
  ⟨3397351,3688435⟩,
  ⟨3397285,3688375⟩,
  ⟨3397220,3688314⟩,
  ⟨3397154,3688254⟩,
  ⟨3397088,3688193⟩,
  ⟨3397022,3688133⟩,
  ⟨3396957,3688073⟩,
  ⟨3396891,3688012⟩,
  ⟨3396826,3687952⟩,
  ⟨3396760,3687892⟩,
  ⟨3396694,3687831⟩,
  ⟨3396629,3687771⟩,
  ⟨3396563,3687711⟩,
  ⟨3396497,3687650⟩,
  ⟨3396432,3687590⟩,
  ⟨3396366,3687530⟩,
  ⟨3396301,3687470⟩,
  ⟨3396235,3687409⟩,
  ⟨3396169,3687349⟩
]

theorem screenA114500Block08416_08448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08416 screenA114500Boundary08448 screenA114500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8416 screenA114500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08448_08480 : List CellEndpoint := [
  ⟨3396104,3687289⟩,
  ⟨3396038,3687229⟩,
  ⟨3395973,3687168⟩,
  ⟨3395907,3687108⟩,
  ⟨3395842,3687048⟩,
  ⟨3395776,3686988⟩,
  ⟨3395710,3686927⟩,
  ⟨3395645,3686867⟩,
  ⟨3395579,3686807⟩,
  ⟨3395514,3686747⟩,
  ⟨3395448,3686686⟩,
  ⟨3395383,3686626⟩,
  ⟨3395317,3686566⟩,
  ⟨3395252,3686506⟩,
  ⟨3395186,3686446⟩,
  ⟨3395121,3686386⟩,
  ⟨3395055,3686325⟩,
  ⟨3394990,3686265⟩,
  ⟨3394924,3686205⟩,
  ⟨3394859,3686145⟩,
  ⟨3394794,3686085⟩,
  ⟨3394728,3686025⟩,
  ⟨3394663,3685965⟩,
  ⟨3394597,3685904⟩,
  ⟨3394532,3685844⟩,
  ⟨3394466,3685784⟩,
  ⟨3394401,3685724⟩,
  ⟨3394335,3685664⟩,
  ⟨3394270,3685604⟩,
  ⟨3394205,3685544⟩,
  ⟨3394139,3685484⟩,
  ⟨3394074,3685424⟩
]

theorem screenA114500Block08448_08480 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08448 screenA114500Boundary08480 screenA114500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8448 screenA114500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08480_08512 : List CellEndpoint := [
  ⟨3394009,3685364⟩,
  ⟨3393943,3685303⟩,
  ⟨3393878,3685243⟩,
  ⟨3393812,3685183⟩,
  ⟨3393747,3685123⟩,
  ⟨3393682,3685063⟩,
  ⟨3393616,3685003⟩,
  ⟨3393551,3684943⟩,
  ⟨3393486,3684883⟩,
  ⟨3393420,3684823⟩,
  ⟨3393355,3684763⟩,
  ⟨3393290,3684703⟩,
  ⟨3393224,3684643⟩,
  ⟨3393159,3684583⟩,
  ⟨3393094,3684523⟩,
  ⟨3393029,3684463⟩,
  ⟨3392963,3684403⟩,
  ⟨3392898,3684343⟩,
  ⟨3392833,3684283⟩,
  ⟨3392767,3684223⟩,
  ⟨3392702,3684163⟩,
  ⟨3392637,3684104⟩,
  ⟨3392572,3684044⟩,
  ⟨3392507,3683984⟩,
  ⟨3392441,3683924⟩,
  ⟨3392376,3683864⟩,
  ⟨3392311,3683804⟩,
  ⟨3392246,3683744⟩,
  ⟨3392180,3683684⟩,
  ⟨3392115,3683624⟩,
  ⟨3392050,3683564⟩,
  ⟨3391985,3683505⟩
]

theorem screenA114500Block08480_08512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08480 screenA114500Boundary08512 screenA114500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8480 screenA114500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08512_08544 : List CellEndpoint := [
  ⟨3391920,3683445⟩,
  ⟨3391854,3683385⟩,
  ⟨3391789,3683325⟩,
  ⟨3391724,3683265⟩,
  ⟨3391659,3683205⟩,
  ⟨3391594,3683145⟩,
  ⟨3391529,3683086⟩,
  ⟨3391464,3683026⟩,
  ⟨3391398,3682966⟩,
  ⟨3391333,3682906⟩,
  ⟨3391268,3682846⟩,
  ⟨3391203,3682786⟩,
  ⟨3391138,3682727⟩,
  ⟨3391073,3682667⟩,
  ⟨3391008,3682607⟩,
  ⟨3390943,3682547⟩,
  ⟨3390878,3682488⟩,
  ⟨3390813,3682428⟩,
  ⟨3390747,3682368⟩,
  ⟨3390682,3682308⟩,
  ⟨3390617,3682249⟩,
  ⟨3390552,3682189⟩,
  ⟨3390487,3682129⟩,
  ⟨3390422,3682069⟩,
  ⟨3390357,3682010⟩,
  ⟨3390292,3681950⟩,
  ⟨3390227,3681890⟩,
  ⟨3390162,3681830⟩,
  ⟨3390097,3681771⟩,
  ⟨3390032,3681711⟩,
  ⟨3389967,3681651⟩,
  ⟨3389902,3681592⟩
]

theorem screenA114500Block08512_08544 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08512 screenA114500Boundary08544 screenA114500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8512 screenA114500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08544_08576 : List CellEndpoint := [
  ⟨3389837,3681532⟩,
  ⟨3389772,3681472⟩,
  ⟨3389707,3681413⟩,
  ⟨3389642,3681353⟩,
  ⟨3389577,3681293⟩,
  ⟨3389512,3681234⟩,
  ⟨3389447,3681174⟩,
  ⟨3389382,3681115⟩,
  ⟨3389317,3681055⟩,
  ⟨3389252,3680995⟩,
  ⟨3389188,3680936⟩,
  ⟨3389123,3680876⟩,
  ⟨3389058,3680816⟩,
  ⟨3388993,3680757⟩,
  ⟨3388928,3680697⟩,
  ⟨3388863,3680638⟩,
  ⟨3388798,3680578⟩,
  ⟨3388733,3680519⟩,
  ⟨3388668,3680459⟩,
  ⟨3388604,3680399⟩,
  ⟨3388539,3680340⟩,
  ⟨3388474,3680280⟩,
  ⟨3388409,3680221⟩,
  ⟨3388344,3680161⟩,
  ⟨3388279,3680102⟩,
  ⟨3388214,3680042⟩,
  ⟨3388150,3679983⟩,
  ⟨3388085,3679923⟩,
  ⟨3388020,3679864⟩,
  ⟨3387955,3679804⟩,
  ⟨3387890,3679745⟩,
  ⟨3387826,3679685⟩
]

theorem screenA114500Block08544_08576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08544 screenA114500Boundary08576 screenA114500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8544 screenA114500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08576_08608 : List CellEndpoint := [
  ⟨3387761,3679626⟩,
  ⟨3387696,3679566⟩,
  ⟨3387631,3679507⟩,
  ⟨3387566,3679447⟩,
  ⟨3387502,3679388⟩,
  ⟨3387437,3679328⟩,
  ⟨3387372,3679269⟩,
  ⟨3387307,3679210⟩,
  ⟨3387243,3679150⟩,
  ⟨3387178,3679091⟩,
  ⟨3387113,3679031⟩,
  ⟨3387048,3678972⟩,
  ⟨3386984,3678913⟩,
  ⟨3386919,3678853⟩,
  ⟨3386854,3678794⟩,
  ⟨3386790,3678734⟩,
  ⟨3386725,3678675⟩,
  ⟨3386660,3678616⟩,
  ⟨3386596,3678556⟩,
  ⟨3386531,3678497⟩,
  ⟨3386466,3678437⟩,
  ⟨3386402,3678378⟩,
  ⟨3386337,3678319⟩,
  ⟨3386272,3678259⟩,
  ⟨3386208,3678200⟩,
  ⟨3386143,3678141⟩,
  ⟨3386078,3678081⟩,
  ⟨3386014,3678022⟩,
  ⟨3385949,3677963⟩,
  ⟨3385884,3677904⟩,
  ⟨3385820,3677844⟩,
  ⟨3385755,3677785⟩
]

theorem screenA114500Block08576_08608 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08576 screenA114500Boundary08608 screenA114500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8576 screenA114500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08608_08640 : List CellEndpoint := [
  ⟨3385691,3677726⟩,
  ⟨3385626,3677666⟩,
  ⟨3385562,3677607⟩,
  ⟨3385497,3677548⟩,
  ⟨3385432,3677489⟩,
  ⟨3385368,3677429⟩,
  ⟨3385303,3677370⟩,
  ⟨3385239,3677311⟩,
  ⟨3385174,3677252⟩,
  ⟨3385110,3677192⟩,
  ⟨3385045,3677133⟩,
  ⟨3384981,3677074⟩,
  ⟨3384916,3677015⟩,
  ⟨3384852,3676956⟩,
  ⟨3384787,3676896⟩,
  ⟨3384722,3676837⟩,
  ⟨3384658,3676778⟩,
  ⟨3384594,3676719⟩,
  ⟨3384529,3676660⟩,
  ⟨3384465,3676600⟩,
  ⟨3384400,3676541⟩,
  ⟨3384336,3676482⟩,
  ⟨3384271,3676423⟩,
  ⟨3384207,3676364⟩,
  ⟨3384142,3676305⟩,
  ⟨3384078,3676246⟩,
  ⟨3384013,3676186⟩,
  ⟨3383949,3676127⟩,
  ⟨3383885,3676068⟩,
  ⟨3383820,3676009⟩,
  ⟨3383756,3675950⟩,
  ⟨3383691,3675891⟩
]

theorem screenA114500Block08608_08640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08608 screenA114500Boundary08640 screenA114500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8608 screenA114500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08640_08672 : List CellEndpoint := [
  ⟨3383627,3675832⟩,
  ⟨3383563,3675773⟩,
  ⟨3383498,3675714⟩,
  ⟨3383434,3675655⟩,
  ⟨3383369,3675595⟩,
  ⟨3383305,3675536⟩,
  ⟨3383241,3675477⟩,
  ⟨3383176,3675418⟩,
  ⟨3383112,3675359⟩,
  ⟨3383048,3675300⟩,
  ⟨3382983,3675241⟩,
  ⟨3382919,3675182⟩,
  ⟨3382855,3675123⟩,
  ⟨3382790,3675064⟩,
  ⟨3382726,3675005⟩,
  ⟨3382662,3674946⟩,
  ⟨3382597,3674887⟩,
  ⟨3382533,3674828⟩,
  ⟨3382469,3674769⟩,
  ⟨3382404,3674710⟩,
  ⟨3382340,3674651⟩,
  ⟨3382276,3674592⟩,
  ⟨3382212,3674533⟩,
  ⟨3382147,3674474⟩,
  ⟨3382083,3674415⟩,
  ⟨3382019,3674356⟩,
  ⟨3381955,3674298⟩,
  ⟨3381890,3674239⟩,
  ⟨3381826,3674180⟩,
  ⟨3381762,3674121⟩,
  ⟨3381698,3674062⟩,
  ⟨3381633,3674003⟩
]

theorem screenA114500Block08640_08672 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08640 screenA114500Boundary08672 screenA114500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8640 screenA114500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08672_08704 : List CellEndpoint := [
  ⟨3381569,3673944⟩,
  ⟨3381505,3673885⟩,
  ⟨3381441,3673826⟩,
  ⟨3381377,3673767⟩,
  ⟨3381312,3673708⟩,
  ⟨3381248,3673650⟩,
  ⟨3381184,3673591⟩,
  ⟨3381120,3673532⟩,
  ⟨3381056,3673473⟩,
  ⟨3380992,3673414⟩,
  ⟨3380927,3673355⟩,
  ⟨3380863,3673297⟩,
  ⟨3380799,3673238⟩,
  ⟨3380735,3673179⟩,
  ⟨3380671,3673120⟩,
  ⟨3380607,3673061⟩,
  ⟨3380543,3673002⟩,
  ⟨3380478,3672944⟩,
  ⟨3380414,3672885⟩,
  ⟨3380350,3672826⟩,
  ⟨3380286,3672767⟩,
  ⟨3380222,3672709⟩,
  ⟨3380158,3672650⟩,
  ⟨3380094,3672591⟩,
  ⟨3380030,3672532⟩,
  ⟨3379966,3672473⟩,
  ⟨3379902,3672415⟩,
  ⟨3379838,3672356⟩,
  ⟨3379774,3672297⟩,
  ⟨3379710,3672239⟩,
  ⟨3379646,3672180⟩,
  ⟨3379581,3672121⟩
]

theorem screenA114500Block08672_08704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08672 screenA114500Boundary08704 screenA114500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 8672 screenA114500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows08192_08256 : List CellEndpoint := screenA114500Rows08192_08224++screenA114500Rows08224_08256
theorem screenA114500Block08192_08256 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary08256 screenA114500Rows08192_08256 :=
  screenA114500Block08192_08224.append screenA114500Block08224_08256

def screenA114500Rows08256_08320 : List CellEndpoint := screenA114500Rows08256_08288++screenA114500Rows08288_08320
theorem screenA114500Block08256_08320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08256 screenA114500Boundary08320 screenA114500Rows08256_08320 :=
  screenA114500Block08256_08288.append screenA114500Block08288_08320

def screenA114500Rows08192_08320 : List CellEndpoint := screenA114500Rows08192_08256++screenA114500Rows08256_08320
theorem screenA114500Block08192_08320 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary08320 screenA114500Rows08192_08320 :=
  screenA114500Block08192_08256.append screenA114500Block08256_08320

def screenA114500Rows08320_08384 : List CellEndpoint := screenA114500Rows08320_08352++screenA114500Rows08352_08384
theorem screenA114500Block08320_08384 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08320 screenA114500Boundary08384 screenA114500Rows08320_08384 :=
  screenA114500Block08320_08352.append screenA114500Block08352_08384

def screenA114500Rows08384_08448 : List CellEndpoint := screenA114500Rows08384_08416++screenA114500Rows08416_08448
theorem screenA114500Block08384_08448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08384 screenA114500Boundary08448 screenA114500Rows08384_08448 :=
  screenA114500Block08384_08416.append screenA114500Block08416_08448

def screenA114500Rows08320_08448 : List CellEndpoint := screenA114500Rows08320_08384++screenA114500Rows08384_08448
theorem screenA114500Block08320_08448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08320 screenA114500Boundary08448 screenA114500Rows08320_08448 :=
  screenA114500Block08320_08384.append screenA114500Block08384_08448

def screenA114500Rows08192_08448 : List CellEndpoint := screenA114500Rows08192_08320++screenA114500Rows08320_08448
theorem screenA114500Block08192_08448 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary08448 screenA114500Rows08192_08448 :=
  screenA114500Block08192_08320.append screenA114500Block08320_08448

def screenA114500Rows08448_08512 : List CellEndpoint := screenA114500Rows08448_08480++screenA114500Rows08480_08512
theorem screenA114500Block08448_08512 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08448 screenA114500Boundary08512 screenA114500Rows08448_08512 :=
  screenA114500Block08448_08480.append screenA114500Block08480_08512

def screenA114500Rows08512_08576 : List CellEndpoint := screenA114500Rows08512_08544++screenA114500Rows08544_08576
theorem screenA114500Block08512_08576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08512 screenA114500Boundary08576 screenA114500Rows08512_08576 :=
  screenA114500Block08512_08544.append screenA114500Block08544_08576

def screenA114500Rows08448_08576 : List CellEndpoint := screenA114500Rows08448_08512++screenA114500Rows08512_08576
theorem screenA114500Block08448_08576 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08448 screenA114500Boundary08576 screenA114500Rows08448_08576 :=
  screenA114500Block08448_08512.append screenA114500Block08512_08576

def screenA114500Rows08576_08640 : List CellEndpoint := screenA114500Rows08576_08608++screenA114500Rows08608_08640
theorem screenA114500Block08576_08640 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08576 screenA114500Boundary08640 screenA114500Rows08576_08640 :=
  screenA114500Block08576_08608.append screenA114500Block08608_08640

def screenA114500Rows08640_08704 : List CellEndpoint := screenA114500Rows08640_08672++screenA114500Rows08672_08704
theorem screenA114500Block08640_08704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08640 screenA114500Boundary08704 screenA114500Rows08640_08704 :=
  screenA114500Block08640_08672.append screenA114500Block08672_08704

def screenA114500Rows08576_08704 : List CellEndpoint := screenA114500Rows08576_08640++screenA114500Rows08640_08704
theorem screenA114500Block08576_08704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08576 screenA114500Boundary08704 screenA114500Rows08576_08704 :=
  screenA114500Block08576_08640.append screenA114500Block08640_08704

def screenA114500Rows08448_08704 : List CellEndpoint := screenA114500Rows08448_08576++screenA114500Rows08576_08704
theorem screenA114500Block08448_08704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08448 screenA114500Boundary08704 screenA114500Rows08448_08704 :=
  screenA114500Block08448_08576.append screenA114500Block08576_08704

def screenA114500Rows08192_08704 : List CellEndpoint := screenA114500Rows08192_08448++screenA114500Rows08448_08704
theorem screenA114500Block08192_08704 : GridCertificateBlock screenA114500Parameters screenA114500Boundary08192 screenA114500Boundary08704 screenA114500Rows08192_08704 :=
  screenA114500Block08192_08448.append screenA114500Block08448_08704

end V8.RealModel.ScreenGrid
