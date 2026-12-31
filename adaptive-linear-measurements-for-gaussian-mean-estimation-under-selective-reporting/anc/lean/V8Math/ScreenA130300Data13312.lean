import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows13312_13344 : List CellEndpoint := [
  ⟨3172258,3487185⟩,
  ⟨3172212,3487145⟩,
  ⟨3172166,3487104⟩,
  ⟨3172121,3487064⟩,
  ⟨3172075,3487024⟩,
  ⟨3172029,3486984⟩,
  ⟨3171983,3486944⟩,
  ⟨3171938,3486904⟩,
  ⟨3171892,3486863⟩,
  ⟨3171846,3486823⟩,
  ⟨3171800,3486783⟩,
  ⟨3171754,3486743⟩,
  ⟨3171709,3486703⟩,
  ⟨3171663,3486663⟩,
  ⟨3171617,3486622⟩,
  ⟨3171571,3486582⟩,
  ⟨3171526,3486542⟩,
  ⟨3171480,3486502⟩,
  ⟨3171434,3486462⟩,
  ⟨3171388,3486422⟩,
  ⟨3171343,3486382⟩,
  ⟨3171297,3486342⟩,
  ⟨3171251,3486301⟩,
  ⟨3171205,3486261⟩,
  ⟨3171160,3486221⟩,
  ⟨3171114,3486181⟩,
  ⟨3171068,3486141⟩,
  ⟨3171022,3486101⟩,
  ⟨3170977,3486061⟩,
  ⟨3170931,3486021⟩,
  ⟨3170885,3485981⟩,
  ⟨3170840,3485940⟩
]

theorem screenA130300Block13312_13344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary13344 screenA130300Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13312 screenA130300Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13344_13376 : List CellEndpoint := [
  ⟨3170794,3485900⟩,
  ⟨3170748,3485860⟩,
  ⟨3170702,3485820⟩,
  ⟨3170657,3485780⟩,
  ⟨3170611,3485740⟩,
  ⟨3170565,3485700⟩,
  ⟨3170520,3485660⟩,
  ⟨3170474,3485620⟩,
  ⟨3170428,3485580⟩,
  ⟨3170382,3485540⟩,
  ⟨3170337,3485500⟩,
  ⟨3170291,3485459⟩,
  ⟨3170245,3485419⟩,
  ⟨3170200,3485379⟩,
  ⟨3170154,3485339⟩,
  ⟨3170108,3485299⟩,
  ⟨3170063,3485259⟩,
  ⟨3170017,3485219⟩,
  ⟨3169971,3485179⟩,
  ⟨3169926,3485139⟩,
  ⟨3169880,3485099⟩,
  ⟨3169834,3485059⟩,
  ⟨3169789,3485019⟩,
  ⟨3169743,3484979⟩,
  ⟨3169697,3484939⟩,
  ⟨3169652,3484899⟩,
  ⟨3169606,3484859⟩,
  ⟨3169560,3484819⟩,
  ⟨3169515,3484779⟩,
  ⟨3169469,3484739⟩,
  ⟨3169423,3484699⟩,
  ⟨3169378,3484659⟩
]

theorem screenA130300Block13344_13376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13344 screenA130300Boundary13376 screenA130300Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13344 screenA130300Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13376_13408 : List CellEndpoint := [
  ⟨3169332,3484619⟩,
  ⟨3169286,3484579⟩,
  ⟨3169241,3484539⟩,
  ⟨3169195,3484499⟩,
  ⟨3169150,3484459⟩,
  ⟨3169104,3484419⟩,
  ⟨3169058,3484379⟩,
  ⟨3169013,3484339⟩,
  ⟨3168967,3484299⟩,
  ⟨3168921,3484259⟩,
  ⟨3168876,3484219⟩,
  ⟨3168830,3484179⟩,
  ⟨3168785,3484139⟩,
  ⟨3168739,3484099⟩,
  ⟨3168693,3484059⟩,
  ⟨3168648,3484019⟩,
  ⟨3168602,3483979⟩,
  ⟨3168557,3483939⟩,
  ⟨3168511,3483899⟩,
  ⟨3168465,3483859⟩,
  ⟨3168420,3483819⟩,
  ⟨3168374,3483779⟩,
  ⟨3168329,3483739⟩,
  ⟨3168283,3483699⟩,
  ⟨3168238,3483659⟩,
  ⟨3168192,3483619⟩,
  ⟨3168146,3483579⟩,
  ⟨3168101,3483539⟩,
  ⟨3168055,3483499⟩,
  ⟨3168010,3483459⟩,
  ⟨3167964,3483419⟩,
  ⟨3167919,3483379⟩
]

theorem screenA130300Block13376_13408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13376 screenA130300Boundary13408 screenA130300Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13376 screenA130300Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13408_13440 : List CellEndpoint := [
  ⟨3167873,3483340⟩,
  ⟨3167827,3483300⟩,
  ⟨3167782,3483260⟩,
  ⟨3167736,3483220⟩,
  ⟨3167691,3483180⟩,
  ⟨3167645,3483140⟩,
  ⟨3167600,3483100⟩,
  ⟨3167554,3483060⟩,
  ⟨3167509,3483020⟩,
  ⟨3167463,3482980⟩,
  ⟨3167417,3482940⟩,
  ⟨3167372,3482900⟩,
  ⟨3167326,3482861⟩,
  ⟨3167281,3482821⟩,
  ⟨3167235,3482781⟩,
  ⟨3167190,3482741⟩,
  ⟨3167144,3482701⟩,
  ⟨3167099,3482661⟩,
  ⟨3167053,3482621⟩,
  ⟨3167008,3482581⟩,
  ⟨3166962,3482541⟩,
  ⟨3166917,3482502⟩,
  ⟨3166871,3482462⟩,
  ⟨3166826,3482422⟩,
  ⟨3166780,3482382⟩,
  ⟨3166735,3482342⟩,
  ⟨3166689,3482302⟩,
  ⟨3166644,3482262⟩,
  ⟨3166598,3482223⟩,
  ⟨3166553,3482183⟩,
  ⟨3166507,3482143⟩,
  ⟨3166462,3482103⟩
]

theorem screenA130300Block13408_13440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13408 screenA130300Boundary13440 screenA130300Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13408 screenA130300Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13440_13472 : List CellEndpoint := [
  ⟨3166416,3482063⟩,
  ⟨3166371,3482023⟩,
  ⟨3166325,3481983⟩,
  ⟨3166280,3481944⟩,
  ⟨3166234,3481904⟩,
  ⟨3166189,3481864⟩,
  ⟨3166143,3481824⟩,
  ⟨3166098,3481784⟩,
  ⟨3166052,3481744⟩,
  ⟨3166007,3481705⟩,
  ⟨3165962,3481665⟩,
  ⟨3165916,3481625⟩,
  ⟨3165871,3481585⟩,
  ⟨3165825,3481545⟩,
  ⟨3165780,3481505⟩,
  ⟨3165734,3481466⟩,
  ⟨3165689,3481426⟩,
  ⟨3165643,3481386⟩,
  ⟨3165598,3481346⟩,
  ⟨3165553,3481306⟩,
  ⟨3165507,3481267⟩,
  ⟨3165462,3481227⟩,
  ⟨3165416,3481187⟩,
  ⟨3165371,3481147⟩,
  ⟨3165325,3481108⟩,
  ⟨3165280,3481068⟩,
  ⟨3165235,3481028⟩,
  ⟨3165189,3480988⟩,
  ⟨3165144,3480948⟩,
  ⟨3165098,3480909⟩,
  ⟨3165053,3480869⟩,
  ⟨3165007,3480829⟩
]

theorem screenA130300Block13440_13472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13440 screenA130300Boundary13472 screenA130300Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13440 screenA130300Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13472_13504 : List CellEndpoint := [
  ⟨3164962,3480789⟩,
  ⟨3164917,3480750⟩,
  ⟨3164871,3480710⟩,
  ⟨3164826,3480670⟩,
  ⟨3164780,3480630⟩,
  ⟨3164735,3480591⟩,
  ⟨3164690,3480551⟩,
  ⟨3164644,3480511⟩,
  ⟨3164599,3480471⟩,
  ⟨3164554,3480432⟩,
  ⟨3164508,3480392⟩,
  ⟨3164463,3480352⟩,
  ⟨3164417,3480312⟩,
  ⟨3164372,3480273⟩,
  ⟨3164327,3480233⟩,
  ⟨3164281,3480193⟩,
  ⟨3164236,3480153⟩,
  ⟨3164191,3480114⟩,
  ⟨3164145,3480074⟩,
  ⟨3164100,3480034⟩,
  ⟨3164054,3479994⟩,
  ⟨3164009,3479955⟩,
  ⟨3163964,3479915⟩,
  ⟨3163918,3479875⟩,
  ⟨3163873,3479836⟩,
  ⟨3163828,3479796⟩,
  ⟨3163782,3479756⟩,
  ⟨3163737,3479717⟩,
  ⟨3163692,3479677⟩,
  ⟨3163646,3479637⟩,
  ⟨3163601,3479597⟩,
  ⟨3163556,3479558⟩
]

theorem screenA130300Block13472_13504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13472 screenA130300Boundary13504 screenA130300Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13472 screenA130300Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13504_13536 : List CellEndpoint := [
  ⟨3163510,3479518⟩,
  ⟨3163465,3479478⟩,
  ⟨3163420,3479439⟩,
  ⟨3163375,3479399⟩,
  ⟨3163329,3479359⟩,
  ⟨3163284,3479320⟩,
  ⟨3163239,3479280⟩,
  ⟨3163193,3479240⟩,
  ⟨3163148,3479201⟩,
  ⟨3163103,3479161⟩,
  ⟨3163057,3479121⟩,
  ⟨3163012,3479082⟩,
  ⟨3162967,3479042⟩,
  ⟨3162921,3479002⟩,
  ⟨3162876,3478963⟩,
  ⟨3162831,3478923⟩,
  ⟨3162786,3478883⟩,
  ⟨3162740,3478844⟩,
  ⟨3162695,3478804⟩,
  ⟨3162650,3478765⟩,
  ⟨3162605,3478725⟩,
  ⟨3162559,3478685⟩,
  ⟨3162514,3478646⟩,
  ⟨3162469,3478606⟩,
  ⟨3162423,3478566⟩,
  ⟨3162378,3478527⟩,
  ⟨3162333,3478487⟩,
  ⟨3162288,3478448⟩,
  ⟨3162242,3478408⟩,
  ⟨3162197,3478368⟩,
  ⟨3162152,3478329⟩,
  ⟨3162107,3478289⟩
]

theorem screenA130300Block13504_13536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13504 screenA130300Boundary13536 screenA130300Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13504 screenA130300Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13536_13568 : List CellEndpoint := [
  ⟨3162061,3478250⟩,
  ⟨3162016,3478210⟩,
  ⟨3161971,3478170⟩,
  ⟨3161926,3478131⟩,
  ⟨3161881,3478091⟩,
  ⟨3161835,3478052⟩,
  ⟨3161790,3478012⟩,
  ⟨3161745,3477972⟩,
  ⟨3161700,3477933⟩,
  ⟨3161654,3477893⟩,
  ⟨3161609,3477854⟩,
  ⟨3161564,3477814⟩,
  ⟨3161519,3477774⟩,
  ⟨3161474,3477735⟩,
  ⟨3161428,3477695⟩,
  ⟨3161383,3477656⟩,
  ⟨3161338,3477616⟩,
  ⟨3161293,3477577⟩,
  ⟨3161248,3477537⟩,
  ⟨3161202,3477498⟩,
  ⟨3161157,3477458⟩,
  ⟨3161112,3477418⟩,
  ⟨3161067,3477379⟩,
  ⟨3161022,3477339⟩,
  ⟨3160976,3477300⟩,
  ⟨3160931,3477260⟩,
  ⟨3160886,3477221⟩,
  ⟨3160841,3477181⟩,
  ⟨3160796,3477142⟩,
  ⟨3160750,3477102⟩,
  ⟨3160705,3477063⟩,
  ⟨3160660,3477023⟩
]

theorem screenA130300Block13536_13568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13536 screenA130300Boundary13568 screenA130300Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13536 screenA130300Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13568_13600 : List CellEndpoint := [
  ⟨3160615,3476984⟩,
  ⟨3160570,3476944⟩,
  ⟨3160525,3476904⟩,
  ⟨3160479,3476865⟩,
  ⟨3160434,3476825⟩,
  ⟨3160389,3476786⟩,
  ⟨3160344,3476746⟩,
  ⟨3160299,3476707⟩,
  ⟨3160254,3476667⟩,
  ⟨3160208,3476628⟩,
  ⟨3160163,3476588⟩,
  ⟨3160118,3476549⟩,
  ⟨3160073,3476509⟩,
  ⟨3160028,3476470⟩,
  ⟨3159983,3476430⟩,
  ⟨3159938,3476391⟩,
  ⟨3159892,3476351⟩,
  ⟨3159847,3476312⟩,
  ⟨3159802,3476273⟩,
  ⟨3159757,3476233⟩,
  ⟨3159712,3476194⟩,
  ⟨3159667,3476154⟩,
  ⟨3159622,3476115⟩,
  ⟨3159577,3476075⟩,
  ⟨3159532,3476036⟩,
  ⟨3159486,3475996⟩,
  ⟨3159441,3475957⟩,
  ⟨3159396,3475917⟩,
  ⟨3159351,3475878⟩,
  ⟨3159306,3475838⟩,
  ⟨3159261,3475799⟩,
  ⟨3159216,3475760⟩
]

theorem screenA130300Block13568_13600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13568 screenA130300Boundary13600 screenA130300Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13568 screenA130300Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13600_13632 : List CellEndpoint := [
  ⟨3159171,3475720⟩,
  ⟨3159126,3475681⟩,
  ⟨3159081,3475641⟩,
  ⟨3159035,3475602⟩,
  ⟨3158990,3475562⟩,
  ⟨3158945,3475523⟩,
  ⟨3158900,3475483⟩,
  ⟨3158855,3475444⟩,
  ⟨3158810,3475405⟩,
  ⟨3158765,3475365⟩,
  ⟨3158720,3475326⟩,
  ⟨3158675,3475286⟩,
  ⟨3158630,3475247⟩,
  ⟨3158585,3475208⟩,
  ⟨3158540,3475168⟩,
  ⟨3158495,3475129⟩,
  ⟨3158450,3475089⟩,
  ⟨3158404,3475050⟩,
  ⟨3158359,3475011⟩,
  ⟨3158314,3474971⟩,
  ⟨3158269,3474932⟩,
  ⟨3158224,3474892⟩,
  ⟨3158179,3474853⟩,
  ⟨3158134,3474814⟩,
  ⟨3158089,3474774⟩,
  ⟨3158044,3474735⟩,
  ⟨3157999,3474695⟩,
  ⟨3157954,3474656⟩,
  ⟨3157909,3474617⟩,
  ⟨3157864,3474577⟩,
  ⟨3157819,3474538⟩,
  ⟨3157774,3474499⟩
]

theorem screenA130300Block13600_13632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13600 screenA130300Boundary13632 screenA130300Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13600 screenA130300Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13632_13664 : List CellEndpoint := [
  ⟨3157729,3474459⟩,
  ⟨3157684,3474420⟩,
  ⟨3157639,3474381⟩,
  ⟨3157594,3474341⟩,
  ⟨3157549,3474302⟩,
  ⟨3157504,3474262⟩,
  ⟨3157459,3474223⟩,
  ⟨3157414,3474184⟩,
  ⟨3157369,3474144⟩,
  ⟨3157324,3474105⟩,
  ⟨3157279,3474066⟩,
  ⟨3157234,3474026⟩,
  ⟨3157189,3473987⟩,
  ⟨3157144,3473948⟩,
  ⟨3157099,3473908⟩,
  ⟨3157054,3473869⟩,
  ⟨3157009,3473830⟩,
  ⟨3156964,3473790⟩,
  ⟨3156919,3473751⟩,
  ⟨3156874,3473712⟩,
  ⟨3156829,3473672⟩,
  ⟨3156784,3473633⟩,
  ⟨3156739,3473594⟩,
  ⟨3156694,3473555⟩,
  ⟨3156649,3473515⟩,
  ⟨3156605,3473476⟩,
  ⟨3156560,3473437⟩,
  ⟨3156515,3473397⟩,
  ⟨3156470,3473358⟩,
  ⟨3156425,3473319⟩,
  ⟨3156380,3473279⟩,
  ⟨3156335,3473240⟩
]

theorem screenA130300Block13632_13664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13632 screenA130300Boundary13664 screenA130300Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13632 screenA130300Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13664_13696 : List CellEndpoint := [
  ⟨3156290,3473201⟩,
  ⟨3156245,3473162⟩,
  ⟨3156200,3473122⟩,
  ⟨3156155,3473083⟩,
  ⟨3156110,3473044⟩,
  ⟨3156065,3473005⟩,
  ⟨3156020,3472965⟩,
  ⟨3155975,3472926⟩,
  ⟨3155931,3472887⟩,
  ⟨3155886,3472847⟩,
  ⟨3155841,3472808⟩,
  ⟨3155796,3472769⟩,
  ⟨3155751,3472730⟩,
  ⟨3155706,3472690⟩,
  ⟨3155661,3472651⟩,
  ⟨3155616,3472612⟩,
  ⟨3155571,3472573⟩,
  ⟨3155526,3472533⟩,
  ⟨3155481,3472494⟩,
  ⟨3155437,3472455⟩,
  ⟨3155392,3472416⟩,
  ⟨3155347,3472377⟩,
  ⟨3155302,3472337⟩,
  ⟨3155257,3472298⟩,
  ⟨3155212,3472259⟩,
  ⟨3155167,3472220⟩,
  ⟨3155122,3472180⟩,
  ⟨3155078,3472141⟩,
  ⟨3155033,3472102⟩,
  ⟨3154988,3472063⟩,
  ⟨3154943,3472024⟩,
  ⟨3154898,3471984⟩
]

theorem screenA130300Block13664_13696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13664 screenA130300Boundary13696 screenA130300Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13664 screenA130300Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13696_13728 : List CellEndpoint := [
  ⟨3154853,3471945⟩,
  ⟨3154808,3471906⟩,
  ⟨3154763,3471867⟩,
  ⟨3154719,3471828⟩,
  ⟨3154674,3471788⟩,
  ⟨3154629,3471749⟩,
  ⟨3154584,3471710⟩,
  ⟨3154539,3471671⟩,
  ⟨3154494,3471632⟩,
  ⟨3154450,3471592⟩,
  ⟨3154405,3471553⟩,
  ⟨3154360,3471514⟩,
  ⟨3154315,3471475⟩,
  ⟨3154270,3471436⟩,
  ⟨3154225,3471397⟩,
  ⟨3154181,3471357⟩,
  ⟨3154136,3471318⟩,
  ⟨3154091,3471279⟩,
  ⟨3154046,3471240⟩,
  ⟨3154001,3471201⟩,
  ⟨3153956,3471162⟩,
  ⟨3153912,3471122⟩,
  ⟨3153867,3471083⟩,
  ⟨3153822,3471044⟩,
  ⟨3153777,3471005⟩,
  ⟨3153732,3470966⟩,
  ⟨3153688,3470927⟩,
  ⟨3153643,3470888⟩,
  ⟨3153598,3470848⟩,
  ⟨3153553,3470809⟩,
  ⟨3153508,3470770⟩,
  ⟨3153464,3470731⟩
]

theorem screenA130300Block13696_13728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13696 screenA130300Boundary13728 screenA130300Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13696 screenA130300Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13728_13760 : List CellEndpoint := [
  ⟨3153419,3470692⟩,
  ⟨3153374,3470653⟩,
  ⟨3153329,3470614⟩,
  ⟨3153285,3470575⟩,
  ⟨3153240,3470535⟩,
  ⟨3153195,3470496⟩,
  ⟨3153150,3470457⟩,
  ⟨3153105,3470418⟩,
  ⟨3153061,3470379⟩,
  ⟨3153016,3470340⟩,
  ⟨3152971,3470301⟩,
  ⟨3152926,3470262⟩,
  ⟨3152882,3470223⟩,
  ⟨3152837,3470184⟩,
  ⟨3152792,3470144⟩,
  ⟨3152747,3470105⟩,
  ⟨3152703,3470066⟩,
  ⟨3152658,3470027⟩,
  ⟨3152613,3469988⟩,
  ⟨3152568,3469949⟩,
  ⟨3152524,3469910⟩,
  ⟨3152479,3469871⟩,
  ⟨3152434,3469832⟩,
  ⟨3152390,3469793⟩,
  ⟨3152345,3469754⟩,
  ⟨3152300,3469715⟩,
  ⟨3152255,3469676⟩,
  ⟨3152211,3469636⟩,
  ⟨3152166,3469597⟩,
  ⟨3152121,3469558⟩,
  ⟨3152076,3469519⟩,
  ⟨3152032,3469480⟩
]

theorem screenA130300Block13728_13760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13728 screenA130300Boundary13760 screenA130300Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13728 screenA130300Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13760_13792 : List CellEndpoint := [
  ⟨3151987,3469441⟩,
  ⟨3151942,3469402⟩,
  ⟨3151898,3469363⟩,
  ⟨3151853,3469324⟩,
  ⟨3151808,3469285⟩,
  ⟨3151764,3469246⟩,
  ⟨3151719,3469207⟩,
  ⟨3151674,3469168⟩,
  ⟨3151629,3469129⟩,
  ⟨3151585,3469090⟩,
  ⟨3151540,3469051⟩,
  ⟨3151495,3469012⟩,
  ⟨3151451,3468973⟩,
  ⟨3151406,3468934⟩,
  ⟨3151361,3468895⟩,
  ⟨3151317,3468856⟩,
  ⟨3151272,3468817⟩,
  ⟨3151227,3468778⟩,
  ⟨3151183,3468739⟩,
  ⟨3151138,3468700⟩,
  ⟨3151093,3468661⟩,
  ⟨3151049,3468622⟩,
  ⟨3151004,3468583⟩,
  ⟨3150959,3468544⟩,
  ⟨3150915,3468505⟩,
  ⟨3150870,3468466⟩,
  ⟨3150825,3468427⟩,
  ⟨3150781,3468388⟩,
  ⟨3150736,3468349⟩,
  ⟨3150692,3468310⟩,
  ⟨3150647,3468271⟩,
  ⟨3150602,3468232⟩
]

theorem screenA130300Block13760_13792 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13760 screenA130300Boundary13792 screenA130300Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13760 screenA130300Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13792_13824 : List CellEndpoint := [
  ⟨3150558,3468193⟩,
  ⟨3150513,3468154⟩,
  ⟨3150468,3468115⟩,
  ⟨3150424,3468076⟩,
  ⟨3150379,3468037⟩,
  ⟨3150335,3467998⟩,
  ⟨3150290,3467959⟩,
  ⟨3150245,3467920⟩,
  ⟨3150201,3467881⟩,
  ⟨3150156,3467842⟩,
  ⟨3150111,3467804⟩,
  ⟨3150067,3467765⟩,
  ⟨3150022,3467726⟩,
  ⟨3149978,3467687⟩,
  ⟨3149933,3467648⟩,
  ⟨3149888,3467609⟩,
  ⟨3149844,3467570⟩,
  ⟨3149799,3467531⟩,
  ⟨3149755,3467492⟩,
  ⟨3149710,3467453⟩,
  ⟨3149665,3467414⟩,
  ⟨3149621,3467375⟩,
  ⟨3149576,3467336⟩,
  ⟨3149532,3467297⟩,
  ⟨3149487,3467259⟩,
  ⟨3149442,3467220⟩,
  ⟨3149398,3467181⟩,
  ⟨3149353,3467142⟩,
  ⟨3149309,3467103⟩,
  ⟨3149264,3467064⟩,
  ⟨3149220,3467025⟩,
  ⟨3149175,3466986⟩
]

theorem screenA130300Block13792_13824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13792 screenA130300Boundary13824 screenA130300Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 13792 screenA130300Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows13312_13376 : List CellEndpoint := screenA130300Rows13312_13344++screenA130300Rows13344_13376
theorem screenA130300Block13312_13376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary13376 screenA130300Rows13312_13376 :=
  screenA130300Block13312_13344.append screenA130300Block13344_13376

def screenA130300Rows13376_13440 : List CellEndpoint := screenA130300Rows13376_13408++screenA130300Rows13408_13440
theorem screenA130300Block13376_13440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13376 screenA130300Boundary13440 screenA130300Rows13376_13440 :=
  screenA130300Block13376_13408.append screenA130300Block13408_13440

def screenA130300Rows13312_13440 : List CellEndpoint := screenA130300Rows13312_13376++screenA130300Rows13376_13440
theorem screenA130300Block13312_13440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary13440 screenA130300Rows13312_13440 :=
  screenA130300Block13312_13376.append screenA130300Block13376_13440

def screenA130300Rows13440_13504 : List CellEndpoint := screenA130300Rows13440_13472++screenA130300Rows13472_13504
theorem screenA130300Block13440_13504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13440 screenA130300Boundary13504 screenA130300Rows13440_13504 :=
  screenA130300Block13440_13472.append screenA130300Block13472_13504

def screenA130300Rows13504_13568 : List CellEndpoint := screenA130300Rows13504_13536++screenA130300Rows13536_13568
theorem screenA130300Block13504_13568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13504 screenA130300Boundary13568 screenA130300Rows13504_13568 :=
  screenA130300Block13504_13536.append screenA130300Block13536_13568

def screenA130300Rows13440_13568 : List CellEndpoint := screenA130300Rows13440_13504++screenA130300Rows13504_13568
theorem screenA130300Block13440_13568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13440 screenA130300Boundary13568 screenA130300Rows13440_13568 :=
  screenA130300Block13440_13504.append screenA130300Block13504_13568

def screenA130300Rows13312_13568 : List CellEndpoint := screenA130300Rows13312_13440++screenA130300Rows13440_13568
theorem screenA130300Block13312_13568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary13568 screenA130300Rows13312_13568 :=
  screenA130300Block13312_13440.append screenA130300Block13440_13568

def screenA130300Rows13568_13632 : List CellEndpoint := screenA130300Rows13568_13600++screenA130300Rows13600_13632
theorem screenA130300Block13568_13632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13568 screenA130300Boundary13632 screenA130300Rows13568_13632 :=
  screenA130300Block13568_13600.append screenA130300Block13600_13632

def screenA130300Rows13632_13696 : List CellEndpoint := screenA130300Rows13632_13664++screenA130300Rows13664_13696
theorem screenA130300Block13632_13696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13632 screenA130300Boundary13696 screenA130300Rows13632_13696 :=
  screenA130300Block13632_13664.append screenA130300Block13664_13696

def screenA130300Rows13568_13696 : List CellEndpoint := screenA130300Rows13568_13632++screenA130300Rows13632_13696
theorem screenA130300Block13568_13696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13568 screenA130300Boundary13696 screenA130300Rows13568_13696 :=
  screenA130300Block13568_13632.append screenA130300Block13632_13696

def screenA130300Rows13696_13760 : List CellEndpoint := screenA130300Rows13696_13728++screenA130300Rows13728_13760
theorem screenA130300Block13696_13760 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13696 screenA130300Boundary13760 screenA130300Rows13696_13760 :=
  screenA130300Block13696_13728.append screenA130300Block13728_13760

def screenA130300Rows13760_13824 : List CellEndpoint := screenA130300Rows13760_13792++screenA130300Rows13792_13824
theorem screenA130300Block13760_13824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13760 screenA130300Boundary13824 screenA130300Rows13760_13824 :=
  screenA130300Block13760_13792.append screenA130300Block13792_13824

def screenA130300Rows13696_13824 : List CellEndpoint := screenA130300Rows13696_13760++screenA130300Rows13760_13824
theorem screenA130300Block13696_13824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13696 screenA130300Boundary13824 screenA130300Rows13696_13824 :=
  screenA130300Block13696_13760.append screenA130300Block13760_13824

def screenA130300Rows13568_13824 : List CellEndpoint := screenA130300Rows13568_13696++screenA130300Rows13696_13824
theorem screenA130300Block13568_13824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13568 screenA130300Boundary13824 screenA130300Rows13568_13824 :=
  screenA130300Block13568_13696.append screenA130300Block13696_13824

def screenA130300Rows13312_13824 : List CellEndpoint := screenA130300Rows13312_13568++screenA130300Rows13568_13824
theorem screenA130300Block13312_13824 : GridCertificateBlock screenA130300Parameters screenA130300Boundary13312 screenA130300Boundary13824 screenA130300Rows13312_13824 :=
  screenA130300Block13312_13568.append screenA130300Block13568_13824

end V8.RealModel.ScreenGrid
