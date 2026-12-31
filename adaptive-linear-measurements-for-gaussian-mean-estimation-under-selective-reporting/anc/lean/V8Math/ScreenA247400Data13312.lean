import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows13312_13344 : List CellEndpoint := [
  ⟨3366113,3664460⟩,
  ⟨3366070,3664422⟩,
  ⟨3366026,3664383⟩,
  ⟨3365983,3664345⟩,
  ⟨3365940,3664306⟩,
  ⟨3365897,3664268⟩,
  ⟨3365854,3664230⟩,
  ⟨3365811,3664191⟩,
  ⟨3365767,3664153⟩,
  ⟨3365724,3664114⟩,
  ⟨3365681,3664076⟩,
  ⟨3365638,3664037⟩,
  ⟨3365595,3663999⟩,
  ⟨3365551,3663960⟩,
  ⟨3365508,3663922⟩,
  ⟨3365465,3663884⟩,
  ⟨3365422,3663845⟩,
  ⟨3365379,3663807⟩,
  ⟨3365336,3663768⟩,
  ⟨3365293,3663730⟩,
  ⟨3365249,3663692⟩,
  ⟨3365206,3663653⟩,
  ⟨3365163,3663615⟩,
  ⟨3365120,3663576⟩,
  ⟨3365077,3663538⟩,
  ⟨3365034,3663500⟩,
  ⟨3364991,3663461⟩,
  ⟨3364947,3663423⟩,
  ⟨3364904,3663384⟩,
  ⟨3364861,3663346⟩,
  ⟨3364818,3663308⟩,
  ⟨3364775,3663269⟩
]

theorem screenA247400Block13312_13344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary13344 screenA247400Rows13312_13344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13312 screenA247400Rows13312_13344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13344_13376 : List CellEndpoint := [
  ⟨3364732,3663231⟩,
  ⟨3364689,3663193⟩,
  ⟨3364646,3663154⟩,
  ⟨3364602,3663116⟩,
  ⟨3364559,3663077⟩,
  ⟨3364516,3663039⟩,
  ⟨3364473,3663001⟩,
  ⟨3364430,3662962⟩,
  ⟨3364387,3662924⟩,
  ⟨3364344,3662886⟩,
  ⟨3364301,3662847⟩,
  ⟨3364258,3662809⟩,
  ⟨3364215,3662771⟩,
  ⟨3364171,3662732⟩,
  ⟨3364128,3662694⟩,
  ⟨3364085,3662656⟩,
  ⟨3364042,3662617⟩,
  ⟨3363999,3662579⟩,
  ⟨3363956,3662541⟩,
  ⟨3363913,3662502⟩,
  ⟨3363870,3662464⟩,
  ⟨3363827,3662426⟩,
  ⟨3363784,3662387⟩,
  ⟨3363741,3662349⟩,
  ⟨3363698,3662311⟩,
  ⟨3363655,3662272⟩,
  ⟨3363612,3662234⟩,
  ⟨3363569,3662196⟩,
  ⟨3363526,3662157⟩,
  ⟨3363482,3662119⟩,
  ⟨3363439,3662081⟩,
  ⟨3363396,3662042⟩
]

theorem screenA247400Block13344_13376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13344 screenA247400Boundary13376 screenA247400Rows13344_13376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13344 screenA247400Rows13344_13376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13376_13408 : List CellEndpoint := [
  ⟨3363353,3662004⟩,
  ⟨3363310,3661966⟩,
  ⟨3363267,3661928⟩,
  ⟨3363224,3661889⟩,
  ⟨3363181,3661851⟩,
  ⟨3363138,3661813⟩,
  ⟨3363095,3661774⟩,
  ⟨3363052,3661736⟩,
  ⟨3363009,3661698⟩,
  ⟨3362966,3661660⟩,
  ⟨3362923,3661621⟩,
  ⟨3362880,3661583⟩,
  ⟨3362837,3661545⟩,
  ⟨3362794,3661507⟩,
  ⟨3362751,3661468⟩,
  ⟨3362708,3661430⟩,
  ⟨3362665,3661392⟩,
  ⟨3362622,3661354⟩,
  ⟨3362579,3661315⟩,
  ⟨3362536,3661277⟩,
  ⟨3362493,3661239⟩,
  ⟨3362450,3661201⟩,
  ⟨3362407,3661162⟩,
  ⟨3362364,3661124⟩,
  ⟨3362321,3661086⟩,
  ⟨3362278,3661048⟩,
  ⟨3362235,3661009⟩,
  ⟨3362192,3660971⟩,
  ⟨3362149,3660933⟩,
  ⟨3362106,3660895⟩,
  ⟨3362063,3660856⟩,
  ⟨3362021,3660818⟩
]

theorem screenA247400Block13376_13408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13376 screenA247400Boundary13408 screenA247400Rows13376_13408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13376 screenA247400Rows13376_13408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13408_13440 : List CellEndpoint := [
  ⟨3361978,3660780⟩,
  ⟨3361935,3660742⟩,
  ⟨3361892,3660704⟩,
  ⟨3361849,3660665⟩,
  ⟨3361806,3660627⟩,
  ⟨3361763,3660589⟩,
  ⟨3361720,3660551⟩,
  ⟨3361677,3660513⟩,
  ⟨3361634,3660474⟩,
  ⟨3361591,3660436⟩,
  ⟨3361548,3660398⟩,
  ⟨3361505,3660360⟩,
  ⟨3361462,3660322⟩,
  ⟨3361419,3660283⟩,
  ⟨3361376,3660245⟩,
  ⟨3361334,3660207⟩,
  ⟨3361291,3660169⟩,
  ⟨3361248,3660131⟩,
  ⟨3361205,3660093⟩,
  ⟨3361162,3660054⟩,
  ⟨3361119,3660016⟩,
  ⟨3361076,3659978⟩,
  ⟨3361033,3659940⟩,
  ⟨3360990,3659902⟩,
  ⟨3360947,3659864⟩,
  ⟨3360904,3659825⟩,
  ⟨3360862,3659787⟩,
  ⟨3360819,3659749⟩,
  ⟨3360776,3659711⟩,
  ⟨3360733,3659673⟩,
  ⟨3360690,3659635⟩,
  ⟨3360647,3659597⟩
]

theorem screenA247400Block13408_13440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13408 screenA247400Boundary13440 screenA247400Rows13408_13440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13408 screenA247400Rows13408_13440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13440_13472 : List CellEndpoint := [
  ⟨3360604,3659558⟩,
  ⟨3360561,3659520⟩,
  ⟨3360518,3659482⟩,
  ⟨3360476,3659444⟩,
  ⟨3360433,3659406⟩,
  ⟨3360390,3659368⟩,
  ⟨3360347,3659330⟩,
  ⟨3360304,3659292⟩,
  ⟨3360261,3659253⟩,
  ⟨3360218,3659215⟩,
  ⟨3360176,3659177⟩,
  ⟨3360133,3659139⟩,
  ⟨3360090,3659101⟩,
  ⟨3360047,3659063⟩,
  ⟨3360004,3659025⟩,
  ⟨3359961,3658987⟩,
  ⟨3359919,3658949⟩,
  ⟨3359876,3658910⟩,
  ⟨3359833,3658872⟩,
  ⟨3359790,3658834⟩,
  ⟨3359747,3658796⟩,
  ⟨3359704,3658758⟩,
  ⟨3359662,3658720⟩,
  ⟨3359619,3658682⟩,
  ⟨3359576,3658644⟩,
  ⟨3359533,3658606⟩,
  ⟨3359490,3658568⟩,
  ⟨3359447,3658530⟩,
  ⟨3359405,3658492⟩,
  ⟨3359362,3658454⟩,
  ⟨3359319,3658415⟩,
  ⟨3359276,3658377⟩
]

theorem screenA247400Block13440_13472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13440 screenA247400Boundary13472 screenA247400Rows13440_13472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13440 screenA247400Rows13440_13472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13472_13504 : List CellEndpoint := [
  ⟨3359233,3658339⟩,
  ⟨3359191,3658301⟩,
  ⟨3359148,3658263⟩,
  ⟨3359105,3658225⟩,
  ⟨3359062,3658187⟩,
  ⟨3359019,3658149⟩,
  ⟨3358977,3658111⟩,
  ⟨3358934,3658073⟩,
  ⟨3358891,3658035⟩,
  ⟨3358848,3657997⟩,
  ⟨3358805,3657959⟩,
  ⟨3358763,3657921⟩,
  ⟨3358720,3657883⟩,
  ⟨3358677,3657845⟩,
  ⟨3358634,3657807⟩,
  ⟨3358592,3657769⟩,
  ⟨3358549,3657731⟩,
  ⟨3358506,3657693⟩,
  ⟨3358463,3657655⟩,
  ⟨3358421,3657617⟩,
  ⟨3358378,3657579⟩,
  ⟨3358335,3657541⟩,
  ⟨3358292,3657503⟩,
  ⟨3358250,3657465⟩,
  ⟨3358207,3657427⟩,
  ⟨3358164,3657389⟩,
  ⟨3358121,3657351⟩,
  ⟨3358079,3657313⟩,
  ⟨3358036,3657275⟩,
  ⟨3357993,3657237⟩,
  ⟨3357950,3657199⟩,
  ⟨3357908,3657161⟩
]

theorem screenA247400Block13472_13504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13472 screenA247400Boundary13504 screenA247400Rows13472_13504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13472 screenA247400Rows13472_13504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13504_13536 : List CellEndpoint := [
  ⟨3357865,3657123⟩,
  ⟨3357822,3657085⟩,
  ⟨3357779,3657047⟩,
  ⟨3357737,3657009⟩,
  ⟨3357694,3656971⟩,
  ⟨3357651,3656933⟩,
  ⟨3357609,3656895⟩,
  ⟨3357566,3656857⟩,
  ⟨3357523,3656819⟩,
  ⟨3357480,3656781⟩,
  ⟨3357438,3656743⟩,
  ⟨3357395,3656705⟩,
  ⟨3357352,3656667⟩,
  ⟨3357310,3656629⟩,
  ⟨3357267,3656591⟩,
  ⟨3357224,3656553⟩,
  ⟨3357182,3656516⟩,
  ⟨3357139,3656478⟩,
  ⟨3357096,3656440⟩,
  ⟨3357054,3656402⟩,
  ⟨3357011,3656364⟩,
  ⟨3356968,3656326⟩,
  ⟨3356926,3656288⟩,
  ⟨3356883,3656250⟩,
  ⟨3356840,3656212⟩,
  ⟨3356798,3656174⟩,
  ⟨3356755,3656136⟩,
  ⟨3356712,3656098⟩,
  ⟨3356670,3656060⟩,
  ⟨3356627,3656023⟩,
  ⟨3356584,3655985⟩,
  ⟨3356542,3655947⟩
]

theorem screenA247400Block13504_13536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13504 screenA247400Boundary13536 screenA247400Rows13504_13536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13504 screenA247400Rows13504_13536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13536_13568 : List CellEndpoint := [
  ⟨3356499,3655909⟩,
  ⟨3356456,3655871⟩,
  ⟨3356414,3655833⟩,
  ⟨3356371,3655795⟩,
  ⟨3356328,3655757⟩,
  ⟨3356286,3655719⟩,
  ⟨3356243,3655681⟩,
  ⟨3356200,3655644⟩,
  ⟨3356158,3655606⟩,
  ⟨3356115,3655568⟩,
  ⟨3356073,3655530⟩,
  ⟨3356030,3655492⟩,
  ⟨3355987,3655454⟩,
  ⟨3355945,3655416⟩,
  ⟨3355902,3655378⟩,
  ⟨3355859,3655341⟩,
  ⟨3355817,3655303⟩,
  ⟨3355774,3655265⟩,
  ⟨3355732,3655227⟩,
  ⟨3355689,3655189⟩,
  ⟨3355646,3655151⟩,
  ⟨3355604,3655114⟩,
  ⟨3355561,3655076⟩,
  ⟨3355519,3655038⟩,
  ⟨3355476,3655000⟩,
  ⟨3355433,3654962⟩,
  ⟨3355391,3654924⟩,
  ⟨3355348,3654886⟩,
  ⟨3355306,3654849⟩,
  ⟨3355263,3654811⟩,
  ⟨3355220,3654773⟩,
  ⟨3355178,3654735⟩
]

theorem screenA247400Block13536_13568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13536 screenA247400Boundary13568 screenA247400Rows13536_13568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13536 screenA247400Rows13536_13568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13568_13600 : List CellEndpoint := [
  ⟨3355135,3654697⟩,
  ⟨3355093,3654660⟩,
  ⟨3355050,3654622⟩,
  ⟨3355008,3654584⟩,
  ⟨3354965,3654546⟩,
  ⟨3354922,3654508⟩,
  ⟨3354880,3654470⟩,
  ⟨3354837,3654433⟩,
  ⟨3354795,3654395⟩,
  ⟨3354752,3654357⟩,
  ⟨3354710,3654319⟩,
  ⟨3354667,3654281⟩,
  ⟨3354625,3654244⟩,
  ⟨3354582,3654206⟩,
  ⟨3354540,3654168⟩,
  ⟨3354497,3654130⟩,
  ⟨3354454,3654093⟩,
  ⟨3354412,3654055⟩,
  ⟨3354369,3654017⟩,
  ⟨3354327,3653979⟩,
  ⟨3354284,3653941⟩,
  ⟨3354242,3653904⟩,
  ⟨3354199,3653866⟩,
  ⟨3354157,3653828⟩,
  ⟨3354114,3653790⟩,
  ⟨3354072,3653753⟩,
  ⟨3354029,3653715⟩,
  ⟨3353987,3653677⟩,
  ⟨3353944,3653639⟩,
  ⟨3353902,3653602⟩,
  ⟨3353859,3653564⟩,
  ⟨3353817,3653526⟩
]

theorem screenA247400Block13568_13600 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13568 screenA247400Boundary13600 screenA247400Rows13568_13600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13568 screenA247400Rows13568_13600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13600_13632 : List CellEndpoint := [
  ⟨3353774,3653488⟩,
  ⟨3353732,3653451⟩,
  ⟨3353689,3653413⟩,
  ⟨3353647,3653375⟩,
  ⟨3353604,3653337⟩,
  ⟨3353562,3653300⟩,
  ⟨3353519,3653262⟩,
  ⟨3353477,3653224⟩,
  ⟨3353434,3653186⟩,
  ⟨3353392,3653149⟩,
  ⟨3353349,3653111⟩,
  ⟨3353307,3653073⟩,
  ⟨3353265,3653036⟩,
  ⟨3353222,3652998⟩,
  ⟨3353180,3652960⟩,
  ⟨3353137,3652922⟩,
  ⟨3353095,3652885⟩,
  ⟨3353052,3652847⟩,
  ⟨3353010,3652809⟩,
  ⟨3352967,3652772⟩,
  ⟨3352925,3652734⟩,
  ⟨3352882,3652696⟩,
  ⟨3352840,3652659⟩,
  ⟨3352798,3652621⟩,
  ⟨3352755,3652583⟩,
  ⟨3352713,3652546⟩,
  ⟨3352670,3652508⟩,
  ⟨3352628,3652470⟩,
  ⟨3352585,3652433⟩,
  ⟨3352543,3652395⟩,
  ⟨3352500,3652357⟩,
  ⟨3352458,3652320⟩
]

theorem screenA247400Block13600_13632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13600 screenA247400Boundary13632 screenA247400Rows13600_13632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13600 screenA247400Rows13600_13632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13632_13664 : List CellEndpoint := [
  ⟨3352416,3652282⟩,
  ⟨3352373,3652244⟩,
  ⟨3352331,3652207⟩,
  ⟨3352288,3652169⟩,
  ⟨3352246,3652131⟩,
  ⟨3352204,3652094⟩,
  ⟨3352161,3652056⟩,
  ⟨3352119,3652018⟩,
  ⟨3352076,3651981⟩,
  ⟨3352034,3651943⟩,
  ⟨3351992,3651905⟩,
  ⟨3351949,3651868⟩,
  ⟨3351907,3651830⟩,
  ⟨3351864,3651792⟩,
  ⟨3351822,3651755⟩,
  ⟨3351780,3651717⟩,
  ⟨3351737,3651680⟩,
  ⟨3351695,3651642⟩,
  ⟨3351652,3651604⟩,
  ⟨3351610,3651567⟩,
  ⟨3351568,3651529⟩,
  ⟨3351525,3651491⟩,
  ⟨3351483,3651454⟩,
  ⟨3351441,3651416⟩,
  ⟨3351398,3651379⟩,
  ⟨3351356,3651341⟩,
  ⟨3351314,3651303⟩,
  ⟨3351271,3651266⟩,
  ⟨3351229,3651228⟩,
  ⟨3351186,3651191⟩,
  ⟨3351144,3651153⟩,
  ⟨3351102,3651115⟩
]

theorem screenA247400Block13632_13664 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13632 screenA247400Boundary13664 screenA247400Rows13632_13664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13632 screenA247400Rows13632_13664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13664_13696 : List CellEndpoint := [
  ⟨3351059,3651078⟩,
  ⟨3351017,3651040⟩,
  ⟨3350975,3651003⟩,
  ⟨3350932,3650965⟩,
  ⟨3350890,3650927⟩,
  ⟨3350848,3650890⟩,
  ⟨3350805,3650852⟩,
  ⟨3350763,3650815⟩,
  ⟨3350721,3650777⟩,
  ⟨3350678,3650740⟩,
  ⟨3350636,3650702⟩,
  ⟨3350594,3650664⟩,
  ⟨3350551,3650627⟩,
  ⟨3350509,3650589⟩,
  ⟨3350467,3650552⟩,
  ⟨3350424,3650514⟩,
  ⟨3350382,3650477⟩,
  ⟨3350340,3650439⟩,
  ⟨3350297,3650402⟩,
  ⟨3350255,3650364⟩,
  ⟨3350213,3650327⟩,
  ⟨3350171,3650289⟩,
  ⟨3350128,3650251⟩,
  ⟨3350086,3650214⟩,
  ⟨3350044,3650176⟩,
  ⟨3350001,3650139⟩,
  ⟨3349959,3650101⟩,
  ⟨3349917,3650064⟩,
  ⟨3349875,3650026⟩,
  ⟨3349832,3649989⟩,
  ⟨3349790,3649951⟩,
  ⟨3349748,3649914⟩
]

theorem screenA247400Block13664_13696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13664 screenA247400Boundary13696 screenA247400Rows13664_13696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13664 screenA247400Rows13664_13696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13696_13728 : List CellEndpoint := [
  ⟨3349705,3649876⟩,
  ⟨3349663,3649839⟩,
  ⟨3349621,3649801⟩,
  ⟨3349579,3649764⟩,
  ⟨3349536,3649726⟩,
  ⟨3349494,3649689⟩,
  ⟨3349452,3649651⟩,
  ⟨3349410,3649614⟩,
  ⟨3349367,3649576⟩,
  ⟨3349325,3649539⟩,
  ⟨3349283,3649501⟩,
  ⟨3349241,3649464⟩,
  ⟨3349198,3649426⟩,
  ⟨3349156,3649389⟩,
  ⟨3349114,3649351⟩,
  ⟨3349072,3649314⟩,
  ⟨3349029,3649276⟩,
  ⟨3348987,3649239⟩,
  ⟨3348945,3649201⟩,
  ⟨3348903,3649164⟩,
  ⟨3348860,3649127⟩,
  ⟨3348818,3649089⟩,
  ⟨3348776,3649052⟩,
  ⟨3348734,3649014⟩,
  ⟨3348692,3648977⟩,
  ⟨3348649,3648939⟩,
  ⟨3348607,3648902⟩,
  ⟨3348565,3648864⟩,
  ⟨3348523,3648827⟩,
  ⟨3348481,3648789⟩,
  ⟨3348438,3648752⟩,
  ⟨3348396,3648715⟩
]

theorem screenA247400Block13696_13728 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13696 screenA247400Boundary13728 screenA247400Rows13696_13728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13696 screenA247400Rows13696_13728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13728_13760 : List CellEndpoint := [
  ⟨3348354,3648677⟩,
  ⟨3348312,3648640⟩,
  ⟨3348270,3648602⟩,
  ⟨3348227,3648565⟩,
  ⟨3348185,3648527⟩,
  ⟨3348143,3648490⟩,
  ⟨3348101,3648453⟩,
  ⟨3348059,3648415⟩,
  ⟨3348017,3648378⟩,
  ⟨3347974,3648340⟩,
  ⟨3347932,3648303⟩,
  ⟨3347890,3648266⟩,
  ⟨3347848,3648228⟩,
  ⟨3347806,3648191⟩,
  ⟨3347764,3648153⟩,
  ⟨3347721,3648116⟩,
  ⟨3347679,3648078⟩,
  ⟨3347637,3648041⟩,
  ⟨3347595,3648004⟩,
  ⟨3347553,3647966⟩,
  ⟨3347511,3647929⟩,
  ⟨3347468,3647892⟩,
  ⟨3347426,3647854⟩,
  ⟨3347384,3647817⟩,
  ⟨3347342,3647779⟩,
  ⟨3347300,3647742⟩,
  ⟨3347258,3647705⟩,
  ⟨3347216,3647667⟩,
  ⟨3347174,3647630⟩,
  ⟨3347131,3647593⟩,
  ⟨3347089,3647555⟩,
  ⟨3347047,3647518⟩
]

theorem screenA247400Block13728_13760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13728 screenA247400Boundary13760 screenA247400Rows13728_13760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13728 screenA247400Rows13728_13760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13760_13792 : List CellEndpoint := [
  ⟨3347005,3647480⟩,
  ⟨3346963,3647443⟩,
  ⟨3346921,3647406⟩,
  ⟨3346879,3647368⟩,
  ⟨3346837,3647331⟩,
  ⟨3346794,3647294⟩,
  ⟨3346752,3647256⟩,
  ⟨3346710,3647219⟩,
  ⟨3346668,3647182⟩,
  ⟨3346626,3647144⟩,
  ⟨3346584,3647107⟩,
  ⟨3346542,3647070⟩,
  ⟨3346500,3647032⟩,
  ⟨3346458,3646995⟩,
  ⟨3346415,3646958⟩,
  ⟨3346373,3646920⟩,
  ⟨3346331,3646883⟩,
  ⟨3346289,3646846⟩,
  ⟨3346247,3646808⟩,
  ⟨3346205,3646771⟩,
  ⟨3346163,3646734⟩,
  ⟨3346121,3646696⟩,
  ⟨3346079,3646659⟩,
  ⟨3346037,3646622⟩,
  ⟨3345995,3646585⟩,
  ⟨3345953,3646547⟩,
  ⟨3345911,3646510⟩,
  ⟨3345868,3646473⟩,
  ⟨3345826,3646435⟩,
  ⟨3345784,3646398⟩,
  ⟨3345742,3646361⟩,
  ⟨3345700,3646324⟩
]

theorem screenA247400Block13760_13792 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13760 screenA247400Boundary13792 screenA247400Rows13760_13792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13760 screenA247400Rows13760_13792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13792_13824 : List CellEndpoint := [
  ⟨3345658,3646286⟩,
  ⟨3345616,3646249⟩,
  ⟨3345574,3646212⟩,
  ⟨3345532,3646174⟩,
  ⟨3345490,3646137⟩,
  ⟨3345448,3646100⟩,
  ⟨3345406,3646063⟩,
  ⟨3345364,3646025⟩,
  ⟨3345322,3645988⟩,
  ⟨3345280,3645951⟩,
  ⟨3345238,3645914⟩,
  ⟨3345196,3645876⟩,
  ⟨3345154,3645839⟩,
  ⟨3345112,3645802⟩,
  ⟨3345070,3645765⟩,
  ⟨3345028,3645727⟩,
  ⟨3344986,3645690⟩,
  ⟨3344944,3645653⟩,
  ⟨3344902,3645616⟩,
  ⟨3344860,3645578⟩,
  ⟨3344818,3645541⟩,
  ⟨3344776,3645504⟩,
  ⟨3344734,3645467⟩,
  ⟨3344692,3645429⟩,
  ⟨3344650,3645392⟩,
  ⟨3344608,3645355⟩,
  ⟨3344566,3645318⟩,
  ⟨3344524,3645280⟩,
  ⟨3344482,3645243⟩,
  ⟨3344440,3645206⟩,
  ⟨3344398,3645169⟩,
  ⟨3344356,3645132⟩
]

theorem screenA247400Block13792_13824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13792 screenA247400Boundary13824 screenA247400Rows13792_13824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 13792 screenA247400Rows13792_13824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows13312_13376 : List CellEndpoint := screenA247400Rows13312_13344++screenA247400Rows13344_13376
theorem screenA247400Block13312_13376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary13376 screenA247400Rows13312_13376 :=
  screenA247400Block13312_13344.append screenA247400Block13344_13376

def screenA247400Rows13376_13440 : List CellEndpoint := screenA247400Rows13376_13408++screenA247400Rows13408_13440
theorem screenA247400Block13376_13440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13376 screenA247400Boundary13440 screenA247400Rows13376_13440 :=
  screenA247400Block13376_13408.append screenA247400Block13408_13440

def screenA247400Rows13312_13440 : List CellEndpoint := screenA247400Rows13312_13376++screenA247400Rows13376_13440
theorem screenA247400Block13312_13440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary13440 screenA247400Rows13312_13440 :=
  screenA247400Block13312_13376.append screenA247400Block13376_13440

def screenA247400Rows13440_13504 : List CellEndpoint := screenA247400Rows13440_13472++screenA247400Rows13472_13504
theorem screenA247400Block13440_13504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13440 screenA247400Boundary13504 screenA247400Rows13440_13504 :=
  screenA247400Block13440_13472.append screenA247400Block13472_13504

def screenA247400Rows13504_13568 : List CellEndpoint := screenA247400Rows13504_13536++screenA247400Rows13536_13568
theorem screenA247400Block13504_13568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13504 screenA247400Boundary13568 screenA247400Rows13504_13568 :=
  screenA247400Block13504_13536.append screenA247400Block13536_13568

def screenA247400Rows13440_13568 : List CellEndpoint := screenA247400Rows13440_13504++screenA247400Rows13504_13568
theorem screenA247400Block13440_13568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13440 screenA247400Boundary13568 screenA247400Rows13440_13568 :=
  screenA247400Block13440_13504.append screenA247400Block13504_13568

def screenA247400Rows13312_13568 : List CellEndpoint := screenA247400Rows13312_13440++screenA247400Rows13440_13568
theorem screenA247400Block13312_13568 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary13568 screenA247400Rows13312_13568 :=
  screenA247400Block13312_13440.append screenA247400Block13440_13568

def screenA247400Rows13568_13632 : List CellEndpoint := screenA247400Rows13568_13600++screenA247400Rows13600_13632
theorem screenA247400Block13568_13632 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13568 screenA247400Boundary13632 screenA247400Rows13568_13632 :=
  screenA247400Block13568_13600.append screenA247400Block13600_13632

def screenA247400Rows13632_13696 : List CellEndpoint := screenA247400Rows13632_13664++screenA247400Rows13664_13696
theorem screenA247400Block13632_13696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13632 screenA247400Boundary13696 screenA247400Rows13632_13696 :=
  screenA247400Block13632_13664.append screenA247400Block13664_13696

def screenA247400Rows13568_13696 : List CellEndpoint := screenA247400Rows13568_13632++screenA247400Rows13632_13696
theorem screenA247400Block13568_13696 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13568 screenA247400Boundary13696 screenA247400Rows13568_13696 :=
  screenA247400Block13568_13632.append screenA247400Block13632_13696

def screenA247400Rows13696_13760 : List CellEndpoint := screenA247400Rows13696_13728++screenA247400Rows13728_13760
theorem screenA247400Block13696_13760 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13696 screenA247400Boundary13760 screenA247400Rows13696_13760 :=
  screenA247400Block13696_13728.append screenA247400Block13728_13760

def screenA247400Rows13760_13824 : List CellEndpoint := screenA247400Rows13760_13792++screenA247400Rows13792_13824
theorem screenA247400Block13760_13824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13760 screenA247400Boundary13824 screenA247400Rows13760_13824 :=
  screenA247400Block13760_13792.append screenA247400Block13792_13824

def screenA247400Rows13696_13824 : List CellEndpoint := screenA247400Rows13696_13760++screenA247400Rows13760_13824
theorem screenA247400Block13696_13824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13696 screenA247400Boundary13824 screenA247400Rows13696_13824 :=
  screenA247400Block13696_13760.append screenA247400Block13760_13824

def screenA247400Rows13568_13824 : List CellEndpoint := screenA247400Rows13568_13696++screenA247400Rows13696_13824
theorem screenA247400Block13568_13824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13568 screenA247400Boundary13824 screenA247400Rows13568_13824 :=
  screenA247400Block13568_13696.append screenA247400Block13696_13824

def screenA247400Rows13312_13824 : List CellEndpoint := screenA247400Rows13312_13568++screenA247400Rows13568_13824
theorem screenA247400Block13312_13824 : GridCertificateBlock screenA247400Parameters screenA247400Boundary13312 screenA247400Boundary13824 screenA247400Rows13312_13824 :=
  screenA247400Block13312_13568.append screenA247400Block13568_13824

end V8.RealModel.ScreenGrid
