import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows15360_15392 : List CellEndpoint := [
  ⟨3059619,3389629⟩,
  ⟨3059577,3389593⟩,
  ⟨3059535,3389557⟩,
  ⟨3059493,3389522⟩,
  ⟨3059452,3389486⟩,
  ⟨3059410,3389450⟩,
  ⟨3059368,3389414⟩,
  ⟨3059326,3389379⟩,
  ⟨3059284,3389343⟩,
  ⟨3059243,3389307⟩,
  ⟨3059201,3389272⟩,
  ⟨3059159,3389236⟩,
  ⟨3059117,3389200⟩,
  ⟨3059076,3389165⟩,
  ⟨3059034,3389129⟩,
  ⟨3058992,3389093⟩,
  ⟨3058950,3389058⟩,
  ⟨3058909,3389022⟩,
  ⟨3058867,3388986⟩,
  ⟨3058825,3388951⟩,
  ⟨3058783,3388915⟩,
  ⟨3058742,3388879⟩,
  ⟨3058700,3388844⟩,
  ⟨3058658,3388808⟩,
  ⟨3058617,3388772⟩,
  ⟨3058575,3388737⟩,
  ⟨3058533,3388701⟩,
  ⟨3058491,3388665⟩,
  ⟨3058450,3388630⟩,
  ⟨3058408,3388594⟩,
  ⟨3058366,3388559⟩,
  ⟨3058324,3388523⟩
]

theorem screenA121100Block15360_15392 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary15392 screenA121100Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15360 screenA121100Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15392_15424 : List CellEndpoint := [
  ⟨3058283,3388487⟩,
  ⟨3058241,3388452⟩,
  ⟨3058199,3388416⟩,
  ⟨3058158,3388380⟩,
  ⟨3058116,3388345⟩,
  ⟨3058074,3388309⟩,
  ⟨3058033,3388273⟩,
  ⟨3057991,3388238⟩,
  ⟨3057949,3388202⟩,
  ⟨3057907,3388167⟩,
  ⟨3057866,3388131⟩,
  ⟨3057824,3388095⟩,
  ⟨3057782,3388060⟩,
  ⟨3057741,3388024⟩,
  ⟨3057699,3387989⟩,
  ⟨3057657,3387953⟩,
  ⟨3057616,3387917⟩,
  ⟨3057574,3387882⟩,
  ⟨3057532,3387846⟩,
  ⟨3057491,3387811⟩,
  ⟨3057449,3387775⟩,
  ⟨3057407,3387739⟩,
  ⟨3057366,3387704⟩,
  ⟨3057324,3387668⟩,
  ⟨3057282,3387633⟩,
  ⟨3057241,3387597⟩,
  ⟨3057199,3387561⟩,
  ⟨3057157,3387526⟩,
  ⟨3057116,3387490⟩,
  ⟨3057074,3387455⟩,
  ⟨3057032,3387419⟩,
  ⟨3056991,3387384⟩
]

theorem screenA121100Block15392_15424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15392 screenA121100Boundary15424 screenA121100Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15392 screenA121100Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15424_15456 : List CellEndpoint := [
  ⟨3056949,3387348⟩,
  ⟨3056907,3387312⟩,
  ⟨3056866,3387277⟩,
  ⟨3056824,3387241⟩,
  ⟨3056782,3387206⟩,
  ⟨3056741,3387170⟩,
  ⟨3056699,3387135⟩,
  ⟨3056657,3387099⟩,
  ⟨3056616,3387063⟩,
  ⟨3056574,3387028⟩,
  ⟨3056533,3386992⟩,
  ⟨3056491,3386957⟩,
  ⟨3056449,3386921⟩,
  ⟨3056408,3386886⟩,
  ⟨3056366,3386850⟩,
  ⟨3056324,3386815⟩,
  ⟨3056283,3386779⟩,
  ⟨3056241,3386744⟩,
  ⟨3056200,3386708⟩,
  ⟨3056158,3386672⟩,
  ⟨3056116,3386637⟩,
  ⟨3056075,3386601⟩,
  ⟨3056033,3386566⟩,
  ⟨3055992,3386530⟩,
  ⟨3055950,3386495⟩,
  ⟨3055908,3386459⟩,
  ⟨3055867,3386424⟩,
  ⟨3055825,3386388⟩,
  ⟨3055784,3386353⟩,
  ⟨3055742,3386317⟩,
  ⟨3055700,3386282⟩,
  ⟨3055659,3386246⟩
]

theorem screenA121100Block15424_15456 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15424 screenA121100Boundary15456 screenA121100Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15424 screenA121100Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15456_15488 : List CellEndpoint := [
  ⟨3055617,3386211⟩,
  ⟨3055576,3386175⟩,
  ⟨3055534,3386140⟩,
  ⟨3055492,3386104⟩,
  ⟨3055451,3386069⟩,
  ⟨3055409,3386033⟩,
  ⟨3055368,3385998⟩,
  ⟨3055326,3385962⟩,
  ⟨3055285,3385927⟩,
  ⟨3055243,3385891⟩,
  ⟨3055201,3385856⟩,
  ⟨3055160,3385820⟩,
  ⟨3055118,3385785⟩,
  ⟨3055077,3385749⟩,
  ⟨3055035,3385714⟩,
  ⟨3054994,3385678⟩,
  ⟨3054952,3385643⟩,
  ⟨3054910,3385607⟩,
  ⟨3054869,3385572⟩,
  ⟨3054827,3385536⟩,
  ⟨3054786,3385501⟩,
  ⟨3054744,3385465⟩,
  ⟨3054703,3385430⟩,
  ⟨3054661,3385395⟩,
  ⟨3054620,3385359⟩,
  ⟨3054578,3385324⟩,
  ⟨3054536,3385288⟩,
  ⟨3054495,3385253⟩,
  ⟨3054453,3385217⟩,
  ⟨3054412,3385182⟩,
  ⟨3054370,3385146⟩,
  ⟨3054329,3385111⟩
]

theorem screenA121100Block15456_15488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15456 screenA121100Boundary15488 screenA121100Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15456 screenA121100Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15488_15520 : List CellEndpoint := [
  ⟨3054287,3385075⟩,
  ⟨3054246,3385040⟩,
  ⟨3054204,3385005⟩,
  ⟨3054163,3384969⟩,
  ⟨3054121,3384934⟩,
  ⟨3054080,3384898⟩,
  ⟨3054038,3384863⟩,
  ⟨3053996,3384827⟩,
  ⟨3053955,3384792⟩,
  ⟨3053913,3384757⟩,
  ⟨3053872,3384721⟩,
  ⟨3053830,3384686⟩,
  ⟨3053789,3384650⟩,
  ⟨3053747,3384615⟩,
  ⟨3053706,3384579⟩,
  ⟨3053664,3384544⟩,
  ⟨3053623,3384509⟩,
  ⟨3053581,3384473⟩,
  ⟨3053540,3384438⟩,
  ⟨3053498,3384402⟩,
  ⟨3053457,3384367⟩,
  ⟨3053415,3384332⟩,
  ⟨3053374,3384296⟩,
  ⟨3053332,3384261⟩,
  ⟨3053291,3384225⟩,
  ⟨3053249,3384190⟩,
  ⟨3053208,3384155⟩,
  ⟨3053166,3384119⟩,
  ⟨3053125,3384084⟩,
  ⟨3053083,3384048⟩,
  ⟨3053042,3384013⟩,
  ⟨3053001,3383978⟩
]

theorem screenA121100Block15488_15520 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15488 screenA121100Boundary15520 screenA121100Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15488 screenA121100Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15520_15552 : List CellEndpoint := [
  ⟨3052959,3383942⟩,
  ⟨3052918,3383907⟩,
  ⟨3052876,3383871⟩,
  ⟨3052835,3383836⟩,
  ⟨3052793,3383801⟩,
  ⟨3052752,3383765⟩,
  ⟨3052710,3383730⟩,
  ⟨3052669,3383695⟩,
  ⟨3052627,3383659⟩,
  ⟨3052586,3383624⟩,
  ⟨3052544,3383588⟩,
  ⟨3052503,3383553⟩,
  ⟨3052462,3383518⟩,
  ⟨3052420,3383482⟩,
  ⟨3052379,3383447⟩,
  ⟨3052337,3383412⟩,
  ⟨3052296,3383376⟩,
  ⟨3052254,3383341⟩,
  ⟨3052213,3383306⟩,
  ⟨3052171,3383270⟩,
  ⟨3052130,3383235⟩,
  ⟨3052089,3383200⟩,
  ⟨3052047,3383164⟩,
  ⟨3052006,3383129⟩,
  ⟨3051964,3383094⟩,
  ⟨3051923,3383058⟩,
  ⟨3051881,3383023⟩,
  ⟨3051840,3382988⟩,
  ⟨3051799,3382952⟩,
  ⟨3051757,3382917⟩,
  ⟨3051716,3382882⟩,
  ⟨3051674,3382846⟩
]

theorem screenA121100Block15520_15552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15520 screenA121100Boundary15552 screenA121100Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15520 screenA121100Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15552_15584 : List CellEndpoint := [
  ⟨3051633,3382811⟩,
  ⟨3051592,3382776⟩,
  ⟨3051550,3382740⟩,
  ⟨3051509,3382705⟩,
  ⟨3051467,3382670⟩,
  ⟨3051426,3382634⟩,
  ⟨3051385,3382599⟩,
  ⟨3051343,3382564⟩,
  ⟨3051302,3382528⟩,
  ⟨3051260,3382493⟩,
  ⟨3051219,3382458⟩,
  ⟨3051178,3382423⟩,
  ⟨3051136,3382387⟩,
  ⟨3051095,3382352⟩,
  ⟨3051053,3382317⟩,
  ⟨3051012,3382281⟩,
  ⟨3050971,3382246⟩,
  ⟨3050929,3382211⟩,
  ⟨3050888,3382176⟩,
  ⟨3050846,3382140⟩,
  ⟨3050805,3382105⟩,
  ⟨3050764,3382070⟩,
  ⟨3050722,3382034⟩,
  ⟨3050681,3381999⟩,
  ⟨3050640,3381964⟩,
  ⟨3050598,3381929⟩,
  ⟨3050557,3381893⟩,
  ⟨3050515,3381858⟩,
  ⟨3050474,3381823⟩,
  ⟨3050433,3381788⟩,
  ⟨3050391,3381752⟩,
  ⟨3050350,3381717⟩
]

theorem screenA121100Block15552_15584 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15552 screenA121100Boundary15584 screenA121100Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15552 screenA121100Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15584_15616 : List CellEndpoint := [
  ⟨3050309,3381682⟩,
  ⟨3050267,3381646⟩,
  ⟨3050226,3381611⟩,
  ⟨3050185,3381576⟩,
  ⟨3050143,3381541⟩,
  ⟨3050102,3381505⟩,
  ⟨3050061,3381470⟩,
  ⟨3050019,3381435⟩,
  ⟨3049978,3381400⟩,
  ⟨3049937,3381365⟩,
  ⟨3049895,3381329⟩,
  ⟨3049854,3381294⟩,
  ⟨3049813,3381259⟩,
  ⟨3049771,3381224⟩,
  ⟨3049730,3381188⟩,
  ⟨3049689,3381153⟩,
  ⟨3049647,3381118⟩,
  ⟨3049606,3381083⟩,
  ⟨3049565,3381047⟩,
  ⟨3049523,3381012⟩,
  ⟨3049482,3380977⟩,
  ⟨3049441,3380942⟩,
  ⟨3049399,3380907⟩,
  ⟨3049358,3380871⟩,
  ⟨3049317,3380836⟩,
  ⟨3049275,3380801⟩,
  ⟨3049234,3380766⟩,
  ⟨3049193,3380730⟩,
  ⟨3049152,3380695⟩,
  ⟨3049110,3380660⟩,
  ⟨3049069,3380625⟩,
  ⟨3049028,3380590⟩
]

theorem screenA121100Block15584_15616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15584 screenA121100Boundary15616 screenA121100Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15584 screenA121100Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15616_15648 : List CellEndpoint := [
  ⟨3048986,3380554⟩,
  ⟨3048945,3380519⟩,
  ⟨3048904,3380484⟩,
  ⟨3048863,3380449⟩,
  ⟨3048821,3380414⟩,
  ⟨3048780,3380379⟩,
  ⟨3048739,3380343⟩,
  ⟨3048697,3380308⟩,
  ⟨3048656,3380273⟩,
  ⟨3048615,3380238⟩,
  ⟨3048574,3380203⟩,
  ⟨3048532,3380167⟩,
  ⟨3048491,3380132⟩,
  ⟨3048450,3380097⟩,
  ⟨3048409,3380062⟩,
  ⟨3048367,3380027⟩,
  ⟨3048326,3379992⟩,
  ⟨3048285,3379956⟩,
  ⟨3048243,3379921⟩,
  ⟨3048202,3379886⟩,
  ⟨3048161,3379851⟩,
  ⟨3048120,3379816⟩,
  ⟨3048078,3379781⟩,
  ⟨3048037,3379746⟩,
  ⟨3047996,3379710⟩,
  ⟨3047955,3379675⟩,
  ⟨3047913,3379640⟩,
  ⟨3047872,3379605⟩,
  ⟨3047831,3379570⟩,
  ⟨3047790,3379535⟩,
  ⟨3047748,3379499⟩,
  ⟨3047707,3379464⟩
]

theorem screenA121100Block15616_15648 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15616 screenA121100Boundary15648 screenA121100Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15616 screenA121100Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15648_15680 : List CellEndpoint := [
  ⟨3047666,3379429⟩,
  ⟨3047625,3379394⟩,
  ⟨3047583,3379359⟩,
  ⟨3047542,3379324⟩,
  ⟨3047501,3379289⟩,
  ⟨3047460,3379254⟩,
  ⟨3047419,3379218⟩,
  ⟨3047377,3379183⟩,
  ⟨3047336,3379148⟩,
  ⟨3047295,3379113⟩,
  ⟨3047254,3379078⟩,
  ⟨3047212,3379043⟩,
  ⟨3047171,3379008⟩,
  ⟨3047130,3378973⟩,
  ⟨3047089,3378938⟩,
  ⟨3047048,3378902⟩,
  ⟨3047006,3378867⟩,
  ⟨3046965,3378832⟩,
  ⟨3046924,3378797⟩,
  ⟨3046883,3378762⟩,
  ⟨3046842,3378727⟩,
  ⟨3046800,3378692⟩,
  ⟨3046759,3378657⟩,
  ⟨3046718,3378622⟩,
  ⟨3046677,3378587⟩,
  ⟨3046636,3378551⟩,
  ⟨3046594,3378516⟩,
  ⟨3046553,3378481⟩,
  ⟨3046512,3378446⟩,
  ⟨3046471,3378411⟩,
  ⟨3046430,3378376⟩,
  ⟨3046388,3378341⟩
]

theorem screenA121100Block15648_15680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15648 screenA121100Boundary15680 screenA121100Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15648 screenA121100Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15680_15712 : List CellEndpoint := [
  ⟨3046347,3378306⟩,
  ⟨3046306,3378271⟩,
  ⟨3046265,3378236⟩,
  ⟨3046224,3378201⟩,
  ⟨3046183,3378166⟩,
  ⟨3046141,3378131⟩,
  ⟨3046100,3378096⟩,
  ⟨3046059,3378060⟩,
  ⟨3046018,3378025⟩,
  ⟨3045977,3377990⟩,
  ⟨3045936,3377955⟩,
  ⟨3045894,3377920⟩,
  ⟨3045853,3377885⟩,
  ⟨3045812,3377850⟩,
  ⟨3045771,3377815⟩,
  ⟨3045730,3377780⟩,
  ⟨3045689,3377745⟩,
  ⟨3045648,3377710⟩,
  ⟨3045606,3377675⟩,
  ⟨3045565,3377640⟩,
  ⟨3045524,3377605⟩,
  ⟨3045483,3377570⟩,
  ⟨3045442,3377535⟩,
  ⟨3045401,3377500⟩,
  ⟨3045360,3377465⟩,
  ⟨3045318,3377430⟩,
  ⟨3045277,3377395⟩,
  ⟨3045236,3377360⟩,
  ⟨3045195,3377325⟩,
  ⟨3045154,3377290⟩,
  ⟨3045113,3377255⟩,
  ⟨3045072,3377220⟩
]

theorem screenA121100Block15680_15712 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15680 screenA121100Boundary15712 screenA121100Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15680 screenA121100Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15712_15744 : List CellEndpoint := [
  ⟨3045031,3377185⟩,
  ⟨3044989,3377150⟩,
  ⟨3044948,3377115⟩,
  ⟨3044907,3377080⟩,
  ⟨3044866,3377045⟩,
  ⟨3044825,3377010⟩,
  ⟨3044784,3376975⟩,
  ⟨3044743,3376940⟩,
  ⟨3044702,3376905⟩,
  ⟨3044661,3376870⟩,
  ⟨3044619,3376835⟩,
  ⟨3044578,3376800⟩,
  ⟨3044537,3376765⟩,
  ⟨3044496,3376730⟩,
  ⟨3044455,3376695⟩,
  ⟨3044414,3376660⟩,
  ⟨3044373,3376625⟩,
  ⟨3044332,3376590⟩,
  ⟨3044291,3376555⟩,
  ⟨3044250,3376520⟩,
  ⟨3044209,3376485⟩,
  ⟨3044167,3376450⟩,
  ⟨3044126,3376415⟩,
  ⟨3044085,3376380⟩,
  ⟨3044044,3376345⟩,
  ⟨3044003,3376310⟩,
  ⟨3043962,3376275⟩,
  ⟨3043921,3376240⟩,
  ⟨3043880,3376205⟩,
  ⟨3043839,3376170⟩,
  ⟨3043798,3376135⟩,
  ⟨3043757,3376100⟩
]

theorem screenA121100Block15712_15744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15712 screenA121100Boundary15744 screenA121100Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15712 screenA121100Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15744_15776 : List CellEndpoint := [
  ⟨3043716,3376065⟩,
  ⟨3043675,3376030⟩,
  ⟨3043634,3375995⟩,
  ⟨3043593,3375960⟩,
  ⟨3043552,3375925⟩,
  ⟨3043510,3375890⟩,
  ⟨3043469,3375856⟩,
  ⟨3043428,3375821⟩,
  ⟨3043387,3375786⟩,
  ⟨3043346,3375751⟩,
  ⟨3043305,3375716⟩,
  ⟨3043264,3375681⟩,
  ⟨3043223,3375646⟩,
  ⟨3043182,3375611⟩,
  ⟨3043141,3375576⟩,
  ⟨3043100,3375541⟩,
  ⟨3043059,3375506⟩,
  ⟨3043018,3375471⟩,
  ⟨3042977,3375436⟩,
  ⟨3042936,3375402⟩,
  ⟨3042895,3375367⟩,
  ⟨3042854,3375332⟩,
  ⟨3042813,3375297⟩,
  ⟨3042772,3375262⟩,
  ⟨3042731,3375227⟩,
  ⟨3042690,3375192⟩,
  ⟨3042649,3375157⟩,
  ⟨3042608,3375122⟩,
  ⟨3042567,3375087⟩,
  ⟨3042526,3375052⟩,
  ⟨3042485,3375018⟩,
  ⟨3042444,3374983⟩
]

theorem screenA121100Block15744_15776 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15744 screenA121100Boundary15776 screenA121100Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15744 screenA121100Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15776_15808 : List CellEndpoint := [
  ⟨3042403,3374948⟩,
  ⟨3042362,3374913⟩,
  ⟨3042321,3374878⟩,
  ⟨3042280,3374843⟩,
  ⟨3042239,3374808⟩,
  ⟨3042198,3374773⟩,
  ⟨3042157,3374738⟩,
  ⟨3042116,3374704⟩,
  ⟨3042075,3374669⟩,
  ⟨3042034,3374634⟩,
  ⟨3041993,3374599⟩,
  ⟨3041952,3374564⟩,
  ⟨3041911,3374529⟩,
  ⟨3041870,3374494⟩,
  ⟨3041829,3374460⟩,
  ⟨3041788,3374425⟩,
  ⟨3041747,3374390⟩,
  ⟨3041706,3374355⟩,
  ⟨3041665,3374320⟩,
  ⟨3041624,3374285⟩,
  ⟨3041583,3374250⟩,
  ⟨3041542,3374216⟩,
  ⟨3041501,3374181⟩,
  ⟨3041460,3374146⟩,
  ⟨3041419,3374111⟩,
  ⟨3041378,3374076⟩,
  ⟨3041337,3374041⟩,
  ⟨3041296,3374006⟩,
  ⟨3041255,3373972⟩,
  ⟨3041215,3373937⟩,
  ⟨3041174,3373902⟩,
  ⟨3041133,3373867⟩
]

theorem screenA121100Block15776_15808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15776 screenA121100Boundary15808 screenA121100Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15776 screenA121100Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15808_15840 : List CellEndpoint := [
  ⟨3041092,3373832⟩,
  ⟨3041051,3373797⟩,
  ⟨3041010,3373763⟩,
  ⟨3040969,3373728⟩,
  ⟨3040928,3373693⟩,
  ⟨3040887,3373658⟩,
  ⟨3040846,3373623⟩,
  ⟨3040805,3373589⟩,
  ⟨3040764,3373554⟩,
  ⟨3040723,3373519⟩,
  ⟨3040682,3373484⟩,
  ⟨3040641,3373449⟩,
  ⟨3040600,3373415⟩,
  ⟨3040559,3373380⟩,
  ⟨3040519,3373345⟩,
  ⟨3040478,3373310⟩,
  ⟨3040437,3373275⟩,
  ⟨3040396,3373240⟩,
  ⟨3040355,3373206⟩,
  ⟨3040314,3373171⟩,
  ⟨3040273,3373136⟩,
  ⟨3040232,3373101⟩,
  ⟨3040191,3373067⟩,
  ⟨3040150,3373032⟩,
  ⟨3040109,3372997⟩,
  ⟨3040069,3372962⟩,
  ⟨3040028,3372927⟩,
  ⟨3039987,3372893⟩,
  ⟨3039946,3372858⟩,
  ⟨3039905,3372823⟩,
  ⟨3039864,3372788⟩,
  ⟨3039823,3372754⟩
]

theorem screenA121100Block15808_15840 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15808 screenA121100Boundary15840 screenA121100Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15808 screenA121100Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15840_15872 : List CellEndpoint := [
  ⟨3039782,3372719⟩,
  ⟨3039741,3372684⟩,
  ⟨3039700,3372649⟩,
  ⟨3039660,3372614⟩,
  ⟨3039619,3372580⟩,
  ⟨3039578,3372545⟩,
  ⟨3039537,3372510⟩,
  ⟨3039496,3372475⟩,
  ⟨3039455,3372441⟩,
  ⟨3039414,3372406⟩,
  ⟨3039373,3372371⟩,
  ⟨3039333,3372336⟩,
  ⟨3039292,3372302⟩,
  ⟨3039251,3372267⟩,
  ⟨3039210,3372232⟩,
  ⟨3039169,3372197⟩,
  ⟨3039128,3372163⟩,
  ⟨3039087,3372128⟩,
  ⟨3039047,3372093⟩,
  ⟨3039006,3372059⟩,
  ⟨3038965,3372024⟩,
  ⟨3038924,3371989⟩,
  ⟨3038883,3371954⟩,
  ⟨3038842,3371920⟩,
  ⟨3038801,3371885⟩,
  ⟨3038761,3371850⟩,
  ⟨3038720,3371815⟩,
  ⟨3038679,3371781⟩,
  ⟨3038638,3371746⟩,
  ⟨3038597,3371711⟩,
  ⟨3038556,3371677⟩,
  ⟨3038516,3371642⟩
]

theorem screenA121100Block15840_15872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15840 screenA121100Boundary15872 screenA121100Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15840 screenA121100Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15360_15424 : List CellEndpoint := screenA121100Rows15360_15392++screenA121100Rows15392_15424
theorem screenA121100Block15360_15424 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary15424 screenA121100Rows15360_15424 :=
  screenA121100Block15360_15392.append screenA121100Block15392_15424

def screenA121100Rows15424_15488 : List CellEndpoint := screenA121100Rows15424_15456++screenA121100Rows15456_15488
theorem screenA121100Block15424_15488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15424 screenA121100Boundary15488 screenA121100Rows15424_15488 :=
  screenA121100Block15424_15456.append screenA121100Block15456_15488

def screenA121100Rows15360_15488 : List CellEndpoint := screenA121100Rows15360_15424++screenA121100Rows15424_15488
theorem screenA121100Block15360_15488 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary15488 screenA121100Rows15360_15488 :=
  screenA121100Block15360_15424.append screenA121100Block15424_15488

def screenA121100Rows15488_15552 : List CellEndpoint := screenA121100Rows15488_15520++screenA121100Rows15520_15552
theorem screenA121100Block15488_15552 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15488 screenA121100Boundary15552 screenA121100Rows15488_15552 :=
  screenA121100Block15488_15520.append screenA121100Block15520_15552

def screenA121100Rows15552_15616 : List CellEndpoint := screenA121100Rows15552_15584++screenA121100Rows15584_15616
theorem screenA121100Block15552_15616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15552 screenA121100Boundary15616 screenA121100Rows15552_15616 :=
  screenA121100Block15552_15584.append screenA121100Block15584_15616

def screenA121100Rows15488_15616 : List CellEndpoint := screenA121100Rows15488_15552++screenA121100Rows15552_15616
theorem screenA121100Block15488_15616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15488 screenA121100Boundary15616 screenA121100Rows15488_15616 :=
  screenA121100Block15488_15552.append screenA121100Block15552_15616

def screenA121100Rows15360_15616 : List CellEndpoint := screenA121100Rows15360_15488++screenA121100Rows15488_15616
theorem screenA121100Block15360_15616 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary15616 screenA121100Rows15360_15616 :=
  screenA121100Block15360_15488.append screenA121100Block15488_15616

def screenA121100Rows15616_15680 : List CellEndpoint := screenA121100Rows15616_15648++screenA121100Rows15648_15680
theorem screenA121100Block15616_15680 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15616 screenA121100Boundary15680 screenA121100Rows15616_15680 :=
  screenA121100Block15616_15648.append screenA121100Block15648_15680

def screenA121100Rows15680_15744 : List CellEndpoint := screenA121100Rows15680_15712++screenA121100Rows15712_15744
theorem screenA121100Block15680_15744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15680 screenA121100Boundary15744 screenA121100Rows15680_15744 :=
  screenA121100Block15680_15712.append screenA121100Block15712_15744

def screenA121100Rows15616_15744 : List CellEndpoint := screenA121100Rows15616_15680++screenA121100Rows15680_15744
theorem screenA121100Block15616_15744 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15616 screenA121100Boundary15744 screenA121100Rows15616_15744 :=
  screenA121100Block15616_15680.append screenA121100Block15680_15744

def screenA121100Rows15744_15808 : List CellEndpoint := screenA121100Rows15744_15776++screenA121100Rows15776_15808
theorem screenA121100Block15744_15808 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15744 screenA121100Boundary15808 screenA121100Rows15744_15808 :=
  screenA121100Block15744_15776.append screenA121100Block15776_15808

def screenA121100Rows15808_15872 : List CellEndpoint := screenA121100Rows15808_15840++screenA121100Rows15840_15872
theorem screenA121100Block15808_15872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15808 screenA121100Boundary15872 screenA121100Rows15808_15872 :=
  screenA121100Block15808_15840.append screenA121100Block15840_15872

def screenA121100Rows15744_15872 : List CellEndpoint := screenA121100Rows15744_15808++screenA121100Rows15808_15872
theorem screenA121100Block15744_15872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15744 screenA121100Boundary15872 screenA121100Rows15744_15872 :=
  screenA121100Block15744_15808.append screenA121100Block15808_15872

def screenA121100Rows15616_15872 : List CellEndpoint := screenA121100Rows15616_15744++screenA121100Rows15744_15872
theorem screenA121100Block15616_15872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15616 screenA121100Boundary15872 screenA121100Rows15616_15872 :=
  screenA121100Block15616_15744.append screenA121100Block15744_15872

def screenA121100Rows15360_15872 : List CellEndpoint := screenA121100Rows15360_15616++screenA121100Rows15616_15872
theorem screenA121100Block15360_15872 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15360 screenA121100Boundary15872 screenA121100Rows15360_15872 :=
  screenA121100Block15360_15616.append screenA121100Block15616_15872

end V8.RealModel.ScreenGrid
