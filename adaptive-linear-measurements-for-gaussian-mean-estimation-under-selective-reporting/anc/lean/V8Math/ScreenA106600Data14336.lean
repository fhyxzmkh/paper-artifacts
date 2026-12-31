import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows14336_14368 : List CellEndpoint := [
  ⟨3061942,3388689⟩,
  ⟨3061898,3388651⟩,
  ⟨3061853,3388613⟩,
  ⟨3061809,3388574⟩,
  ⟨3061765,3388536⟩,
  ⟨3061720,3388498⟩,
  ⟨3061676,3388460⟩,
  ⟨3061632,3388421⟩,
  ⟨3061588,3388383⟩,
  ⟨3061543,3388345⟩,
  ⟨3061499,3388307⟩,
  ⟨3061455,3388269⟩,
  ⟨3061410,3388230⟩,
  ⟨3061366,3388192⟩,
  ⟨3061322,3388154⟩,
  ⟨3061277,3388116⟩,
  ⟨3061233,3388077⟩,
  ⟨3061189,3388039⟩,
  ⟨3061145,3388001⟩,
  ⟨3061100,3387963⟩,
  ⟨3061056,3387925⟩,
  ⟨3061012,3387886⟩,
  ⟨3060967,3387848⟩,
  ⟨3060923,3387810⟩,
  ⟨3060879,3387772⟩,
  ⟨3060835,3387733⟩,
  ⟨3060790,3387695⟩,
  ⟨3060746,3387657⟩,
  ⟨3060702,3387619⟩,
  ⟨3060658,3387581⟩,
  ⟨3060613,3387543⟩,
  ⟨3060569,3387504⟩
]

theorem screenA106600Block14336_14368 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary14368 screenA106600Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14336 screenA106600Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14368_14400 : List CellEndpoint := [
  ⟨3060525,3387466⟩,
  ⟨3060481,3387428⟩,
  ⟨3060436,3387390⟩,
  ⟨3060392,3387352⟩,
  ⟨3060348,3387313⟩,
  ⟨3060304,3387275⟩,
  ⟨3060259,3387237⟩,
  ⟨3060215,3387199⟩,
  ⟨3060171,3387161⟩,
  ⟨3060127,3387123⟩,
  ⟨3060082,3387084⟩,
  ⟨3060038,3387046⟩,
  ⟨3059994,3387008⟩,
  ⟨3059950,3386970⟩,
  ⟨3059906,3386932⟩,
  ⟨3059861,3386894⟩,
  ⟨3059817,3386855⟩,
  ⟨3059773,3386817⟩,
  ⟨3059729,3386779⟩,
  ⟨3059684,3386741⟩,
  ⟨3059640,3386703⟩,
  ⟨3059596,3386665⟩,
  ⟨3059552,3386627⟩,
  ⟨3059508,3386589⟩,
  ⟨3059463,3386550⟩,
  ⟨3059419,3386512⟩,
  ⟨3059375,3386474⟩,
  ⟨3059331,3386436⟩,
  ⟨3059287,3386398⟩,
  ⟨3059243,3386360⟩,
  ⟨3059198,3386322⟩,
  ⟨3059154,3386284⟩
]

theorem screenA106600Block14368_14400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14368 screenA106600Boundary14400 screenA106600Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14368 screenA106600Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14400_14432 : List CellEndpoint := [
  ⟨3059110,3386245⟩,
  ⟨3059066,3386207⟩,
  ⟨3059022,3386169⟩,
  ⟨3058977,3386131⟩,
  ⟨3058933,3386093⟩,
  ⟨3058889,3386055⟩,
  ⟨3058845,3386017⟩,
  ⟨3058801,3385979⟩,
  ⟨3058757,3385941⟩,
  ⟨3058712,3385902⟩,
  ⟨3058668,3385864⟩,
  ⟨3058624,3385826⟩,
  ⟨3058580,3385788⟩,
  ⟨3058536,3385750⟩,
  ⟨3058492,3385712⟩,
  ⟨3058447,3385674⟩,
  ⟨3058403,3385636⟩,
  ⟨3058359,3385598⟩,
  ⟨3058315,3385560⟩,
  ⟨3058271,3385522⟩,
  ⟨3058227,3385484⟩,
  ⟨3058183,3385446⟩,
  ⟨3058138,3385408⟩,
  ⟨3058094,3385369⟩,
  ⟨3058050,3385331⟩,
  ⟨3058006,3385293⟩,
  ⟨3057962,3385255⟩,
  ⟨3057918,3385217⟩,
  ⟨3057874,3385179⟩,
  ⟨3057830,3385141⟩,
  ⟨3057785,3385103⟩,
  ⟨3057741,3385065⟩
]

theorem screenA106600Block14400_14432 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14400 screenA106600Boundary14432 screenA106600Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14400 screenA106600Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14432_14464 : List CellEndpoint := [
  ⟨3057697,3385027⟩,
  ⟨3057653,3384989⟩,
  ⟨3057609,3384951⟩,
  ⟨3057565,3384913⟩,
  ⟨3057521,3384875⟩,
  ⟨3057477,3384837⟩,
  ⟨3057433,3384799⟩,
  ⟨3057388,3384761⟩,
  ⟨3057344,3384723⟩,
  ⟨3057300,3384685⟩,
  ⟨3057256,3384647⟩,
  ⟨3057212,3384609⟩,
  ⟨3057168,3384571⟩,
  ⟨3057124,3384533⟩,
  ⟨3057080,3384495⟩,
  ⟨3057036,3384457⟩,
  ⟨3056992,3384419⟩,
  ⟨3056948,3384381⟩,
  ⟨3056904,3384343⟩,
  ⟨3056859,3384305⟩,
  ⟨3056815,3384267⟩,
  ⟨3056771,3384229⟩,
  ⟨3056727,3384191⟩,
  ⟨3056683,3384153⟩,
  ⟨3056639,3384115⟩,
  ⟨3056595,3384077⟩,
  ⟨3056551,3384039⟩,
  ⟨3056507,3384001⟩,
  ⟨3056463,3383963⟩,
  ⟨3056419,3383925⟩,
  ⟨3056375,3383887⟩,
  ⟨3056331,3383849⟩
]

theorem screenA106600Block14432_14464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14432 screenA106600Boundary14464 screenA106600Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14432 screenA106600Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14464_14496 : List CellEndpoint := [
  ⟨3056287,3383811⟩,
  ⟨3056243,3383773⟩,
  ⟨3056199,3383735⟩,
  ⟨3056155,3383697⟩,
  ⟨3056110,3383659⟩,
  ⟨3056066,3383621⟩,
  ⟨3056022,3383583⟩,
  ⟨3055978,3383545⟩,
  ⟨3055934,3383507⟩,
  ⟨3055890,3383469⟩,
  ⟨3055846,3383431⟩,
  ⟨3055802,3383393⟩,
  ⟨3055758,3383355⟩,
  ⟨3055714,3383318⟩,
  ⟨3055670,3383280⟩,
  ⟨3055626,3383242⟩,
  ⟨3055582,3383204⟩,
  ⟨3055538,3383166⟩,
  ⟨3055494,3383128⟩,
  ⟨3055450,3383090⟩,
  ⟨3055406,3383052⟩,
  ⟨3055362,3383014⟩,
  ⟨3055318,3382976⟩,
  ⟨3055274,3382938⟩,
  ⟨3055230,3382900⟩,
  ⟨3055186,3382862⟩,
  ⟨3055142,3382825⟩,
  ⟨3055098,3382787⟩,
  ⟨3055054,3382749⟩,
  ⟨3055010,3382711⟩,
  ⟨3054966,3382673⟩,
  ⟨3054922,3382635⟩
]

theorem screenA106600Block14464_14496 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14464 screenA106600Boundary14496 screenA106600Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14464 screenA106600Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14496_14528 : List CellEndpoint := [
  ⟨3054878,3382597⟩,
  ⟨3054834,3382559⟩,
  ⟨3054790,3382521⟩,
  ⟨3054746,3382483⟩,
  ⟨3054702,3382446⟩,
  ⟨3054658,3382408⟩,
  ⟨3054615,3382370⟩,
  ⟨3054571,3382332⟩,
  ⟨3054527,3382294⟩,
  ⟨3054483,3382256⟩,
  ⟨3054439,3382218⟩,
  ⟨3054395,3382180⟩,
  ⟨3054351,3382143⟩,
  ⟨3054307,3382105⟩,
  ⟨3054263,3382067⟩,
  ⟨3054219,3382029⟩,
  ⟨3054175,3381991⟩,
  ⟨3054131,3381953⟩,
  ⟨3054087,3381915⟩,
  ⟨3054043,3381878⟩,
  ⟨3053999,3381840⟩,
  ⟨3053955,3381802⟩,
  ⟨3053911,3381764⟩,
  ⟨3053867,3381726⟩,
  ⟨3053824,3381688⟩,
  ⟨3053780,3381650⟩,
  ⟨3053736,3381613⟩,
  ⟨3053692,3381575⟩,
  ⟨3053648,3381537⟩,
  ⟨3053604,3381499⟩,
  ⟨3053560,3381461⟩,
  ⟨3053516,3381423⟩
]

theorem screenA106600Block14496_14528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14496 screenA106600Boundary14528 screenA106600Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14496 screenA106600Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14528_14560 : List CellEndpoint := [
  ⟨3053472,3381386⟩,
  ⟨3053428,3381348⟩,
  ⟨3053384,3381310⟩,
  ⟨3053341,3381272⟩,
  ⟨3053297,3381234⟩,
  ⟨3053253,3381197⟩,
  ⟨3053209,3381159⟩,
  ⟨3053165,3381121⟩,
  ⟨3053121,3381083⟩,
  ⟨3053077,3381045⟩,
  ⟨3053033,3381008⟩,
  ⟨3052989,3380970⟩,
  ⟨3052946,3380932⟩,
  ⟨3052902,3380894⟩,
  ⟨3052858,3380856⟩,
  ⟨3052814,3380819⟩,
  ⟨3052770,3380781⟩,
  ⟨3052726,3380743⟩,
  ⟨3052682,3380705⟩,
  ⟨3052638,3380667⟩,
  ⟨3052595,3380630⟩,
  ⟨3052551,3380592⟩,
  ⟨3052507,3380554⟩,
  ⟨3052463,3380516⟩,
  ⟨3052419,3380479⟩,
  ⟨3052375,3380441⟩,
  ⟨3052331,3380403⟩,
  ⟨3052288,3380365⟩,
  ⟨3052244,3380327⟩,
  ⟨3052200,3380290⟩,
  ⟨3052156,3380252⟩,
  ⟨3052112,3380214⟩
]

theorem screenA106600Block14528_14560 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14528 screenA106600Boundary14560 screenA106600Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14528 screenA106600Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14560_14592 : List CellEndpoint := [
  ⟨3052068,3380176⟩,
  ⟨3052025,3380139⟩,
  ⟨3051981,3380101⟩,
  ⟨3051937,3380063⟩,
  ⟨3051893,3380025⟩,
  ⟨3051849,3379988⟩,
  ⟨3051805,3379950⟩,
  ⟨3051762,3379912⟩,
  ⟨3051718,3379874⟩,
  ⟨3051674,3379837⟩,
  ⟨3051630,3379799⟩,
  ⟨3051586,3379761⟩,
  ⟨3051543,3379724⟩,
  ⟨3051499,3379686⟩,
  ⟨3051455,3379648⟩,
  ⟨3051411,3379610⟩,
  ⟨3051367,3379573⟩,
  ⟨3051323,3379535⟩,
  ⟨3051280,3379497⟩,
  ⟨3051236,3379460⟩,
  ⟨3051192,3379422⟩,
  ⟨3051148,3379384⟩,
  ⟨3051104,3379346⟩,
  ⟨3051061,3379309⟩,
  ⟨3051017,3379271⟩,
  ⟨3050973,3379233⟩,
  ⟨3050929,3379196⟩,
  ⟨3050885,3379158⟩,
  ⟨3050842,3379120⟩,
  ⟨3050798,3379083⟩,
  ⟨3050754,3379045⟩,
  ⟨3050710,3379007⟩
]

theorem screenA106600Block14560_14592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14560 screenA106600Boundary14592 screenA106600Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14560 screenA106600Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14592_14624 : List CellEndpoint := [
  ⟨3050667,3378970⟩,
  ⟨3050623,3378932⟩,
  ⟨3050579,3378894⟩,
  ⟨3050535,3378856⟩,
  ⟨3050492,3378819⟩,
  ⟨3050448,3378781⟩,
  ⟨3050404,3378743⟩,
  ⟨3050360,3378706⟩,
  ⟨3050316,3378668⟩,
  ⟨3050273,3378630⟩,
  ⟨3050229,3378593⟩,
  ⟨3050185,3378555⟩,
  ⟨3050141,3378517⟩,
  ⟨3050098,3378480⟩,
  ⟨3050054,3378442⟩,
  ⟨3050010,3378405⟩,
  ⟨3049966,3378367⟩,
  ⟨3049923,3378329⟩,
  ⟨3049879,3378292⟩,
  ⟨3049835,3378254⟩,
  ⟨3049792,3378216⟩,
  ⟨3049748,3378179⟩,
  ⟨3049704,3378141⟩,
  ⟨3049660,3378103⟩,
  ⟨3049617,3378066⟩,
  ⟨3049573,3378028⟩,
  ⟨3049529,3377991⟩,
  ⟨3049485,3377953⟩,
  ⟨3049442,3377915⟩,
  ⟨3049398,3377878⟩,
  ⟨3049354,3377840⟩,
  ⟨3049311,3377802⟩
]

theorem screenA106600Block14592_14624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14592 screenA106600Boundary14624 screenA106600Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14592 screenA106600Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14624_14656 : List CellEndpoint := [
  ⟨3049267,3377765⟩,
  ⟨3049223,3377727⟩,
  ⟨3049180,3377690⟩,
  ⟨3049136,3377652⟩,
  ⟨3049092,3377614⟩,
  ⟨3049048,3377577⟩,
  ⟨3049005,3377539⟩,
  ⟨3048961,3377502⟩,
  ⟨3048917,3377464⟩,
  ⟨3048874,3377426⟩,
  ⟨3048830,3377389⟩,
  ⟨3048786,3377351⟩,
  ⟨3048743,3377314⟩,
  ⟨3048699,3377276⟩,
  ⟨3048655,3377239⟩,
  ⟨3048612,3377201⟩,
  ⟨3048568,3377163⟩,
  ⟨3048524,3377126⟩,
  ⟨3048481,3377088⟩,
  ⟨3048437,3377051⟩,
  ⟨3048393,3377013⟩,
  ⟨3048350,3376976⟩,
  ⟨3048306,3376938⟩,
  ⟨3048262,3376900⟩,
  ⟨3048219,3376863⟩,
  ⟨3048175,3376825⟩,
  ⟨3048131,3376788⟩,
  ⟨3048088,3376750⟩,
  ⟨3048044,3376713⟩,
  ⟨3048000,3376675⟩,
  ⟨3047957,3376638⟩,
  ⟨3047913,3376600⟩
]

theorem screenA106600Block14624_14656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14624 screenA106600Boundary14656 screenA106600Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14624 screenA106600Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14656_14688 : List CellEndpoint := [
  ⟨3047869,3376562⟩,
  ⟨3047826,3376525⟩,
  ⟨3047782,3376487⟩,
  ⟨3047739,3376450⟩,
  ⟨3047695,3376412⟩,
  ⟨3047651,3376375⟩,
  ⟨3047608,3376337⟩,
  ⟨3047564,3376300⟩,
  ⟨3047520,3376262⟩,
  ⟨3047477,3376225⟩,
  ⟨3047433,3376187⟩,
  ⟨3047390,3376150⟩,
  ⟨3047346,3376112⟩,
  ⟨3047302,3376075⟩,
  ⟨3047259,3376037⟩,
  ⟨3047215,3376000⟩,
  ⟨3047172,3375962⟩,
  ⟨3047128,3375925⟩,
  ⟨3047084,3375887⟩,
  ⟨3047041,3375850⟩,
  ⟨3046997,3375812⟩,
  ⟨3046954,3375775⟩,
  ⟨3046910,3375737⟩,
  ⟨3046866,3375700⟩,
  ⟨3046823,3375662⟩,
  ⟨3046779,3375625⟩,
  ⟨3046736,3375587⟩,
  ⟨3046692,3375550⟩,
  ⟨3046649,3375512⟩,
  ⟨3046605,3375475⟩,
  ⟨3046561,3375437⟩,
  ⟨3046518,3375400⟩
]

theorem screenA106600Block14656_14688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14656 screenA106600Boundary14688 screenA106600Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14656 screenA106600Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14688_14720 : List CellEndpoint := [
  ⟨3046474,3375362⟩,
  ⟨3046431,3375325⟩,
  ⟨3046387,3375287⟩,
  ⟨3046344,3375250⟩,
  ⟨3046300,3375212⟩,
  ⟨3046256,3375175⟩,
  ⟨3046213,3375138⟩,
  ⟨3046169,3375100⟩,
  ⟨3046126,3375063⟩,
  ⟨3046082,3375025⟩,
  ⟨3046039,3374988⟩,
  ⟨3045995,3374950⟩,
  ⟨3045952,3374913⟩,
  ⟨3045908,3374875⟩,
  ⟨3045865,3374838⟩,
  ⟨3045821,3374801⟩,
  ⟨3045777,3374763⟩,
  ⟨3045734,3374726⟩,
  ⟨3045690,3374688⟩,
  ⟨3045647,3374651⟩,
  ⟨3045603,3374613⟩,
  ⟨3045560,3374576⟩,
  ⟨3045516,3374539⟩,
  ⟨3045473,3374501⟩,
  ⟨3045429,3374464⟩,
  ⟨3045386,3374426⟩,
  ⟨3045342,3374389⟩,
  ⟨3045299,3374351⟩,
  ⟨3045255,3374314⟩,
  ⟨3045212,3374277⟩,
  ⟨3045168,3374239⟩,
  ⟨3045125,3374202⟩
]

theorem screenA106600Block14688_14720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14688 screenA106600Boundary14720 screenA106600Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14688 screenA106600Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14720_14752 : List CellEndpoint := [
  ⟨3045081,3374164⟩,
  ⟨3045038,3374127⟩,
  ⟨3044994,3374090⟩,
  ⟨3044951,3374052⟩,
  ⟨3044907,3374015⟩,
  ⟨3044864,3373977⟩,
  ⟨3044820,3373940⟩,
  ⟨3044777,3373903⟩,
  ⟨3044733,3373865⟩,
  ⟨3044690,3373828⟩,
  ⟨3044646,3373791⟩,
  ⟨3044603,3373753⟩,
  ⟨3044559,3373716⟩,
  ⟨3044516,3373678⟩,
  ⟨3044472,3373641⟩,
  ⟨3044429,3373604⟩,
  ⟨3044385,3373566⟩,
  ⟨3044342,3373529⟩,
  ⟨3044298,3373492⟩,
  ⟨3044255,3373454⟩,
  ⟨3044211,3373417⟩,
  ⟨3044168,3373379⟩,
  ⟨3044125,3373342⟩,
  ⟨3044081,3373305⟩,
  ⟨3044038,3373267⟩,
  ⟨3043994,3373230⟩,
  ⟨3043951,3373193⟩,
  ⟨3043907,3373155⟩,
  ⟨3043864,3373118⟩,
  ⟨3043820,3373081⟩,
  ⟨3043777,3373043⟩,
  ⟨3043733,3373006⟩
]

theorem screenA106600Block14720_14752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14720 screenA106600Boundary14752 screenA106600Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14720 screenA106600Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14752_14784 : List CellEndpoint := [
  ⟨3043690,3372969⟩,
  ⟨3043647,3372931⟩,
  ⟨3043603,3372894⟩,
  ⟨3043560,3372857⟩,
  ⟨3043516,3372819⟩,
  ⟨3043473,3372782⟩,
  ⟨3043429,3372745⟩,
  ⟨3043386,3372707⟩,
  ⟨3043343,3372670⟩,
  ⟨3043299,3372633⟩,
  ⟨3043256,3372596⟩,
  ⟨3043212,3372558⟩,
  ⟨3043169,3372521⟩,
  ⟨3043125,3372484⟩,
  ⟨3043082,3372446⟩,
  ⟨3043039,3372409⟩,
  ⟨3042995,3372372⟩,
  ⟨3042952,3372334⟩,
  ⟨3042908,3372297⟩,
  ⟨3042865,3372260⟩,
  ⟨3042822,3372223⟩,
  ⟨3042778,3372185⟩,
  ⟨3042735,3372148⟩,
  ⟨3042691,3372111⟩,
  ⟨3042648,3372073⟩,
  ⟨3042605,3372036⟩,
  ⟨3042561,3371999⟩,
  ⟨3042518,3371962⟩,
  ⟨3042475,3371924⟩,
  ⟨3042431,3371887⟩,
  ⟨3042388,3371850⟩,
  ⟨3042344,3371813⟩
]

theorem screenA106600Block14752_14784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14752 screenA106600Boundary14784 screenA106600Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14752 screenA106600Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14784_14816 : List CellEndpoint := [
  ⟨3042301,3371775⟩,
  ⟨3042258,3371738⟩,
  ⟨3042214,3371701⟩,
  ⟨3042171,3371664⟩,
  ⟨3042128,3371626⟩,
  ⟨3042084,3371589⟩,
  ⟨3042041,3371552⟩,
  ⟨3041998,3371515⟩,
  ⟨3041954,3371477⟩,
  ⟨3041911,3371440⟩,
  ⟨3041867,3371403⟩,
  ⟨3041824,3371366⟩,
  ⟨3041781,3371328⟩,
  ⟨3041737,3371291⟩,
  ⟨3041694,3371254⟩,
  ⟨3041651,3371217⟩,
  ⟨3041607,3371179⟩,
  ⟨3041564,3371142⟩,
  ⟨3041521,3371105⟩,
  ⟨3041477,3371068⟩,
  ⟨3041434,3371030⟩,
  ⟨3041391,3370993⟩,
  ⟨3041347,3370956⟩,
  ⟨3041304,3370919⟩,
  ⟨3041261,3370882⟩,
  ⟨3041217,3370844⟩,
  ⟨3041174,3370807⟩,
  ⟨3041131,3370770⟩,
  ⟨3041088,3370733⟩,
  ⟨3041044,3370696⟩,
  ⟨3041001,3370658⟩,
  ⟨3040958,3370621⟩
]

theorem screenA106600Block14784_14816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14784 screenA106600Boundary14816 screenA106600Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14784 screenA106600Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14816_14848 : List CellEndpoint := [
  ⟨3040914,3370584⟩,
  ⟨3040871,3370547⟩,
  ⟨3040828,3370510⟩,
  ⟨3040784,3370472⟩,
  ⟨3040741,3370435⟩,
  ⟨3040698,3370398⟩,
  ⟨3040655,3370361⟩,
  ⟨3040611,3370324⟩,
  ⟨3040568,3370287⟩,
  ⟨3040525,3370249⟩,
  ⟨3040481,3370212⟩,
  ⟨3040438,3370175⟩,
  ⟨3040395,3370138⟩,
  ⟨3040351,3370101⟩,
  ⟨3040308,3370064⟩,
  ⟨3040265,3370026⟩,
  ⟨3040222,3369989⟩,
  ⟨3040178,3369952⟩,
  ⟨3040135,3369915⟩,
  ⟨3040092,3369878⟩,
  ⟨3040049,3369841⟩,
  ⟨3040005,3369803⟩,
  ⟨3039962,3369766⟩,
  ⟨3039919,3369729⟩,
  ⟨3039876,3369692⟩,
  ⟨3039832,3369655⟩,
  ⟨3039789,3369618⟩,
  ⟨3039746,3369581⟩,
  ⟨3039703,3369544⟩,
  ⟨3039659,3369506⟩,
  ⟨3039616,3369469⟩,
  ⟨3039573,3369432⟩
]

theorem screenA106600Block14816_14848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14816 screenA106600Boundary14848 screenA106600Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 14816 screenA106600Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows14336_14400 : List CellEndpoint := screenA106600Rows14336_14368++screenA106600Rows14368_14400
theorem screenA106600Block14336_14400 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary14400 screenA106600Rows14336_14400 :=
  screenA106600Block14336_14368.append screenA106600Block14368_14400

def screenA106600Rows14400_14464 : List CellEndpoint := screenA106600Rows14400_14432++screenA106600Rows14432_14464
theorem screenA106600Block14400_14464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14400 screenA106600Boundary14464 screenA106600Rows14400_14464 :=
  screenA106600Block14400_14432.append screenA106600Block14432_14464

def screenA106600Rows14336_14464 : List CellEndpoint := screenA106600Rows14336_14400++screenA106600Rows14400_14464
theorem screenA106600Block14336_14464 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary14464 screenA106600Rows14336_14464 :=
  screenA106600Block14336_14400.append screenA106600Block14400_14464

def screenA106600Rows14464_14528 : List CellEndpoint := screenA106600Rows14464_14496++screenA106600Rows14496_14528
theorem screenA106600Block14464_14528 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14464 screenA106600Boundary14528 screenA106600Rows14464_14528 :=
  screenA106600Block14464_14496.append screenA106600Block14496_14528

def screenA106600Rows14528_14592 : List CellEndpoint := screenA106600Rows14528_14560++screenA106600Rows14560_14592
theorem screenA106600Block14528_14592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14528 screenA106600Boundary14592 screenA106600Rows14528_14592 :=
  screenA106600Block14528_14560.append screenA106600Block14560_14592

def screenA106600Rows14464_14592 : List CellEndpoint := screenA106600Rows14464_14528++screenA106600Rows14528_14592
theorem screenA106600Block14464_14592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14464 screenA106600Boundary14592 screenA106600Rows14464_14592 :=
  screenA106600Block14464_14528.append screenA106600Block14528_14592

def screenA106600Rows14336_14592 : List CellEndpoint := screenA106600Rows14336_14464++screenA106600Rows14464_14592
theorem screenA106600Block14336_14592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary14592 screenA106600Rows14336_14592 :=
  screenA106600Block14336_14464.append screenA106600Block14464_14592

def screenA106600Rows14592_14656 : List CellEndpoint := screenA106600Rows14592_14624++screenA106600Rows14624_14656
theorem screenA106600Block14592_14656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14592 screenA106600Boundary14656 screenA106600Rows14592_14656 :=
  screenA106600Block14592_14624.append screenA106600Block14624_14656

def screenA106600Rows14656_14720 : List CellEndpoint := screenA106600Rows14656_14688++screenA106600Rows14688_14720
theorem screenA106600Block14656_14720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14656 screenA106600Boundary14720 screenA106600Rows14656_14720 :=
  screenA106600Block14656_14688.append screenA106600Block14688_14720

def screenA106600Rows14592_14720 : List CellEndpoint := screenA106600Rows14592_14656++screenA106600Rows14656_14720
theorem screenA106600Block14592_14720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14592 screenA106600Boundary14720 screenA106600Rows14592_14720 :=
  screenA106600Block14592_14656.append screenA106600Block14656_14720

def screenA106600Rows14720_14784 : List CellEndpoint := screenA106600Rows14720_14752++screenA106600Rows14752_14784
theorem screenA106600Block14720_14784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14720 screenA106600Boundary14784 screenA106600Rows14720_14784 :=
  screenA106600Block14720_14752.append screenA106600Block14752_14784

def screenA106600Rows14784_14848 : List CellEndpoint := screenA106600Rows14784_14816++screenA106600Rows14816_14848
theorem screenA106600Block14784_14848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14784 screenA106600Boundary14848 screenA106600Rows14784_14848 :=
  screenA106600Block14784_14816.append screenA106600Block14816_14848

def screenA106600Rows14720_14848 : List CellEndpoint := screenA106600Rows14720_14784++screenA106600Rows14784_14848
theorem screenA106600Block14720_14848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14720 screenA106600Boundary14848 screenA106600Rows14720_14848 :=
  screenA106600Block14720_14784.append screenA106600Block14784_14848

def screenA106600Rows14592_14848 : List CellEndpoint := screenA106600Rows14592_14720++screenA106600Rows14720_14848
theorem screenA106600Block14592_14848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14592 screenA106600Boundary14848 screenA106600Rows14592_14848 :=
  screenA106600Block14592_14720.append screenA106600Block14720_14848

def screenA106600Rows14336_14848 : List CellEndpoint := screenA106600Rows14336_14592++screenA106600Rows14592_14848
theorem screenA106600Block14336_14848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary14336 screenA106600Boundary14848 screenA106600Rows14336_14848 :=
  screenA106600Block14336_14592.append screenA106600Block14592_14848

end V8.RealModel.ScreenGrid
