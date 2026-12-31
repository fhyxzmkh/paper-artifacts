import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows14848_14880 : List CellEndpoint := [
  ⟨3496893,3786802⟩,
  ⟨3496856,3786769⟩,
  ⟨3496818,3786736⟩,
  ⟨3496781,3786702⟩,
  ⟨3496743,3786669⟩,
  ⟨3496706,3786635⟩,
  ⟨3496668,3786602⟩,
  ⟨3496631,3786568⟩,
  ⟨3496593,3786535⟩,
  ⟨3496555,3786501⟩,
  ⟨3496518,3786468⟩,
  ⟨3496480,3786434⟩,
  ⟨3496443,3786401⟩,
  ⟨3496405,3786367⟩,
  ⟨3496368,3786334⟩,
  ⟨3496330,3786300⟩,
  ⟨3496293,3786267⟩,
  ⟨3496255,3786234⟩,
  ⟨3496218,3786200⟩,
  ⟨3496180,3786167⟩,
  ⟨3496143,3786133⟩,
  ⟨3496105,3786100⟩,
  ⟨3496068,3786066⟩,
  ⟨3496030,3786033⟩,
  ⟨3495993,3785999⟩,
  ⟨3495955,3785966⟩,
  ⟨3495918,3785933⟩,
  ⟨3495880,3785899⟩,
  ⟨3495843,3785866⟩,
  ⟨3495805,3785832⟩,
  ⟨3495768,3785799⟩,
  ⟨3495730,3785765⟩
]

theorem screenA482200Block14848_14880 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14848 screenA482200Boundary14880 screenA482200Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14848 screenA482200Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14880_14912 : List CellEndpoint := [
  ⟨3495693,3785732⟩,
  ⟨3495655,3785699⟩,
  ⟨3495618,3785665⟩,
  ⟨3495580,3785632⟩,
  ⟨3495543,3785598⟩,
  ⟨3495505,3785565⟩,
  ⟨3495468,3785532⟩,
  ⟨3495430,3785498⟩,
  ⟨3495393,3785465⟩,
  ⟨3495355,3785431⟩,
  ⟨3495318,3785398⟩,
  ⟨3495280,3785365⟩,
  ⟨3495243,3785331⟩,
  ⟨3495205,3785298⟩,
  ⟨3495168,3785264⟩,
  ⟨3495130,3785231⟩,
  ⟨3495093,3785198⟩,
  ⟨3495055,3785164⟩,
  ⟨3495018,3785131⟩,
  ⟨3494980,3785097⟩,
  ⟨3494943,3785064⟩,
  ⟨3494906,3785031⟩,
  ⟨3494868,3784997⟩,
  ⟨3494831,3784964⟩,
  ⟨3494793,3784930⟩,
  ⟨3494756,3784897⟩,
  ⟨3494718,3784864⟩,
  ⟨3494681,3784830⟩,
  ⟨3494643,3784797⟩,
  ⟨3494606,3784764⟩,
  ⟨3494569,3784730⟩,
  ⟨3494531,3784697⟩
]

theorem screenA482200Block14880_14912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14880 screenA482200Boundary14912 screenA482200Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14880 screenA482200Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14912_14944 : List CellEndpoint := [
  ⟨3494494,3784664⟩,
  ⟨3494456,3784630⟩,
  ⟨3494419,3784597⟩,
  ⟨3494381,3784564⟩,
  ⟨3494344,3784530⟩,
  ⟨3494307,3784497⟩,
  ⟨3494269,3784463⟩,
  ⟨3494232,3784430⟩,
  ⟨3494194,3784397⟩,
  ⟨3494157,3784363⟩,
  ⟨3494119,3784330⟩,
  ⟨3494082,3784297⟩,
  ⟨3494045,3784263⟩,
  ⟨3494007,3784230⟩,
  ⟨3493970,3784197⟩,
  ⟨3493932,3784163⟩,
  ⟨3493895,3784130⟩,
  ⟨3493858,3784097⟩,
  ⟨3493820,3784063⟩,
  ⟨3493783,3784030⟩,
  ⟨3493745,3783997⟩,
  ⟨3493708,3783964⟩,
  ⟨3493671,3783930⟩,
  ⟨3493633,3783897⟩,
  ⟨3493596,3783864⟩,
  ⟨3493559,3783830⟩,
  ⟨3493521,3783797⟩,
  ⟨3493484,3783764⟩,
  ⟨3493446,3783730⟩,
  ⟨3493409,3783697⟩,
  ⟨3493372,3783664⟩,
  ⟨3493334,3783630⟩
]

theorem screenA482200Block14912_14944 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14912 screenA482200Boundary14944 screenA482200Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14912 screenA482200Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14944_14976 : List CellEndpoint := [
  ⟨3493297,3783597⟩,
  ⟨3493260,3783564⟩,
  ⟨3493222,3783531⟩,
  ⟨3493185,3783497⟩,
  ⟨3493147,3783464⟩,
  ⟨3493110,3783431⟩,
  ⟨3493073,3783397⟩,
  ⟨3493035,3783364⟩,
  ⟨3492998,3783331⟩,
  ⟨3492961,3783298⟩,
  ⟨3492923,3783264⟩,
  ⟨3492886,3783231⟩,
  ⟨3492849,3783198⟩,
  ⟨3492811,3783165⟩,
  ⟨3492774,3783131⟩,
  ⟨3492737,3783098⟩,
  ⟨3492699,3783065⟩,
  ⟨3492662,3783031⟩,
  ⟨3492625,3782998⟩,
  ⟨3492587,3782965⟩,
  ⟨3492550,3782932⟩,
  ⟨3492513,3782898⟩,
  ⟨3492475,3782865⟩,
  ⟨3492438,3782832⟩,
  ⟨3492401,3782799⟩,
  ⟨3492363,3782765⟩,
  ⟨3492326,3782732⟩,
  ⟨3492289,3782699⟩,
  ⟨3492251,3782666⟩,
  ⟨3492214,3782632⟩,
  ⟨3492177,3782599⟩,
  ⟨3492140,3782566⟩
]

theorem screenA482200Block14944_14976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14944 screenA482200Boundary14976 screenA482200Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14944 screenA482200Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14976_15008 : List CellEndpoint := [
  ⟨3492102,3782533⟩,
  ⟨3492065,3782500⟩,
  ⟨3492028,3782466⟩,
  ⟨3491990,3782433⟩,
  ⟨3491953,3782400⟩,
  ⟨3491916,3782367⟩,
  ⟨3491878,3782333⟩,
  ⟨3491841,3782300⟩,
  ⟨3491804,3782267⟩,
  ⟨3491767,3782234⟩,
  ⟨3491729,3782201⟩,
  ⟨3491692,3782167⟩,
  ⟨3491655,3782134⟩,
  ⟨3491617,3782101⟩,
  ⟨3491580,3782068⟩,
  ⟨3491543,3782035⟩,
  ⟨3491506,3782001⟩,
  ⟨3491468,3781968⟩,
  ⟨3491431,3781935⟩,
  ⟨3491394,3781902⟩,
  ⟨3491356,3781869⟩,
  ⟨3491319,3781835⟩,
  ⟨3491282,3781802⟩,
  ⟨3491245,3781769⟩,
  ⟨3491207,3781736⟩,
  ⟨3491170,3781703⟩,
  ⟨3491133,3781669⟩,
  ⟨3491096,3781636⟩,
  ⟨3491058,3781603⟩,
  ⟨3491021,3781570⟩,
  ⟨3490984,3781537⟩,
  ⟨3490947,3781504⟩
]

theorem screenA482200Block14976_15008 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14976 screenA482200Boundary15008 screenA482200Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14976 screenA482200Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15008_15040 : List CellEndpoint := [
  ⟨3490909,3781470⟩,
  ⟨3490872,3781437⟩,
  ⟨3490835,3781404⟩,
  ⟨3490798,3781371⟩,
  ⟨3490760,3781338⟩,
  ⟨3490723,3781305⟩,
  ⟨3490686,3781271⟩,
  ⟨3490649,3781238⟩,
  ⟨3490611,3781205⟩,
  ⟨3490574,3781172⟩,
  ⟨3490537,3781139⟩,
  ⟨3490500,3781106⟩,
  ⟨3490462,3781072⟩,
  ⟨3490425,3781039⟩,
  ⟨3490388,3781006⟩,
  ⟨3490351,3780973⟩,
  ⟨3490314,3780940⟩,
  ⟨3490276,3780907⟩,
  ⟨3490239,3780874⟩,
  ⟨3490202,3780841⟩,
  ⟨3490165,3780807⟩,
  ⟨3490128,3780774⟩,
  ⟨3490090,3780741⟩,
  ⟨3490053,3780708⟩,
  ⟨3490016,3780675⟩,
  ⟨3489979,3780642⟩,
  ⟨3489941,3780609⟩,
  ⟨3489904,3780576⟩,
  ⟨3489867,3780542⟩,
  ⟨3489830,3780509⟩,
  ⟨3489793,3780476⟩,
  ⟨3489756,3780443⟩
]

theorem screenA482200Block15008_15040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15008 screenA482200Boundary15040 screenA482200Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15008 screenA482200Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15040_15072 : List CellEndpoint := [
  ⟨3489718,3780410⟩,
  ⟨3489681,3780377⟩,
  ⟨3489644,3780344⟩,
  ⟨3489607,3780311⟩,
  ⟨3489570,3780278⟩,
  ⟨3489532,3780244⟩,
  ⟨3489495,3780211⟩,
  ⟨3489458,3780178⟩,
  ⟨3489421,3780145⟩,
  ⟨3489384,3780112⟩,
  ⟨3489347,3780079⟩,
  ⟨3489309,3780046⟩,
  ⟨3489272,3780013⟩,
  ⟨3489235,3779980⟩,
  ⟨3489198,3779947⟩,
  ⟨3489161,3779914⟩,
  ⟨3489124,3779881⟩,
  ⟨3489086,3779847⟩,
  ⟨3489049,3779814⟩,
  ⟨3489012,3779781⟩,
  ⟨3488975,3779748⟩,
  ⟨3488938,3779715⟩,
  ⟨3488901,3779682⟩,
  ⟨3488864,3779649⟩,
  ⟨3488826,3779616⟩,
  ⟨3488789,3779583⟩,
  ⟨3488752,3779550⟩,
  ⟨3488715,3779517⟩,
  ⟨3488678,3779484⟩,
  ⟨3488641,3779451⟩,
  ⟨3488604,3779418⟩,
  ⟨3488566,3779385⟩
]

theorem screenA482200Block15040_15072 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15040 screenA482200Boundary15072 screenA482200Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15040 screenA482200Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15072_15104 : List CellEndpoint := [
  ⟨3488529,3779352⟩,
  ⟨3488492,3779319⟩,
  ⟨3488455,3779285⟩,
  ⟨3488418,3779252⟩,
  ⟨3488381,3779219⟩,
  ⟨3488344,3779186⟩,
  ⟨3488307,3779153⟩,
  ⟨3488270,3779120⟩,
  ⟨3488232,3779087⟩,
  ⟨3488195,3779054⟩,
  ⟨3488158,3779021⟩,
  ⟨3488121,3778988⟩,
  ⟨3488084,3778955⟩,
  ⟨3488047,3778922⟩,
  ⟨3488010,3778889⟩,
  ⟨3487973,3778856⟩,
  ⟨3487936,3778823⟩,
  ⟨3487899,3778790⟩,
  ⟨3487861,3778757⟩,
  ⟨3487824,3778724⟩,
  ⟨3487787,3778691⟩,
  ⟨3487750,3778658⟩,
  ⟨3487713,3778625⟩,
  ⟨3487676,3778592⟩,
  ⟨3487639,3778559⟩,
  ⟨3487602,3778526⟩,
  ⟨3487565,3778493⟩,
  ⟨3487528,3778460⟩,
  ⟨3487491,3778427⟩,
  ⟨3487454,3778394⟩,
  ⟨3487417,3778361⟩,
  ⟨3487379,3778328⟩
]

theorem screenA482200Block15072_15104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15072 screenA482200Boundary15104 screenA482200Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15072 screenA482200Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15104_15136 : List CellEndpoint := [
  ⟨3487342,3778295⟩,
  ⟨3487305,3778262⟩,
  ⟨3487268,3778229⟩,
  ⟨3487231,3778196⟩,
  ⟨3487194,3778163⟩,
  ⟨3487157,3778130⟩,
  ⟨3487120,3778097⟩,
  ⟨3487083,3778064⟩,
  ⟨3487046,3778031⟩,
  ⟨3487009,3777998⟩,
  ⟨3486972,3777965⟩,
  ⟨3486935,3777932⟩,
  ⟨3486898,3777899⟩,
  ⟨3486861,3777867⟩,
  ⟨3486824,3777834⟩,
  ⟨3486787,3777801⟩,
  ⟨3486750,3777768⟩,
  ⟨3486713,3777735⟩,
  ⟨3486676,3777702⟩,
  ⟨3486639,3777669⟩,
  ⟨3486602,3777636⟩,
  ⟨3486565,3777603⟩,
  ⟨3486528,3777570⟩,
  ⟨3486490,3777537⟩,
  ⟨3486453,3777504⟩,
  ⟨3486416,3777471⟩,
  ⟨3486379,3777438⟩,
  ⟨3486342,3777405⟩,
  ⟨3486305,3777372⟩,
  ⟨3486268,3777339⟩,
  ⟨3486231,3777307⟩,
  ⟨3486194,3777274⟩
]

theorem screenA482200Block15104_15136 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15104 screenA482200Boundary15136 screenA482200Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15104 screenA482200Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15136_15168 : List CellEndpoint := [
  ⟨3486157,3777241⟩,
  ⟨3486120,3777208⟩,
  ⟨3486083,3777175⟩,
  ⟨3486046,3777142⟩,
  ⟨3486009,3777109⟩,
  ⟨3485972,3777076⟩,
  ⟨3485935,3777043⟩,
  ⟨3485898,3777010⟩,
  ⟨3485861,3776977⟩,
  ⟨3485825,3776944⟩,
  ⟨3485788,3776912⟩,
  ⟨3485751,3776879⟩,
  ⟨3485714,3776846⟩,
  ⟨3485677,3776813⟩,
  ⟨3485640,3776780⟩,
  ⟨3485603,3776747⟩,
  ⟨3485566,3776714⟩,
  ⟨3485529,3776681⟩,
  ⟨3485492,3776648⟩,
  ⟨3485455,3776616⟩,
  ⟨3485418,3776583⟩,
  ⟨3485381,3776550⟩,
  ⟨3485344,3776517⟩,
  ⟨3485307,3776484⟩,
  ⟨3485270,3776451⟩,
  ⟨3485233,3776418⟩,
  ⟨3485196,3776385⟩,
  ⟨3485159,3776352⟩,
  ⟨3485122,3776320⟩,
  ⟨3485085,3776287⟩,
  ⟨3485048,3776254⟩,
  ⟨3485011,3776221⟩
]

theorem screenA482200Block15136_15168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15136 screenA482200Boundary15168 screenA482200Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15136 screenA482200Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15168_15200 : List CellEndpoint := [
  ⟨3484974,3776188⟩,
  ⟨3484937,3776155⟩,
  ⟨3484900,3776122⟩,
  ⟨3484864,3776090⟩,
  ⟨3484827,3776057⟩,
  ⟨3484790,3776024⟩,
  ⟨3484753,3775991⟩,
  ⟨3484716,3775958⟩,
  ⟨3484679,3775925⟩,
  ⟨3484642,3775893⟩,
  ⟨3484605,3775860⟩,
  ⟨3484568,3775827⟩,
  ⟨3484531,3775794⟩,
  ⟨3484494,3775761⟩,
  ⟨3484457,3775728⟩,
  ⟨3484420,3775695⟩,
  ⟨3484383,3775663⟩,
  ⟨3484347,3775630⟩,
  ⟨3484310,3775597⟩,
  ⟨3484273,3775564⟩,
  ⟨3484236,3775531⟩,
  ⟨3484199,3775499⟩,
  ⟨3484162,3775466⟩,
  ⟨3484125,3775433⟩,
  ⟨3484088,3775400⟩,
  ⟨3484051,3775367⟩,
  ⟨3484014,3775334⟩,
  ⟨3483978,3775302⟩,
  ⟨3483941,3775269⟩,
  ⟨3483904,3775236⟩,
  ⟨3483867,3775203⟩,
  ⟨3483830,3775170⟩
]

theorem screenA482200Block15168_15200 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15168 screenA482200Boundary15200 screenA482200Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15168 screenA482200Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15200_15232 : List CellEndpoint := [
  ⟨3483793,3775138⟩,
  ⟨3483756,3775105⟩,
  ⟨3483719,3775072⟩,
  ⟨3483682,3775039⟩,
  ⟨3483646,3775006⟩,
  ⟨3483609,3774974⟩,
  ⟨3483572,3774941⟩,
  ⟨3483535,3774908⟩,
  ⟨3483498,3774875⟩,
  ⟨3483461,3774843⟩,
  ⟨3483424,3774810⟩,
  ⟨3483387,3774777⟩,
  ⟨3483351,3774744⟩,
  ⟨3483314,3774711⟩,
  ⟨3483277,3774679⟩,
  ⟨3483240,3774646⟩,
  ⟨3483203,3774613⟩,
  ⟨3483166,3774580⟩,
  ⟨3483129,3774548⟩,
  ⟨3483093,3774515⟩,
  ⟨3483056,3774482⟩,
  ⟨3483019,3774449⟩,
  ⟨3482982,3774417⟩,
  ⟨3482945,3774384⟩,
  ⟨3482908,3774351⟩,
  ⟨3482872,3774318⟩,
  ⟨3482835,3774286⟩,
  ⟨3482798,3774253⟩,
  ⟨3482761,3774220⟩,
  ⟨3482724,3774187⟩,
  ⟨3482687,3774155⟩,
  ⟨3482651,3774122⟩
]

theorem screenA482200Block15200_15232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15200 screenA482200Boundary15232 screenA482200Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15200 screenA482200Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15232_15264 : List CellEndpoint := [
  ⟨3482614,3774089⟩,
  ⟨3482577,3774056⟩,
  ⟨3482540,3774024⟩,
  ⟨3482503,3773991⟩,
  ⟨3482466,3773958⟩,
  ⟨3482430,3773925⟩,
  ⟨3482393,3773893⟩,
  ⟨3482356,3773860⟩,
  ⟨3482319,3773827⟩,
  ⟨3482282,3773794⟩,
  ⟨3482246,3773762⟩,
  ⟨3482209,3773729⟩,
  ⟨3482172,3773696⟩,
  ⟨3482135,3773664⟩,
  ⟨3482098,3773631⟩,
  ⟨3482062,3773598⟩,
  ⟨3482025,3773565⟩,
  ⟨3481988,3773533⟩,
  ⟨3481951,3773500⟩,
  ⟨3481914,3773467⟩,
  ⟨3481878,3773435⟩,
  ⟨3481841,3773402⟩,
  ⟨3481804,3773369⟩,
  ⟨3481767,3773337⟩,
  ⟨3481730,3773304⟩,
  ⟨3481694,3773271⟩,
  ⟨3481657,3773239⟩,
  ⟨3481620,3773206⟩,
  ⟨3481583,3773173⟩,
  ⟨3481547,3773140⟩,
  ⟨3481510,3773108⟩,
  ⟨3481473,3773075⟩
]

theorem screenA482200Block15232_15264 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15232 screenA482200Boundary15264 screenA482200Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15232 screenA482200Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15264_15296 : List CellEndpoint := [
  ⟨3481436,3773042⟩,
  ⟨3481400,3773010⟩,
  ⟨3481363,3772977⟩,
  ⟨3481326,3772944⟩,
  ⟨3481289,3772912⟩,
  ⟨3481253,3772879⟩,
  ⟨3481216,3772846⟩,
  ⟨3481179,3772814⟩,
  ⟨3481142,3772781⟩,
  ⟨3481106,3772748⟩,
  ⟨3481069,3772716⟩,
  ⟨3481032,3772683⟩,
  ⟨3480995,3772650⟩,
  ⟨3480959,3772618⟩,
  ⟨3480922,3772585⟩,
  ⟨3480885,3772552⟩,
  ⟨3480848,3772520⟩,
  ⟨3480812,3772487⟩,
  ⟨3480775,3772455⟩,
  ⟨3480738,3772422⟩,
  ⟨3480701,3772389⟩,
  ⟨3480665,3772357⟩,
  ⟨3480628,3772324⟩,
  ⟨3480591,3772291⟩,
  ⟨3480555,3772259⟩,
  ⟨3480518,3772226⟩,
  ⟨3480481,3772193⟩,
  ⟨3480444,3772161⟩,
  ⟨3480408,3772128⟩,
  ⟨3480371,3772096⟩,
  ⟨3480334,3772063⟩,
  ⟨3480298,3772030⟩
]

theorem screenA482200Block15264_15296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15264 screenA482200Boundary15296 screenA482200Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15264 screenA482200Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15296_15328 : List CellEndpoint := [
  ⟨3480261,3771998⟩,
  ⟨3480224,3771965⟩,
  ⟨3480187,3771932⟩,
  ⟨3480151,3771900⟩,
  ⟨3480114,3771867⟩,
  ⟨3480077,3771835⟩,
  ⟨3480041,3771802⟩,
  ⟨3480004,3771769⟩,
  ⟨3479967,3771737⟩,
  ⟨3479931,3771704⟩,
  ⟨3479894,3771672⟩,
  ⟨3479857,3771639⟩,
  ⟨3479821,3771606⟩,
  ⟨3479784,3771574⟩,
  ⟨3479747,3771541⟩,
  ⟨3479711,3771509⟩,
  ⟨3479674,3771476⟩,
  ⟨3479637,3771443⟩,
  ⟨3479601,3771411⟩,
  ⟨3479564,3771378⟩,
  ⟨3479527,3771346⟩,
  ⟨3479491,3771313⟩,
  ⟨3479454,3771281⟩,
  ⟨3479417,3771248⟩,
  ⟨3479381,3771215⟩,
  ⟨3479344,3771183⟩,
  ⟨3479307,3771150⟩,
  ⟨3479271,3771118⟩,
  ⟨3479234,3771085⟩,
  ⟨3479197,3771053⟩,
  ⟨3479161,3771020⟩,
  ⟨3479124,3770987⟩
]

theorem screenA482200Block15296_15328 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15296 screenA482200Boundary15328 screenA482200Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15296 screenA482200Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows15328_15360 : List CellEndpoint := [
  ⟨3479087,3770955⟩,
  ⟨3479051,3770922⟩,
  ⟨3479014,3770890⟩,
  ⟨3478977,3770857⟩,
  ⟨3478941,3770825⟩,
  ⟨3478904,3770792⟩,
  ⟨3478868,3770760⟩,
  ⟨3478831,3770727⟩,
  ⟨3478794,3770695⟩,
  ⟨3478758,3770662⟩,
  ⟨3478721,3770629⟩,
  ⟨3478684,3770597⟩,
  ⟨3478648,3770564⟩,
  ⟨3478611,3770532⟩,
  ⟨3478574,3770499⟩,
  ⟨3478538,3770467⟩,
  ⟨3478501,3770434⟩,
  ⟨3478465,3770402⟩,
  ⟨3478428,3770369⟩,
  ⟨3478391,3770337⟩,
  ⟨3478355,3770304⟩,
  ⟨3478318,3770272⟩,
  ⟨3478282,3770239⟩,
  ⟨3478245,3770207⟩,
  ⟨3478208,3770174⟩,
  ⟨3478172,3770142⟩,
  ⟨3478135,3770109⟩,
  ⟨3478099,3770077⟩,
  ⟨3478062,3770044⟩,
  ⟨3478025,3770012⟩,
  ⟨3477989,3769979⟩,
  ⟨3477952,3769947⟩
]

theorem screenA482200Block15328_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15328 screenA482200Boundary15360 screenA482200Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 15328 screenA482200Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14848_14912 : List CellEndpoint := screenA482200Rows14848_14880++screenA482200Rows14880_14912
theorem screenA482200Block14848_14912 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14848 screenA482200Boundary14912 screenA482200Rows14848_14912 :=
  screenA482200Block14848_14880.append screenA482200Block14880_14912

def screenA482200Rows14912_14976 : List CellEndpoint := screenA482200Rows14912_14944++screenA482200Rows14944_14976
theorem screenA482200Block14912_14976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14912 screenA482200Boundary14976 screenA482200Rows14912_14976 :=
  screenA482200Block14912_14944.append screenA482200Block14944_14976

def screenA482200Rows14848_14976 : List CellEndpoint := screenA482200Rows14848_14912++screenA482200Rows14912_14976
theorem screenA482200Block14848_14976 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14848 screenA482200Boundary14976 screenA482200Rows14848_14976 :=
  screenA482200Block14848_14912.append screenA482200Block14912_14976

def screenA482200Rows14976_15040 : List CellEndpoint := screenA482200Rows14976_15008++screenA482200Rows15008_15040
theorem screenA482200Block14976_15040 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14976 screenA482200Boundary15040 screenA482200Rows14976_15040 :=
  screenA482200Block14976_15008.append screenA482200Block15008_15040

def screenA482200Rows15040_15104 : List CellEndpoint := screenA482200Rows15040_15072++screenA482200Rows15072_15104
theorem screenA482200Block15040_15104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15040 screenA482200Boundary15104 screenA482200Rows15040_15104 :=
  screenA482200Block15040_15072.append screenA482200Block15072_15104

def screenA482200Rows14976_15104 : List CellEndpoint := screenA482200Rows14976_15040++screenA482200Rows15040_15104
theorem screenA482200Block14976_15104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14976 screenA482200Boundary15104 screenA482200Rows14976_15104 :=
  screenA482200Block14976_15040.append screenA482200Block15040_15104

def screenA482200Rows14848_15104 : List CellEndpoint := screenA482200Rows14848_14976++screenA482200Rows14976_15104
theorem screenA482200Block14848_15104 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14848 screenA482200Boundary15104 screenA482200Rows14848_15104 :=
  screenA482200Block14848_14976.append screenA482200Block14976_15104

def screenA482200Rows15104_15168 : List CellEndpoint := screenA482200Rows15104_15136++screenA482200Rows15136_15168
theorem screenA482200Block15104_15168 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15104 screenA482200Boundary15168 screenA482200Rows15104_15168 :=
  screenA482200Block15104_15136.append screenA482200Block15136_15168

def screenA482200Rows15168_15232 : List CellEndpoint := screenA482200Rows15168_15200++screenA482200Rows15200_15232
theorem screenA482200Block15168_15232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15168 screenA482200Boundary15232 screenA482200Rows15168_15232 :=
  screenA482200Block15168_15200.append screenA482200Block15200_15232

def screenA482200Rows15104_15232 : List CellEndpoint := screenA482200Rows15104_15168++screenA482200Rows15168_15232
theorem screenA482200Block15104_15232 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15104 screenA482200Boundary15232 screenA482200Rows15104_15232 :=
  screenA482200Block15104_15168.append screenA482200Block15168_15232

def screenA482200Rows15232_15296 : List CellEndpoint := screenA482200Rows15232_15264++screenA482200Rows15264_15296
theorem screenA482200Block15232_15296 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15232 screenA482200Boundary15296 screenA482200Rows15232_15296 :=
  screenA482200Block15232_15264.append screenA482200Block15264_15296

def screenA482200Rows15296_15360 : List CellEndpoint := screenA482200Rows15296_15328++screenA482200Rows15328_15360
theorem screenA482200Block15296_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15296 screenA482200Boundary15360 screenA482200Rows15296_15360 :=
  screenA482200Block15296_15328.append screenA482200Block15328_15360

def screenA482200Rows15232_15360 : List CellEndpoint := screenA482200Rows15232_15296++screenA482200Rows15296_15360
theorem screenA482200Block15232_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15232 screenA482200Boundary15360 screenA482200Rows15232_15360 :=
  screenA482200Block15232_15296.append screenA482200Block15296_15360

def screenA482200Rows15104_15360 : List CellEndpoint := screenA482200Rows15104_15232++screenA482200Rows15232_15360
theorem screenA482200Block15104_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary15104 screenA482200Boundary15360 screenA482200Rows15104_15360 :=
  screenA482200Block15104_15232.append screenA482200Block15232_15360

def screenA482200Rows14848_15360 : List CellEndpoint := screenA482200Rows14848_15104++screenA482200Rows15104_15360
theorem screenA482200Block14848_15360 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14848 screenA482200Boundary15360 screenA482200Rows14848_15360 :=
  screenA482200Block14848_15104.append screenA482200Block15104_15360

end V8.RealModel.ScreenGrid
