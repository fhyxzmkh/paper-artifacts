import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows11264_11296 : List CellEndpoint := [
  ⟨3439038,3728769⟩,
  ⟨3438989,3728725⟩,
  ⟨3438940,3728680⟩,
  ⟨3438891,3728635⟩,
  ⟨3438842,3728590⟩,
  ⟨3438793,3728546⟩,
  ⟨3438743,3728501⟩,
  ⟨3438694,3728456⟩,
  ⟨3438645,3728412⟩,
  ⟨3438596,3728367⟩,
  ⟨3438547,3728322⟩,
  ⟨3438498,3728277⟩,
  ⟨3438448,3728233⟩,
  ⟨3438399,3728188⟩,
  ⟨3438350,3728143⟩,
  ⟨3438301,3728099⟩,
  ⟨3438252,3728054⟩,
  ⟨3438203,3728009⟩,
  ⟨3438154,3727964⟩,
  ⟨3438104,3727920⟩,
  ⟨3438055,3727875⟩,
  ⟨3438006,3727830⟩,
  ⟨3437957,3727786⟩,
  ⟨3437908,3727741⟩,
  ⟨3437859,3727696⟩,
  ⟨3437810,3727652⟩,
  ⟨3437761,3727607⟩,
  ⟨3437712,3727562⟩,
  ⟨3437662,3727518⟩,
  ⟨3437613,3727473⟩,
  ⟨3437564,3727428⟩,
  ⟨3437515,3727384⟩
]

theorem screenA230300Block11264_11296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary11296 screenA230300Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11264 screenA230300Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11296_11328 : List CellEndpoint := [
  ⟨3437466,3727339⟩,
  ⟨3437417,3727295⟩,
  ⟨3437368,3727250⟩,
  ⟨3437319,3727205⟩,
  ⟨3437270,3727161⟩,
  ⟨3437221,3727116⟩,
  ⟨3437172,3727071⟩,
  ⟨3437123,3727027⟩,
  ⟨3437074,3726982⟩,
  ⟨3437024,3726938⟩,
  ⟨3436975,3726893⟩,
  ⟨3436926,3726848⟩,
  ⟨3436877,3726804⟩,
  ⟨3436828,3726759⟩,
  ⟨3436779,3726715⟩,
  ⟨3436730,3726670⟩,
  ⟨3436681,3726625⟩,
  ⟨3436632,3726581⟩,
  ⟨3436583,3726536⟩,
  ⟨3436534,3726492⟩,
  ⟨3436485,3726447⟩,
  ⟨3436436,3726403⟩,
  ⟨3436387,3726358⟩,
  ⟨3436338,3726313⟩,
  ⟨3436289,3726269⟩,
  ⟨3436240,3726224⟩,
  ⟨3436191,3726180⟩,
  ⟨3436142,3726135⟩,
  ⟨3436093,3726091⟩,
  ⟨3436044,3726046⟩,
  ⟨3435995,3726002⟩,
  ⟨3435946,3725957⟩
]

theorem screenA230300Block11296_11328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11296 screenA230300Boundary11328 screenA230300Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11296 screenA230300Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11328_11360 : List CellEndpoint := [
  ⟨3435897,3725913⟩,
  ⟨3435848,3725868⟩,
  ⟨3435799,3725823⟩,
  ⟨3435750,3725779⟩,
  ⟨3435701,3725734⟩,
  ⟨3435652,3725690⟩,
  ⟨3435603,3725645⟩,
  ⟨3435554,3725601⟩,
  ⟨3435505,3725556⟩,
  ⟨3435457,3725512⟩,
  ⟨3435408,3725467⟩,
  ⟨3435359,3725423⟩,
  ⟨3435310,3725378⟩,
  ⟨3435261,3725334⟩,
  ⟨3435212,3725289⟩,
  ⟨3435163,3725245⟩,
  ⟨3435114,3725201⟩,
  ⟨3435065,3725156⟩,
  ⟨3435016,3725112⟩,
  ⟨3434967,3725067⟩,
  ⟨3434918,3725023⟩,
  ⟨3434869,3724978⟩,
  ⟨3434821,3724934⟩,
  ⟨3434772,3724889⟩,
  ⟨3434723,3724845⟩,
  ⟨3434674,3724800⟩,
  ⟨3434625,3724756⟩,
  ⟨3434576,3724712⟩,
  ⟨3434527,3724667⟩,
  ⟨3434478,3724623⟩,
  ⟨3434429,3724578⟩,
  ⟨3434381,3724534⟩
]

theorem screenA230300Block11328_11360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11328 screenA230300Boundary11360 screenA230300Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11328 screenA230300Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11360_11392 : List CellEndpoint := [
  ⟨3434332,3724489⟩,
  ⟨3434283,3724445⟩,
  ⟨3434234,3724401⟩,
  ⟨3434185,3724356⟩,
  ⟨3434136,3724312⟩,
  ⟨3434087,3724267⟩,
  ⟨3434039,3724223⟩,
  ⟨3433990,3724179⟩,
  ⟨3433941,3724134⟩,
  ⟨3433892,3724090⟩,
  ⟨3433843,3724045⟩,
  ⟨3433794,3724001⟩,
  ⟨3433746,3723957⟩,
  ⟨3433697,3723912⟩,
  ⟨3433648,3723868⟩,
  ⟨3433599,3723824⟩,
  ⟨3433550,3723779⟩,
  ⟨3433502,3723735⟩,
  ⟨3433453,3723690⟩,
  ⟨3433404,3723646⟩,
  ⟨3433355,3723602⟩,
  ⟨3433306,3723557⟩,
  ⟨3433258,3723513⟩,
  ⟨3433209,3723469⟩,
  ⟨3433160,3723424⟩,
  ⟨3433111,3723380⟩,
  ⟨3433062,3723336⟩,
  ⟨3433014,3723291⟩,
  ⟨3432965,3723247⟩,
  ⟨3432916,3723203⟩,
  ⟨3432867,3723158⟩,
  ⟨3432819,3723114⟩
]

theorem screenA230300Block11360_11392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11360 screenA230300Boundary11392 screenA230300Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11360 screenA230300Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11392_11424 : List CellEndpoint := [
  ⟨3432770,3723070⟩,
  ⟨3432721,3723025⟩,
  ⟨3432672,3722981⟩,
  ⟨3432624,3722937⟩,
  ⟨3432575,3722893⟩,
  ⟨3432526,3722848⟩,
  ⟨3432477,3722804⟩,
  ⟨3432429,3722760⟩,
  ⟨3432380,3722715⟩,
  ⟨3432331,3722671⟩,
  ⟨3432282,3722627⟩,
  ⟨3432234,3722583⟩,
  ⟨3432185,3722538⟩,
  ⟨3432136,3722494⟩,
  ⟨3432088,3722450⟩,
  ⟨3432039,3722406⟩,
  ⟨3431990,3722361⟩,
  ⟨3431941,3722317⟩,
  ⟨3431893,3722273⟩,
  ⟨3431844,3722229⟩,
  ⟨3431795,3722184⟩,
  ⟨3431747,3722140⟩,
  ⟨3431698,3722096⟩,
  ⟨3431649,3722052⟩,
  ⟨3431601,3722007⟩,
  ⟨3431552,3721963⟩,
  ⟨3431503,3721919⟩,
  ⟨3431455,3721875⟩,
  ⟨3431406,3721831⟩,
  ⟨3431357,3721786⟩,
  ⟨3431309,3721742⟩,
  ⟨3431260,3721698⟩
]

theorem screenA230300Block11392_11424 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11392 screenA230300Boundary11424 screenA230300Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11392 screenA230300Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11424_11456 : List CellEndpoint := [
  ⟨3431211,3721654⟩,
  ⟨3431163,3721609⟩,
  ⟨3431114,3721565⟩,
  ⟨3431065,3721521⟩,
  ⟨3431017,3721477⟩,
  ⟨3430968,3721433⟩,
  ⟨3430919,3721389⟩,
  ⟨3430871,3721344⟩,
  ⟨3430822,3721300⟩,
  ⟨3430773,3721256⟩,
  ⟨3430725,3721212⟩,
  ⟨3430676,3721168⟩,
  ⟨3430628,3721124⟩,
  ⟨3430579,3721079⟩,
  ⟨3430530,3721035⟩,
  ⟨3430482,3720991⟩,
  ⟨3430433,3720947⟩,
  ⟨3430385,3720903⟩,
  ⟨3430336,3720859⟩,
  ⟨3430287,3720815⟩,
  ⟨3430239,3720770⟩,
  ⟨3430190,3720726⟩,
  ⟨3430142,3720682⟩,
  ⟨3430093,3720638⟩,
  ⟨3430044,3720594⟩,
  ⟨3429996,3720550⟩,
  ⟨3429947,3720506⟩,
  ⟨3429899,3720462⟩,
  ⟨3429850,3720417⟩,
  ⟨3429802,3720373⟩,
  ⟨3429753,3720329⟩,
  ⟨3429705,3720285⟩
]

theorem screenA230300Block11424_11456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11424 screenA230300Boundary11456 screenA230300Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11424 screenA230300Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11456_11488 : List CellEndpoint := [
  ⟨3429656,3720241⟩,
  ⟨3429607,3720197⟩,
  ⟨3429559,3720153⟩,
  ⟨3429510,3720109⟩,
  ⟨3429462,3720065⟩,
  ⟨3429413,3720021⟩,
  ⟨3429365,3719977⟩,
  ⟨3429316,3719933⟩,
  ⟨3429268,3719888⟩,
  ⟨3429219,3719844⟩,
  ⟨3429171,3719800⟩,
  ⟨3429122,3719756⟩,
  ⟨3429074,3719712⟩,
  ⟨3429025,3719668⟩,
  ⟨3428977,3719624⟩,
  ⟨3428928,3719580⟩,
  ⟨3428880,3719536⟩,
  ⟨3428831,3719492⟩,
  ⟨3428783,3719448⟩,
  ⟨3428734,3719404⟩,
  ⟨3428686,3719360⟩,
  ⟨3428637,3719316⟩,
  ⟨3428589,3719272⟩,
  ⟨3428540,3719228⟩,
  ⟨3428492,3719184⟩,
  ⟨3428443,3719140⟩,
  ⟨3428395,3719096⟩,
  ⟨3428347,3719052⟩,
  ⟨3428298,3719008⟩,
  ⟨3428250,3718964⟩,
  ⟨3428201,3718920⟩,
  ⟨3428153,3718876⟩
]

theorem screenA230300Block11456_11488 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11456 screenA230300Boundary11488 screenA230300Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11456 screenA230300Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11488_11520 : List CellEndpoint := [
  ⟨3428104,3718832⟩,
  ⟨3428056,3718788⟩,
  ⟨3428007,3718744⟩,
  ⟨3427959,3718700⟩,
  ⟨3427911,3718656⟩,
  ⟨3427862,3718612⟩,
  ⟨3427814,3718568⟩,
  ⟨3427765,3718524⟩,
  ⟨3427717,3718480⟩,
  ⟨3427668,3718436⟩,
  ⟨3427620,3718392⟩,
  ⟨3427572,3718348⟩,
  ⟨3427523,3718304⟩,
  ⟨3427475,3718260⟩,
  ⟨3427426,3718216⟩,
  ⟨3427378,3718173⟩,
  ⟨3427330,3718129⟩,
  ⟨3427281,3718085⟩,
  ⟨3427233,3718041⟩,
  ⟨3427185,3717997⟩,
  ⟨3427136,3717953⟩,
  ⟨3427088,3717909⟩,
  ⟨3427039,3717865⟩,
  ⟨3426991,3717821⟩,
  ⟨3426943,3717777⟩,
  ⟨3426894,3717733⟩,
  ⟨3426846,3717690⟩,
  ⟨3426798,3717646⟩,
  ⟨3426749,3717602⟩,
  ⟨3426701,3717558⟩,
  ⟨3426653,3717514⟩,
  ⟨3426604,3717470⟩
]

theorem screenA230300Block11488_11520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11488 screenA230300Boundary11520 screenA230300Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11488 screenA230300Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11520_11552 : List CellEndpoint := [
  ⟨3426556,3717426⟩,
  ⟨3426508,3717382⟩,
  ⟨3426459,3717338⟩,
  ⟨3426411,3717295⟩,
  ⟨3426363,3717251⟩,
  ⟨3426314,3717207⟩,
  ⟨3426266,3717163⟩,
  ⟨3426218,3717119⟩,
  ⟨3426169,3717075⟩,
  ⟨3426121,3717031⟩,
  ⟨3426073,3716988⟩,
  ⟨3426025,3716944⟩,
  ⟨3425976,3716900⟩,
  ⟨3425928,3716856⟩,
  ⟨3425880,3716812⟩,
  ⟨3425831,3716768⟩,
  ⟨3425783,3716725⟩,
  ⟨3425735,3716681⟩,
  ⟨3425687,3716637⟩,
  ⟨3425638,3716593⟩,
  ⟨3425590,3716549⟩,
  ⟨3425542,3716506⟩,
  ⟨3425493,3716462⟩,
  ⟨3425445,3716418⟩,
  ⟨3425397,3716374⟩,
  ⟨3425349,3716330⟩,
  ⟨3425300,3716287⟩,
  ⟨3425252,3716243⟩,
  ⟨3425204,3716199⟩,
  ⟨3425156,3716155⟩,
  ⟨3425107,3716111⟩,
  ⟨3425059,3716068⟩
]

theorem screenA230300Block11520_11552 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11520 screenA230300Boundary11552 screenA230300Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11520 screenA230300Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11552_11584 : List CellEndpoint := [
  ⟨3425011,3716024⟩,
  ⟨3424963,3715980⟩,
  ⟨3424914,3715936⟩,
  ⟨3424866,3715893⟩,
  ⟨3424818,3715849⟩,
  ⟨3424770,3715805⟩,
  ⟨3424722,3715761⟩,
  ⟨3424673,3715718⟩,
  ⟨3424625,3715674⟩,
  ⟨3424577,3715630⟩,
  ⟨3424529,3715586⟩,
  ⟨3424481,3715543⟩,
  ⟨3424432,3715499⟩,
  ⟨3424384,3715455⟩,
  ⟨3424336,3715411⟩,
  ⟨3424288,3715368⟩,
  ⟨3424240,3715324⟩,
  ⟨3424191,3715280⟩,
  ⟨3424143,3715237⟩,
  ⟨3424095,3715193⟩,
  ⟨3424047,3715149⟩,
  ⟨3423999,3715106⟩,
  ⟨3423951,3715062⟩,
  ⟨3423902,3715018⟩,
  ⟨3423854,3714974⟩,
  ⟨3423806,3714931⟩,
  ⟨3423758,3714887⟩,
  ⟨3423710,3714843⟩,
  ⟨3423662,3714800⟩,
  ⟨3423614,3714756⟩,
  ⟨3423565,3714712⟩,
  ⟨3423517,3714669⟩
]

theorem screenA230300Block11552_11584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11552 screenA230300Boundary11584 screenA230300Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11552 screenA230300Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11584_11616 : List CellEndpoint := [
  ⟨3423469,3714625⟩,
  ⟨3423421,3714581⟩,
  ⟨3423373,3714538⟩,
  ⟨3423325,3714494⟩,
  ⟨3423277,3714450⟩,
  ⟨3423229,3714407⟩,
  ⟨3423181,3714363⟩,
  ⟨3423132,3714319⟩,
  ⟨3423084,3714276⟩,
  ⟨3423036,3714232⟩,
  ⟨3422988,3714189⟩,
  ⟨3422940,3714145⟩,
  ⟨3422892,3714101⟩,
  ⟨3422844,3714058⟩,
  ⟨3422796,3714014⟩,
  ⟨3422748,3713970⟩,
  ⟨3422700,3713927⟩,
  ⟨3422652,3713883⟩,
  ⟨3422604,3713840⟩,
  ⟨3422555,3713796⟩,
  ⟨3422507,3713752⟩,
  ⟨3422459,3713709⟩,
  ⟨3422411,3713665⟩,
  ⟨3422363,3713622⟩,
  ⟨3422315,3713578⟩,
  ⟨3422267,3713535⟩,
  ⟨3422219,3713491⟩,
  ⟨3422171,3713447⟩,
  ⟨3422123,3713404⟩,
  ⟨3422075,3713360⟩,
  ⟨3422027,3713317⟩,
  ⟨3421979,3713273⟩
]

theorem screenA230300Block11584_11616 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11584 screenA230300Boundary11616 screenA230300Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11584 screenA230300Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11616_11648 : List CellEndpoint := [
  ⟨3421931,3713230⟩,
  ⟨3421883,3713186⟩,
  ⟨3421835,3713142⟩,
  ⟨3421787,3713099⟩,
  ⟨3421739,3713055⟩,
  ⟨3421691,3713012⟩,
  ⟨3421643,3712968⟩,
  ⟨3421595,3712925⟩,
  ⟨3421547,3712881⟩,
  ⟨3421499,3712838⟩,
  ⟨3421451,3712794⟩,
  ⟨3421403,3712751⟩,
  ⟨3421355,3712707⟩,
  ⟨3421307,3712664⟩,
  ⟨3421259,3712620⟩,
  ⟨3421211,3712577⟩,
  ⟨3421163,3712533⟩,
  ⟨3421115,3712490⟩,
  ⟨3421067,3712446⟩,
  ⟨3421019,3712403⟩,
  ⟨3420971,3712359⟩,
  ⟨3420923,3712316⟩,
  ⟨3420875,3712272⟩,
  ⟨3420827,3712229⟩,
  ⟨3420779,3712185⟩,
  ⟨3420731,3712142⟩,
  ⟨3420684,3712098⟩,
  ⟨3420636,3712055⟩,
  ⟨3420588,3712011⟩,
  ⟨3420540,3711968⟩,
  ⟨3420492,3711924⟩,
  ⟨3420444,3711881⟩
]

theorem screenA230300Block11616_11648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11616 screenA230300Boundary11648 screenA230300Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11616 screenA230300Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11648_11680 : List CellEndpoint := [
  ⟨3420396,3711837⟩,
  ⟨3420348,3711794⟩,
  ⟨3420300,3711751⟩,
  ⟨3420252,3711707⟩,
  ⟨3420204,3711664⟩,
  ⟨3420156,3711620⟩,
  ⟨3420108,3711577⟩,
  ⟨3420061,3711533⟩,
  ⟨3420013,3711490⟩,
  ⟨3419965,3711447⟩,
  ⟨3419917,3711403⟩,
  ⟨3419869,3711360⟩,
  ⟨3419821,3711316⟩,
  ⟨3419773,3711273⟩,
  ⟨3419725,3711229⟩,
  ⟨3419677,3711186⟩,
  ⟨3419630,3711143⟩,
  ⟨3419582,3711099⟩,
  ⟨3419534,3711056⟩,
  ⟨3419486,3711012⟩,
  ⟨3419438,3710969⟩,
  ⟨3419390,3710926⟩,
  ⟨3419342,3710882⟩,
  ⟨3419295,3710839⟩,
  ⟨3419247,3710796⟩,
  ⟨3419199,3710752⟩,
  ⟨3419151,3710709⟩,
  ⟨3419103,3710665⟩,
  ⟨3419055,3710622⟩,
  ⟨3419008,3710579⟩,
  ⟨3418960,3710535⟩,
  ⟨3418912,3710492⟩
]

theorem screenA230300Block11648_11680 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11648 screenA230300Boundary11680 screenA230300Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11648 screenA230300Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11680_11712 : List CellEndpoint := [
  ⟨3418864,3710449⟩,
  ⟨3418816,3710405⟩,
  ⟨3418768,3710362⟩,
  ⟨3418721,3710319⟩,
  ⟨3418673,3710275⟩,
  ⟨3418625,3710232⟩,
  ⟨3418577,3710189⟩,
  ⟨3418529,3710145⟩,
  ⟨3418482,3710102⟩,
  ⟨3418434,3710059⟩,
  ⟨3418386,3710015⟩,
  ⟨3418338,3709972⟩,
  ⟨3418291,3709929⟩,
  ⟨3418243,3709885⟩,
  ⟨3418195,3709842⟩,
  ⟨3418147,3709799⟩,
  ⟨3418099,3709756⟩,
  ⟨3418052,3709712⟩,
  ⟨3418004,3709669⟩,
  ⟨3417956,3709626⟩,
  ⟨3417908,3709582⟩,
  ⟨3417861,3709539⟩,
  ⟨3417813,3709496⟩,
  ⟨3417765,3709453⟩,
  ⟨3417717,3709409⟩,
  ⟨3417670,3709366⟩,
  ⟨3417622,3709323⟩,
  ⟨3417574,3709280⟩,
  ⟨3417527,3709236⟩,
  ⟨3417479,3709193⟩,
  ⟨3417431,3709150⟩,
  ⟨3417383,3709107⟩
]

theorem screenA230300Block11680_11712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11680 screenA230300Boundary11712 screenA230300Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11680 screenA230300Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11712_11744 : List CellEndpoint := [
  ⟨3417336,3709063⟩,
  ⟨3417288,3709020⟩,
  ⟨3417240,3708977⟩,
  ⟨3417193,3708934⟩,
  ⟨3417145,3708890⟩,
  ⟨3417097,3708847⟩,
  ⟨3417049,3708804⟩,
  ⟨3417002,3708761⟩,
  ⟨3416954,3708717⟩,
  ⟨3416906,3708674⟩,
  ⟨3416859,3708631⟩,
  ⟨3416811,3708588⟩,
  ⟨3416763,3708545⟩,
  ⟨3416716,3708501⟩,
  ⟨3416668,3708458⟩,
  ⟨3416620,3708415⟩,
  ⟨3416573,3708372⟩,
  ⟨3416525,3708329⟩,
  ⟨3416477,3708285⟩,
  ⟨3416430,3708242⟩,
  ⟨3416382,3708199⟩,
  ⟨3416334,3708156⟩,
  ⟨3416287,3708113⟩,
  ⟨3416239,3708070⟩,
  ⟨3416192,3708026⟩,
  ⟨3416144,3707983⟩,
  ⟨3416096,3707940⟩,
  ⟨3416049,3707897⟩,
  ⟨3416001,3707854⟩,
  ⟨3415953,3707811⟩,
  ⟨3415906,3707767⟩,
  ⟨3415858,3707724⟩
]

theorem screenA230300Block11712_11744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11712 screenA230300Boundary11744 screenA230300Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11712 screenA230300Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11744_11776 : List CellEndpoint := [
  ⟨3415811,3707681⟩,
  ⟨3415763,3707638⟩,
  ⟨3415715,3707595⟩,
  ⟨3415668,3707552⟩,
  ⟨3415620,3707509⟩,
  ⟨3415572,3707466⟩,
  ⟨3415525,3707422⟩,
  ⟨3415477,3707379⟩,
  ⟨3415430,3707336⟩,
  ⟨3415382,3707293⟩,
  ⟨3415335,3707250⟩,
  ⟨3415287,3707207⟩,
  ⟨3415239,3707164⟩,
  ⟨3415192,3707121⟩,
  ⟨3415144,3707078⟩,
  ⟨3415097,3707034⟩,
  ⟨3415049,3706991⟩,
  ⟨3415002,3706948⟩,
  ⟨3414954,3706905⟩,
  ⟨3414906,3706862⟩,
  ⟨3414859,3706819⟩,
  ⟨3414811,3706776⟩,
  ⟨3414764,3706733⟩,
  ⟨3414716,3706690⟩,
  ⟨3414669,3706647⟩,
  ⟨3414621,3706604⟩,
  ⟨3414574,3706561⟩,
  ⟨3414526,3706518⟩,
  ⟨3414479,3706475⟩,
  ⟨3414431,3706432⟩,
  ⟨3414383,3706388⟩,
  ⟨3414336,3706345⟩
]

theorem screenA230300Block11744_11776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11744 screenA230300Boundary11776 screenA230300Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11744 screenA230300Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11264_11328 : List CellEndpoint := screenA230300Rows11264_11296++screenA230300Rows11296_11328
theorem screenA230300Block11264_11328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary11328 screenA230300Rows11264_11328 :=
  screenA230300Block11264_11296.append screenA230300Block11296_11328

def screenA230300Rows11328_11392 : List CellEndpoint := screenA230300Rows11328_11360++screenA230300Rows11360_11392
theorem screenA230300Block11328_11392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11328 screenA230300Boundary11392 screenA230300Rows11328_11392 :=
  screenA230300Block11328_11360.append screenA230300Block11360_11392

def screenA230300Rows11264_11392 : List CellEndpoint := screenA230300Rows11264_11328++screenA230300Rows11328_11392
theorem screenA230300Block11264_11392 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary11392 screenA230300Rows11264_11392 :=
  screenA230300Block11264_11328.append screenA230300Block11328_11392

def screenA230300Rows11392_11456 : List CellEndpoint := screenA230300Rows11392_11424++screenA230300Rows11424_11456
theorem screenA230300Block11392_11456 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11392 screenA230300Boundary11456 screenA230300Rows11392_11456 :=
  screenA230300Block11392_11424.append screenA230300Block11424_11456

def screenA230300Rows11456_11520 : List CellEndpoint := screenA230300Rows11456_11488++screenA230300Rows11488_11520
theorem screenA230300Block11456_11520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11456 screenA230300Boundary11520 screenA230300Rows11456_11520 :=
  screenA230300Block11456_11488.append screenA230300Block11488_11520

def screenA230300Rows11392_11520 : List CellEndpoint := screenA230300Rows11392_11456++screenA230300Rows11456_11520
theorem screenA230300Block11392_11520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11392 screenA230300Boundary11520 screenA230300Rows11392_11520 :=
  screenA230300Block11392_11456.append screenA230300Block11456_11520

def screenA230300Rows11264_11520 : List CellEndpoint := screenA230300Rows11264_11392++screenA230300Rows11392_11520
theorem screenA230300Block11264_11520 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary11520 screenA230300Rows11264_11520 :=
  screenA230300Block11264_11392.append screenA230300Block11392_11520

def screenA230300Rows11520_11584 : List CellEndpoint := screenA230300Rows11520_11552++screenA230300Rows11552_11584
theorem screenA230300Block11520_11584 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11520 screenA230300Boundary11584 screenA230300Rows11520_11584 :=
  screenA230300Block11520_11552.append screenA230300Block11552_11584

def screenA230300Rows11584_11648 : List CellEndpoint := screenA230300Rows11584_11616++screenA230300Rows11616_11648
theorem screenA230300Block11584_11648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11584 screenA230300Boundary11648 screenA230300Rows11584_11648 :=
  screenA230300Block11584_11616.append screenA230300Block11616_11648

def screenA230300Rows11520_11648 : List CellEndpoint := screenA230300Rows11520_11584++screenA230300Rows11584_11648
theorem screenA230300Block11520_11648 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11520 screenA230300Boundary11648 screenA230300Rows11520_11648 :=
  screenA230300Block11520_11584.append screenA230300Block11584_11648

def screenA230300Rows11648_11712 : List CellEndpoint := screenA230300Rows11648_11680++screenA230300Rows11680_11712
theorem screenA230300Block11648_11712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11648 screenA230300Boundary11712 screenA230300Rows11648_11712 :=
  screenA230300Block11648_11680.append screenA230300Block11680_11712

def screenA230300Rows11712_11776 : List CellEndpoint := screenA230300Rows11712_11744++screenA230300Rows11744_11776
theorem screenA230300Block11712_11776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11712 screenA230300Boundary11776 screenA230300Rows11712_11776 :=
  screenA230300Block11712_11744.append screenA230300Block11744_11776

def screenA230300Rows11648_11776 : List CellEndpoint := screenA230300Rows11648_11712++screenA230300Rows11712_11776
theorem screenA230300Block11648_11776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11648 screenA230300Boundary11776 screenA230300Rows11648_11776 :=
  screenA230300Block11648_11712.append screenA230300Block11712_11776

def screenA230300Rows11520_11776 : List CellEndpoint := screenA230300Rows11520_11648++screenA230300Rows11648_11776
theorem screenA230300Block11520_11776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11520 screenA230300Boundary11776 screenA230300Rows11520_11776 :=
  screenA230300Block11520_11648.append screenA230300Block11648_11776

def screenA230300Rows11264_11776 : List CellEndpoint := screenA230300Rows11264_11520++screenA230300Rows11520_11776
theorem screenA230300Block11264_11776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11264 screenA230300Boundary11776 screenA230300Rows11264_11776 :=
  screenA230300Block11264_11520.append screenA230300Block11520_11776

end V8.RealModel.ScreenGrid
