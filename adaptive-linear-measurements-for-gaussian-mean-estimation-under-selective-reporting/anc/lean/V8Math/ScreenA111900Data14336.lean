import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows14336_14368 : List CellEndpoint := [
  ⟨3077579,3402211⟩,
  ⟨3077535,3402173⟩,
  ⟨3077491,3402134⟩,
  ⟨3077447,3402096⟩,
  ⟨3077403,3402058⟩,
  ⟨3077359,3402020⟩,
  ⟨3077315,3401982⟩,
  ⟨3077271,3401944⟩,
  ⟨3077227,3401906⟩,
  ⟨3077183,3401868⟩,
  ⟨3077139,3401830⟩,
  ⟨3077095,3401791⟩,
  ⟨3077051,3401753⟩,
  ⟨3077007,3401715⟩,
  ⟨3076963,3401677⟩,
  ⟨3076919,3401639⟩,
  ⟨3076875,3401601⟩,
  ⟨3076831,3401563⟩,
  ⟨3076787,3401525⟩,
  ⟨3076743,3401487⟩,
  ⟨3076699,3401449⟩,
  ⟨3076655,3401411⟩,
  ⟨3076611,3401372⟩,
  ⟨3076567,3401334⟩,
  ⟨3076523,3401296⟩,
  ⟨3076479,3401258⟩,
  ⟨3076435,3401220⟩,
  ⟨3076391,3401182⟩,
  ⟨3076348,3401144⟩,
  ⟨3076304,3401106⟩,
  ⟨3076260,3401068⟩,
  ⟨3076216,3401030⟩
]

theorem screenA111900Block14336_14368 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14336 screenA111900Boundary14368 screenA111900Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14336 screenA111900Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14368_14400 : List CellEndpoint := [
  ⟨3076172,3400992⟩,
  ⟨3076128,3400954⟩,
  ⟨3076084,3400916⟩,
  ⟨3076040,3400878⟩,
  ⟨3075996,3400840⟩,
  ⟨3075952,3400802⟩,
  ⟨3075908,3400764⟩,
  ⟨3075864,3400726⟩,
  ⟨3075820,3400687⟩,
  ⟨3075776,3400649⟩,
  ⟨3075733,3400611⟩,
  ⟨3075689,3400573⟩,
  ⟨3075645,3400535⟩,
  ⟨3075601,3400497⟩,
  ⟨3075557,3400459⟩,
  ⟨3075513,3400421⟩,
  ⟨3075469,3400383⟩,
  ⟨3075425,3400345⟩,
  ⟨3075381,3400307⟩,
  ⟨3075337,3400269⟩,
  ⟨3075293,3400231⟩,
  ⟨3075250,3400193⟩,
  ⟨3075206,3400155⟩,
  ⟨3075162,3400117⟩,
  ⟨3075118,3400079⟩,
  ⟨3075074,3400041⟩,
  ⟨3075030,3400003⟩,
  ⟨3074986,3399965⟩,
  ⟨3074942,3399927⟩,
  ⟨3074899,3399889⟩,
  ⟨3074855,3399851⟩,
  ⟨3074811,3399813⟩
]

theorem screenA111900Block14368_14400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14368 screenA111900Boundary14400 screenA111900Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14368 screenA111900Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14400_14432 : List CellEndpoint := [
  ⟨3074767,3399775⟩,
  ⟨3074723,3399737⟩,
  ⟨3074679,3399699⟩,
  ⟨3074635,3399661⟩,
  ⟨3074592,3399623⟩,
  ⟨3074548,3399585⟩,
  ⟨3074504,3399548⟩,
  ⟨3074460,3399510⟩,
  ⟨3074416,3399472⟩,
  ⟨3074372,3399434⟩,
  ⟨3074328,3399396⟩,
  ⟨3074285,3399358⟩,
  ⟨3074241,3399320⟩,
  ⟨3074197,3399282⟩,
  ⟨3074153,3399244⟩,
  ⟨3074109,3399206⟩,
  ⟨3074065,3399168⟩,
  ⟨3074022,3399130⟩,
  ⟨3073978,3399092⟩,
  ⟨3073934,3399054⟩,
  ⟨3073890,3399016⟩,
  ⟨3073846,3398978⟩,
  ⟨3073802,3398940⟩,
  ⟨3073759,3398902⟩,
  ⟨3073715,3398864⟩,
  ⟨3073671,3398827⟩,
  ⟨3073627,3398789⟩,
  ⟨3073583,3398751⟩,
  ⟨3073540,3398713⟩,
  ⟨3073496,3398675⟩,
  ⟨3073452,3398637⟩,
  ⟨3073408,3398599⟩
]

theorem screenA111900Block14400_14432 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14400 screenA111900Boundary14432 screenA111900Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14400 screenA111900Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14432_14464 : List CellEndpoint := [
  ⟨3073364,3398561⟩,
  ⟨3073321,3398523⟩,
  ⟨3073277,3398485⟩,
  ⟨3073233,3398447⟩,
  ⟨3073189,3398410⟩,
  ⟨3073146,3398372⟩,
  ⟨3073102,3398334⟩,
  ⟨3073058,3398296⟩,
  ⟨3073014,3398258⟩,
  ⟨3072970,3398220⟩,
  ⟨3072927,3398182⟩,
  ⟨3072883,3398144⟩,
  ⟨3072839,3398106⟩,
  ⟨3072795,3398069⟩,
  ⟨3072752,3398031⟩,
  ⟨3072708,3397993⟩,
  ⟨3072664,3397955⟩,
  ⟨3072620,3397917⟩,
  ⟨3072577,3397879⟩,
  ⟨3072533,3397841⟩,
  ⟨3072489,3397803⟩,
  ⟨3072445,3397766⟩,
  ⟨3072401,3397728⟩,
  ⟨3072358,3397690⟩,
  ⟨3072314,3397652⟩,
  ⟨3072270,3397614⟩,
  ⟨3072226,3397576⟩,
  ⟨3072183,3397539⟩,
  ⟨3072139,3397501⟩,
  ⟨3072095,3397463⟩,
  ⟨3072051,3397425⟩,
  ⟨3072008,3397387⟩
]

theorem screenA111900Block14432_14464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14432 screenA111900Boundary14464 screenA111900Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14432 screenA111900Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14464_14496 : List CellEndpoint := [
  ⟨3071964,3397349⟩,
  ⟨3071920,3397311⟩,
  ⟨3071877,3397274⟩,
  ⟨3071833,3397236⟩,
  ⟨3071789,3397198⟩,
  ⟨3071745,3397160⟩,
  ⟨3071702,3397122⟩,
  ⟨3071658,3397085⟩,
  ⟨3071614,3397047⟩,
  ⟨3071571,3397009⟩,
  ⟨3071527,3396971⟩,
  ⟨3071483,3396933⟩,
  ⟨3071439,3396895⟩,
  ⟨3071396,3396858⟩,
  ⟨3071352,3396820⟩,
  ⟨3071308,3396782⟩,
  ⟨3071265,3396744⟩,
  ⟨3071221,3396706⟩,
  ⟨3071177,3396669⟩,
  ⟨3071133,3396631⟩,
  ⟨3071090,3396593⟩,
  ⟨3071046,3396555⟩,
  ⟨3071002,3396517⟩,
  ⟨3070959,3396480⟩,
  ⟨3070915,3396442⟩,
  ⟨3070871,3396404⟩,
  ⟨3070828,3396366⟩,
  ⟨3070784,3396329⟩,
  ⟨3070740,3396291⟩,
  ⟨3070697,3396253⟩,
  ⟨3070653,3396215⟩,
  ⟨3070609,3396178⟩
]

theorem screenA111900Block14464_14496 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14464 screenA111900Boundary14496 screenA111900Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14464 screenA111900Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14496_14528 : List CellEndpoint := [
  ⟨3070566,3396140⟩,
  ⟨3070522,3396102⟩,
  ⟨3070478,3396064⟩,
  ⟨3070435,3396026⟩,
  ⟨3070391,3395989⟩,
  ⟨3070347,3395951⟩,
  ⟨3070304,3395913⟩,
  ⟨3070260,3395875⟩,
  ⟨3070216,3395838⟩,
  ⟨3070173,3395800⟩,
  ⟨3070129,3395762⟩,
  ⟨3070086,3395725⟩,
  ⟨3070042,3395687⟩,
  ⟨3069998,3395649⟩,
  ⟨3069955,3395611⟩,
  ⟨3069911,3395574⟩,
  ⟨3069867,3395536⟩,
  ⟨3069824,3395498⟩,
  ⟨3069780,3395460⟩,
  ⟨3069737,3395423⟩,
  ⟨3069693,3395385⟩,
  ⟨3069649,3395347⟩,
  ⟨3069606,3395310⟩,
  ⟨3069562,3395272⟩,
  ⟨3069518,3395234⟩,
  ⟨3069475,3395196⟩,
  ⟨3069431,3395159⟩,
  ⟨3069388,3395121⟩,
  ⟨3069344,3395083⟩,
  ⟨3069300,3395046⟩,
  ⟨3069257,3395008⟩,
  ⟨3069213,3394970⟩
]

theorem screenA111900Block14496_14528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14496 screenA111900Boundary14528 screenA111900Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14496 screenA111900Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14528_14560 : List CellEndpoint := [
  ⟨3069170,3394932⟩,
  ⟨3069126,3394895⟩,
  ⟨3069083,3394857⟩,
  ⟨3069039,3394819⟩,
  ⟨3068995,3394782⟩,
  ⟨3068952,3394744⟩,
  ⟨3068908,3394706⟩,
  ⟨3068865,3394669⟩,
  ⟨3068821,3394631⟩,
  ⟨3068777,3394593⟩,
  ⟨3068734,3394556⟩,
  ⟨3068690,3394518⟩,
  ⟨3068647,3394480⟩,
  ⟨3068603,3394443⟩,
  ⟨3068560,3394405⟩,
  ⟨3068516,3394367⟩,
  ⟨3068473,3394330⟩,
  ⟨3068429,3394292⟩,
  ⟨3068385,3394254⟩,
  ⟨3068342,3394217⟩,
  ⟨3068298,3394179⟩,
  ⟨3068255,3394141⟩,
  ⟨3068211,3394104⟩,
  ⟨3068168,3394066⟩,
  ⟨3068124,3394029⟩,
  ⟨3068081,3393991⟩,
  ⟨3068037,3393953⟩,
  ⟨3067994,3393916⟩,
  ⟨3067950,3393878⟩,
  ⟨3067907,3393840⟩,
  ⟨3067863,3393803⟩,
  ⟨3067820,3393765⟩
]

theorem screenA111900Block14528_14560 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14528 screenA111900Boundary14560 screenA111900Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14528 screenA111900Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14560_14592 : List CellEndpoint := [
  ⟨3067776,3393728⟩,
  ⟨3067732,3393690⟩,
  ⟨3067689,3393652⟩,
  ⟨3067645,3393615⟩,
  ⟨3067602,3393577⟩,
  ⟨3067558,3393539⟩,
  ⟨3067515,3393502⟩,
  ⟨3067471,3393464⟩,
  ⟨3067428,3393427⟩,
  ⟨3067384,3393389⟩,
  ⟨3067341,3393351⟩,
  ⟨3067297,3393314⟩,
  ⟨3067254,3393276⟩,
  ⟨3067210,3393239⟩,
  ⟨3067167,3393201⟩,
  ⟨3067123,3393163⟩,
  ⟨3067080,3393126⟩,
  ⟨3067036,3393088⟩,
  ⟨3066993,3393051⟩,
  ⟨3066949,3393013⟩,
  ⟨3066906,3392976⟩,
  ⟨3066863,3392938⟩,
  ⟨3066819,3392900⟩,
  ⟨3066776,3392863⟩,
  ⟨3066732,3392825⟩,
  ⟨3066689,3392788⟩,
  ⟨3066645,3392750⟩,
  ⟨3066602,3392713⟩,
  ⟨3066558,3392675⟩,
  ⟨3066515,3392637⟩,
  ⟨3066471,3392600⟩,
  ⟨3066428,3392562⟩
]

theorem screenA111900Block14560_14592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14560 screenA111900Boundary14592 screenA111900Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14560 screenA111900Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14592_14624 : List CellEndpoint := [
  ⟨3066384,3392525⟩,
  ⟨3066341,3392487⟩,
  ⟨3066297,3392450⟩,
  ⟨3066254,3392412⟩,
  ⟨3066211,3392375⟩,
  ⟨3066167,3392337⟩,
  ⟨3066124,3392300⟩,
  ⟨3066080,3392262⟩,
  ⟨3066037,3392224⟩,
  ⟨3065993,3392187⟩,
  ⟨3065950,3392149⟩,
  ⟨3065906,3392112⟩,
  ⟨3065863,3392074⟩,
  ⟨3065820,3392037⟩,
  ⟨3065776,3391999⟩,
  ⟨3065733,3391962⟩,
  ⟨3065689,3391924⟩,
  ⟨3065646,3391887⟩,
  ⟨3065602,3391849⟩,
  ⟨3065559,3391812⟩,
  ⟨3065516,3391774⟩,
  ⟨3065472,3391737⟩,
  ⟨3065429,3391699⟩,
  ⟨3065385,3391662⟩,
  ⟨3065342,3391624⟩,
  ⟨3065299,3391587⟩,
  ⟨3065255,3391549⟩,
  ⟨3065212,3391512⟩,
  ⟨3065168,3391474⟩,
  ⟨3065125,3391437⟩,
  ⟨3065082,3391399⟩,
  ⟨3065038,3391362⟩
]

theorem screenA111900Block14592_14624 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14592 screenA111900Boundary14624 screenA111900Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14592 screenA111900Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14624_14656 : List CellEndpoint := [
  ⟨3064995,3391324⟩,
  ⟨3064951,3391287⟩,
  ⟨3064908,3391249⟩,
  ⟨3064865,3391212⟩,
  ⟨3064821,3391174⟩,
  ⟨3064778,3391137⟩,
  ⟨3064734,3391100⟩,
  ⟨3064691,3391062⟩,
  ⟨3064648,3391025⟩,
  ⟨3064604,3390987⟩,
  ⟨3064561,3390950⟩,
  ⟨3064518,3390912⟩,
  ⟨3064474,3390875⟩,
  ⟨3064431,3390837⟩,
  ⟨3064388,3390800⟩,
  ⟨3064344,3390762⟩,
  ⟨3064301,3390725⟩,
  ⟨3064257,3390688⟩,
  ⟨3064214,3390650⟩,
  ⟨3064171,3390613⟩,
  ⟨3064127,3390575⟩,
  ⟨3064084,3390538⟩,
  ⟨3064041,3390500⟩,
  ⟨3063997,3390463⟩,
  ⟨3063954,3390425⟩,
  ⟨3063911,3390388⟩,
  ⟨3063867,3390351⟩,
  ⟨3063824,3390313⟩,
  ⟨3063781,3390276⟩,
  ⟨3063737,3390238⟩,
  ⟨3063694,3390201⟩,
  ⟨3063651,3390164⟩
]

theorem screenA111900Block14624_14656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14624 screenA111900Boundary14656 screenA111900Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14624 screenA111900Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14656_14688 : List CellEndpoint := [
  ⟨3063607,3390126⟩,
  ⟨3063564,3390089⟩,
  ⟨3063521,3390051⟩,
  ⟨3063477,3390014⟩,
  ⟨3063434,3389977⟩,
  ⟨3063391,3389939⟩,
  ⟨3063348,3389902⟩,
  ⟨3063304,3389864⟩,
  ⟨3063261,3389827⟩,
  ⟨3063218,3389790⟩,
  ⟨3063174,3389752⟩,
  ⟨3063131,3389715⟩,
  ⟨3063088,3389677⟩,
  ⟨3063044,3389640⟩,
  ⟨3063001,3389603⟩,
  ⟨3062958,3389565⟩,
  ⟨3062915,3389528⟩,
  ⟨3062871,3389491⟩,
  ⟨3062828,3389453⟩,
  ⟨3062785,3389416⟩,
  ⟨3062741,3389378⟩,
  ⟨3062698,3389341⟩,
  ⟨3062655,3389304⟩,
  ⟨3062612,3389266⟩,
  ⟨3062568,3389229⟩,
  ⟨3062525,3389192⟩,
  ⟨3062482,3389154⟩,
  ⟨3062439,3389117⟩,
  ⟨3062395,3389080⟩,
  ⟨3062352,3389042⟩,
  ⟨3062309,3389005⟩,
  ⟨3062266,3388968⟩
]

theorem screenA111900Block14656_14688 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14656 screenA111900Boundary14688 screenA111900Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14656 screenA111900Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14688_14720 : List CellEndpoint := [
  ⟨3062222,3388930⟩,
  ⟨3062179,3388893⟩,
  ⟨3062136,3388856⟩,
  ⟨3062093,3388818⟩,
  ⟨3062049,3388781⟩,
  ⟨3062006,3388744⟩,
  ⟨3061963,3388706⟩,
  ⟨3061920,3388669⟩,
  ⟨3061876,3388632⟩,
  ⟨3061833,3388594⟩,
  ⟨3061790,3388557⟩,
  ⟨3061747,3388520⟩,
  ⟨3061703,3388482⟩,
  ⟨3061660,3388445⟩,
  ⟨3061617,3388408⟩,
  ⟨3061574,3388370⟩,
  ⟨3061530,3388333⟩,
  ⟨3061487,3388296⟩,
  ⟨3061444,3388258⟩,
  ⟨3061401,3388221⟩,
  ⟨3061358,3388184⟩,
  ⟨3061314,3388147⟩,
  ⟨3061271,3388109⟩,
  ⟨3061228,3388072⟩,
  ⟨3061185,3388035⟩,
  ⟨3061142,3387997⟩,
  ⟨3061098,3387960⟩,
  ⟨3061055,3387923⟩,
  ⟨3061012,3387886⟩,
  ⟨3060969,3387848⟩,
  ⟨3060926,3387811⟩,
  ⟨3060882,3387774⟩
]

theorem screenA111900Block14688_14720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14688 screenA111900Boundary14720 screenA111900Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14688 screenA111900Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14720_14752 : List CellEndpoint := [
  ⟨3060839,3387736⟩,
  ⟨3060796,3387699⟩,
  ⟨3060753,3387662⟩,
  ⟨3060710,3387625⟩,
  ⟨3060666,3387587⟩,
  ⟨3060623,3387550⟩,
  ⟨3060580,3387513⟩,
  ⟨3060537,3387476⟩,
  ⟨3060494,3387438⟩,
  ⟨3060451,3387401⟩,
  ⟨3060407,3387364⟩,
  ⟨3060364,3387327⟩,
  ⟨3060321,3387289⟩,
  ⟨3060278,3387252⟩,
  ⟨3060235,3387215⟩,
  ⟨3060192,3387178⟩,
  ⟨3060148,3387140⟩,
  ⟨3060105,3387103⟩,
  ⟨3060062,3387066⟩,
  ⟨3060019,3387029⟩,
  ⟨3059976,3386992⟩,
  ⟨3059933,3386954⟩,
  ⟨3059890,3386917⟩,
  ⟨3059846,3386880⟩,
  ⟨3059803,3386843⟩,
  ⟨3059760,3386805⟩,
  ⟨3059717,3386768⟩,
  ⟨3059674,3386731⟩,
  ⟨3059631,3386694⟩,
  ⟨3059588,3386657⟩,
  ⟨3059545,3386619⟩,
  ⟨3059501,3386582⟩
]

theorem screenA111900Block14720_14752 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14720 screenA111900Boundary14752 screenA111900Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14720 screenA111900Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14752_14784 : List CellEndpoint := [
  ⟨3059458,3386545⟩,
  ⟨3059415,3386508⟩,
  ⟨3059372,3386471⟩,
  ⟨3059329,3386433⟩,
  ⟨3059286,3386396⟩,
  ⟨3059243,3386359⟩,
  ⟨3059200,3386322⟩,
  ⟨3059157,3386285⟩,
  ⟨3059113,3386247⟩,
  ⟨3059070,3386210⟩,
  ⟨3059027,3386173⟩,
  ⟨3058984,3386136⟩,
  ⟨3058941,3386099⟩,
  ⟨3058898,3386062⟩,
  ⟨3058855,3386024⟩,
  ⟨3058812,3385987⟩,
  ⟨3058769,3385950⟩,
  ⟨3058726,3385913⟩,
  ⟨3058683,3385876⟩,
  ⟨3058639,3385839⟩,
  ⟨3058596,3385801⟩,
  ⟨3058553,3385764⟩,
  ⟨3058510,3385727⟩,
  ⟨3058467,3385690⟩,
  ⟨3058424,3385653⟩,
  ⟨3058381,3385616⟩,
  ⟨3058338,3385579⟩,
  ⟨3058295,3385541⟩,
  ⟨3058252,3385504⟩,
  ⟨3058209,3385467⟩,
  ⟨3058166,3385430⟩,
  ⟨3058123,3385393⟩
]

theorem screenA111900Block14752_14784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14752 screenA111900Boundary14784 screenA111900Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14752 screenA111900Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14784_14816 : List CellEndpoint := [
  ⟨3058080,3385356⟩,
  ⟨3058036,3385319⟩,
  ⟨3057993,3385281⟩,
  ⟨3057950,3385244⟩,
  ⟨3057907,3385207⟩,
  ⟨3057864,3385170⟩,
  ⟨3057821,3385133⟩,
  ⟨3057778,3385096⟩,
  ⟨3057735,3385059⟩,
  ⟨3057692,3385022⟩,
  ⟨3057649,3384985⟩,
  ⟨3057606,3384947⟩,
  ⟨3057563,3384910⟩,
  ⟨3057520,3384873⟩,
  ⟨3057477,3384836⟩,
  ⟨3057434,3384799⟩,
  ⟨3057391,3384762⟩,
  ⟨3057348,3384725⟩,
  ⟨3057305,3384688⟩,
  ⟨3057262,3384651⟩,
  ⟨3057219,3384614⟩,
  ⟨3057176,3384576⟩,
  ⟨3057133,3384539⟩,
  ⟨3057090,3384502⟩,
  ⟨3057047,3384465⟩,
  ⟨3057004,3384428⟩,
  ⟨3056961,3384391⟩,
  ⟨3056918,3384354⟩,
  ⟨3056875,3384317⟩,
  ⟨3056832,3384280⟩,
  ⟨3056789,3384243⟩,
  ⟨3056746,3384206⟩
]

theorem screenA111900Block14784_14816 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14784 screenA111900Boundary14816 screenA111900Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14784 screenA111900Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14816_14848 : List CellEndpoint := [
  ⟨3056703,3384169⟩,
  ⟨3056660,3384132⟩,
  ⟨3056617,3384095⟩,
  ⟨3056574,3384057⟩,
  ⟨3056531,3384020⟩,
  ⟨3056488,3383983⟩,
  ⟨3056445,3383946⟩,
  ⟨3056402,3383909⟩,
  ⟨3056359,3383872⟩,
  ⟨3056316,3383835⟩,
  ⟨3056273,3383798⟩,
  ⟨3056230,3383761⟩,
  ⟨3056187,3383724⟩,
  ⟨3056144,3383687⟩,
  ⟨3056101,3383650⟩,
  ⟨3056058,3383613⟩,
  ⟨3056015,3383576⟩,
  ⟨3055972,3383539⟩,
  ⟨3055929,3383502⟩,
  ⟨3055886,3383465⟩,
  ⟨3055843,3383428⟩,
  ⟨3055800,3383391⟩,
  ⟨3055757,3383354⟩,
  ⟨3055714,3383317⟩,
  ⟨3055672,3383280⟩,
  ⟨3055629,3383243⟩,
  ⟨3055586,3383206⟩,
  ⟨3055543,3383169⟩,
  ⟨3055500,3383132⟩,
  ⟨3055457,3383095⟩,
  ⟨3055414,3383058⟩,
  ⟨3055371,3383021⟩
]

theorem screenA111900Block14816_14848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14816 screenA111900Boundary14848 screenA111900Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 14816 screenA111900Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows14336_14400 : List CellEndpoint := screenA111900Rows14336_14368++screenA111900Rows14368_14400
theorem screenA111900Block14336_14400 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14336 screenA111900Boundary14400 screenA111900Rows14336_14400 :=
  screenA111900Block14336_14368.append screenA111900Block14368_14400

def screenA111900Rows14400_14464 : List CellEndpoint := screenA111900Rows14400_14432++screenA111900Rows14432_14464
theorem screenA111900Block14400_14464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14400 screenA111900Boundary14464 screenA111900Rows14400_14464 :=
  screenA111900Block14400_14432.append screenA111900Block14432_14464

def screenA111900Rows14336_14464 : List CellEndpoint := screenA111900Rows14336_14400++screenA111900Rows14400_14464
theorem screenA111900Block14336_14464 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14336 screenA111900Boundary14464 screenA111900Rows14336_14464 :=
  screenA111900Block14336_14400.append screenA111900Block14400_14464

def screenA111900Rows14464_14528 : List CellEndpoint := screenA111900Rows14464_14496++screenA111900Rows14496_14528
theorem screenA111900Block14464_14528 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14464 screenA111900Boundary14528 screenA111900Rows14464_14528 :=
  screenA111900Block14464_14496.append screenA111900Block14496_14528

def screenA111900Rows14528_14592 : List CellEndpoint := screenA111900Rows14528_14560++screenA111900Rows14560_14592
theorem screenA111900Block14528_14592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14528 screenA111900Boundary14592 screenA111900Rows14528_14592 :=
  screenA111900Block14528_14560.append screenA111900Block14560_14592

def screenA111900Rows14464_14592 : List CellEndpoint := screenA111900Rows14464_14528++screenA111900Rows14528_14592
theorem screenA111900Block14464_14592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14464 screenA111900Boundary14592 screenA111900Rows14464_14592 :=
  screenA111900Block14464_14528.append screenA111900Block14528_14592

def screenA111900Rows14336_14592 : List CellEndpoint := screenA111900Rows14336_14464++screenA111900Rows14464_14592
theorem screenA111900Block14336_14592 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14336 screenA111900Boundary14592 screenA111900Rows14336_14592 :=
  screenA111900Block14336_14464.append screenA111900Block14464_14592

def screenA111900Rows14592_14656 : List CellEndpoint := screenA111900Rows14592_14624++screenA111900Rows14624_14656
theorem screenA111900Block14592_14656 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14592 screenA111900Boundary14656 screenA111900Rows14592_14656 :=
  screenA111900Block14592_14624.append screenA111900Block14624_14656

def screenA111900Rows14656_14720 : List CellEndpoint := screenA111900Rows14656_14688++screenA111900Rows14688_14720
theorem screenA111900Block14656_14720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14656 screenA111900Boundary14720 screenA111900Rows14656_14720 :=
  screenA111900Block14656_14688.append screenA111900Block14688_14720

def screenA111900Rows14592_14720 : List CellEndpoint := screenA111900Rows14592_14656++screenA111900Rows14656_14720
theorem screenA111900Block14592_14720 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14592 screenA111900Boundary14720 screenA111900Rows14592_14720 :=
  screenA111900Block14592_14656.append screenA111900Block14656_14720

def screenA111900Rows14720_14784 : List CellEndpoint := screenA111900Rows14720_14752++screenA111900Rows14752_14784
theorem screenA111900Block14720_14784 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14720 screenA111900Boundary14784 screenA111900Rows14720_14784 :=
  screenA111900Block14720_14752.append screenA111900Block14752_14784

def screenA111900Rows14784_14848 : List CellEndpoint := screenA111900Rows14784_14816++screenA111900Rows14816_14848
theorem screenA111900Block14784_14848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14784 screenA111900Boundary14848 screenA111900Rows14784_14848 :=
  screenA111900Block14784_14816.append screenA111900Block14816_14848

def screenA111900Rows14720_14848 : List CellEndpoint := screenA111900Rows14720_14784++screenA111900Rows14784_14848
theorem screenA111900Block14720_14848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14720 screenA111900Boundary14848 screenA111900Rows14720_14848 :=
  screenA111900Block14720_14784.append screenA111900Block14784_14848

def screenA111900Rows14592_14848 : List CellEndpoint := screenA111900Rows14592_14720++screenA111900Rows14720_14848
theorem screenA111900Block14592_14848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14592 screenA111900Boundary14848 screenA111900Rows14592_14848 :=
  screenA111900Block14592_14720.append screenA111900Block14720_14848

def screenA111900Rows14336_14848 : List CellEndpoint := screenA111900Rows14336_14592++screenA111900Rows14592_14848
theorem screenA111900Block14336_14848 : GridCertificateBlock screenA111900Parameters screenA111900Boundary14336 screenA111900Boundary14848 screenA111900Rows14336_14848 :=
  screenA111900Block14336_14592.append screenA111900Block14592_14848

end V8.RealModel.ScreenGrid
