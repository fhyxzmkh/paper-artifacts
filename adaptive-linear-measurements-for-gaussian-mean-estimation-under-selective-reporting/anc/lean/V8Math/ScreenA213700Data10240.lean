import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows10240_10272 : List CellEndpoint := [
  ⟨3470645,3757599⟩,
  ⟨3470592,3757550⟩,
  ⟨3470539,3757501⟩,
  ⟨3470485,3757452⟩,
  ⟨3470432,3757404⟩,
  ⟨3470378,3757355⟩,
  ⟨3470325,3757306⟩,
  ⟨3470271,3757257⟩,
  ⟨3470218,3757208⟩,
  ⟨3470164,3757159⟩,
  ⟨3470111,3757110⟩,
  ⟨3470058,3757062⟩,
  ⟨3470004,3757013⟩,
  ⟨3469951,3756964⟩,
  ⟨3469897,3756915⟩,
  ⟨3469844,3756866⟩,
  ⟨3469791,3756817⟩,
  ⟨3469737,3756769⟩,
  ⟨3469684,3756720⟩,
  ⟨3469630,3756671⟩,
  ⟨3469577,3756622⟩,
  ⟨3469524,3756573⟩,
  ⟨3469470,3756525⟩,
  ⟨3469417,3756476⟩,
  ⟨3469363,3756427⟩,
  ⟨3469310,3756378⟩,
  ⟨3469257,3756329⟩,
  ⟨3469203,3756281⟩,
  ⟨3469150,3756232⟩,
  ⟨3469097,3756183⟩,
  ⟨3469043,3756134⟩,
  ⟨3468990,3756086⟩
]

theorem screenA213700Block10240_10272 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary10272 screenA213700Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10240 screenA213700Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10272_10304 : List CellEndpoint := [
  ⟨3468937,3756037⟩,
  ⟨3468883,3755988⟩,
  ⟨3468830,3755939⟩,
  ⟨3468777,3755891⟩,
  ⟨3468723,3755842⟩,
  ⟨3468670,3755793⟩,
  ⟨3468617,3755744⟩,
  ⟨3468563,3755696⟩,
  ⟨3468510,3755647⟩,
  ⟨3468457,3755598⟩,
  ⟨3468404,3755549⟩,
  ⟨3468350,3755501⟩,
  ⟨3468297,3755452⟩,
  ⟨3468244,3755403⟩,
  ⟨3468191,3755355⟩,
  ⟨3468137,3755306⟩,
  ⟨3468084,3755257⟩,
  ⟨3468031,3755209⟩,
  ⟨3467977,3755160⟩,
  ⟨3467924,3755111⟩,
  ⟨3467871,3755063⟩,
  ⟨3467818,3755014⟩,
  ⟨3467764,3754965⟩,
  ⟨3467711,3754917⟩,
  ⟨3467658,3754868⟩,
  ⟨3467605,3754819⟩,
  ⟨3467552,3754771⟩,
  ⟨3467498,3754722⟩,
  ⟨3467445,3754673⟩,
  ⟨3467392,3754625⟩,
  ⟨3467339,3754576⟩,
  ⟨3467285,3754527⟩
]

theorem screenA213700Block10272_10304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10272 screenA213700Boundary10304 screenA213700Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10272 screenA213700Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10304_10336 : List CellEndpoint := [
  ⟨3467232,3754479⟩,
  ⟨3467179,3754430⟩,
  ⟨3467126,3754382⟩,
  ⟨3467073,3754333⟩,
  ⟨3467019,3754284⟩,
  ⟨3466966,3754236⟩,
  ⟨3466913,3754187⟩,
  ⟨3466860,3754139⟩,
  ⟨3466807,3754090⟩,
  ⟨3466754,3754041⟩,
  ⟨3466700,3753993⟩,
  ⟨3466647,3753944⟩,
  ⟨3466594,3753896⟩,
  ⟨3466541,3753847⟩,
  ⟨3466488,3753799⟩,
  ⟨3466435,3753750⟩,
  ⟨3466382,3753701⟩,
  ⟨3466328,3753653⟩,
  ⟨3466275,3753604⟩,
  ⟨3466222,3753556⟩,
  ⟨3466169,3753507⟩,
  ⟨3466116,3753459⟩,
  ⟨3466063,3753410⟩,
  ⟨3466010,3753362⟩,
  ⟨3465957,3753313⟩,
  ⟨3465903,3753265⟩,
  ⟨3465850,3753216⟩,
  ⟨3465797,3753168⟩,
  ⟨3465744,3753119⟩,
  ⟨3465691,3753071⟩,
  ⟨3465638,3753022⟩,
  ⟨3465585,3752974⟩
]

theorem screenA213700Block10304_10336 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10304 screenA213700Boundary10336 screenA213700Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10304 screenA213700Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10336_10368 : List CellEndpoint := [
  ⟨3465532,3752925⟩,
  ⟨3465479,3752877⟩,
  ⟨3465426,3752828⟩,
  ⟨3465373,3752780⟩,
  ⟨3465320,3752731⟩,
  ⟨3465267,3752683⟩,
  ⟨3465214,3752634⟩,
  ⟨3465160,3752586⟩,
  ⟨3465107,3752537⟩,
  ⟨3465054,3752489⟩,
  ⟨3465001,3752440⟩,
  ⟨3464948,3752392⟩,
  ⟨3464895,3752343⟩,
  ⟨3464842,3752295⟩,
  ⟨3464789,3752247⟩,
  ⟨3464736,3752198⟩,
  ⟨3464683,3752150⟩,
  ⟨3464630,3752101⟩,
  ⟨3464577,3752053⟩,
  ⟨3464524,3752005⟩,
  ⟨3464471,3751956⟩,
  ⟨3464418,3751908⟩,
  ⟨3464365,3751859⟩,
  ⟨3464312,3751811⟩,
  ⟨3464259,3751763⟩,
  ⟨3464206,3751714⟩,
  ⟨3464153,3751666⟩,
  ⟨3464100,3751617⟩,
  ⟨3464047,3751569⟩,
  ⟨3463995,3751521⟩,
  ⟨3463942,3751472⟩,
  ⟨3463889,3751424⟩
]

theorem screenA213700Block10336_10368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10336 screenA213700Boundary10368 screenA213700Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10336 screenA213700Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10368_10400 : List CellEndpoint := [
  ⟨3463836,3751376⟩,
  ⟨3463783,3751327⟩,
  ⟨3463730,3751279⟩,
  ⟨3463677,3751230⟩,
  ⟨3463624,3751182⟩,
  ⟨3463571,3751134⟩,
  ⟨3463518,3751085⟩,
  ⟨3463465,3751037⟩,
  ⟨3463412,3750989⟩,
  ⟨3463359,3750941⟩,
  ⟨3463306,3750892⟩,
  ⟨3463254,3750844⟩,
  ⟨3463201,3750796⟩,
  ⟨3463148,3750747⟩,
  ⟨3463095,3750699⟩,
  ⟨3463042,3750651⟩,
  ⟨3462989,3750602⟩,
  ⟨3462936,3750554⟩,
  ⟨3462883,3750506⟩,
  ⟨3462831,3750458⟩,
  ⟨3462778,3750409⟩,
  ⟨3462725,3750361⟩,
  ⟨3462672,3750313⟩,
  ⟨3462619,3750264⟩,
  ⟨3462566,3750216⟩,
  ⟨3462513,3750168⟩,
  ⟨3462461,3750120⟩,
  ⟨3462408,3750071⟩,
  ⟨3462355,3750023⟩,
  ⟨3462302,3749975⟩,
  ⟨3462249,3749927⟩,
  ⟨3462197,3749878⟩
]

theorem screenA213700Block10368_10400 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10368 screenA213700Boundary10400 screenA213700Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10368 screenA213700Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10400_10432 : List CellEndpoint := [
  ⟨3462144,3749830⟩,
  ⟨3462091,3749782⟩,
  ⟨3462038,3749734⟩,
  ⟨3461985,3749686⟩,
  ⟨3461933,3749637⟩,
  ⟨3461880,3749589⟩,
  ⟨3461827,3749541⟩,
  ⟨3461774,3749493⟩,
  ⟨3461721,3749445⟩,
  ⟨3461669,3749396⟩,
  ⟨3461616,3749348⟩,
  ⟨3461563,3749300⟩,
  ⟨3461510,3749252⟩,
  ⟨3461458,3749204⟩,
  ⟨3461405,3749155⟩,
  ⟨3461352,3749107⟩,
  ⟨3461299,3749059⟩,
  ⟨3461247,3749011⟩,
  ⟨3461194,3748963⟩,
  ⟨3461141,3748915⟩,
  ⟨3461088,3748867⟩,
  ⟨3461036,3748818⟩,
  ⟨3460983,3748770⟩,
  ⟨3460930,3748722⟩,
  ⟨3460877,3748674⟩,
  ⟨3460825,3748626⟩,
  ⟨3460772,3748578⟩,
  ⟨3460719,3748530⟩,
  ⟨3460667,3748482⟩,
  ⟨3460614,3748433⟩,
  ⟨3460561,3748385⟩,
  ⟨3460509,3748337⟩
]

theorem screenA213700Block10400_10432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10400 screenA213700Boundary10432 screenA213700Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10400 screenA213700Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10432_10464 : List CellEndpoint := [
  ⟨3460456,3748289⟩,
  ⟨3460403,3748241⟩,
  ⟨3460350,3748193⟩,
  ⟨3460298,3748145⟩,
  ⟨3460245,3748097⟩,
  ⟨3460192,3748049⟩,
  ⟨3460140,3748001⟩,
  ⟨3460087,3747953⟩,
  ⟨3460034,3747904⟩,
  ⟨3459982,3747856⟩,
  ⟨3459929,3747808⟩,
  ⟨3459877,3747760⟩,
  ⟨3459824,3747712⟩,
  ⟨3459771,3747664⟩,
  ⟨3459719,3747616⟩,
  ⟨3459666,3747568⟩,
  ⟨3459613,3747520⟩,
  ⟨3459561,3747472⟩,
  ⟨3459508,3747424⟩,
  ⟨3459456,3747376⟩,
  ⟨3459403,3747328⟩,
  ⟨3459350,3747280⟩,
  ⟨3459298,3747232⟩,
  ⟨3459245,3747184⟩,
  ⟨3459193,3747136⟩,
  ⟨3459140,3747088⟩,
  ⟨3459087,3747040⟩,
  ⟨3459035,3746992⟩,
  ⟨3458982,3746944⟩,
  ⟨3458930,3746896⟩,
  ⟨3458877,3746848⟩,
  ⟨3458824,3746800⟩
]

theorem screenA213700Block10432_10464 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10432 screenA213700Boundary10464 screenA213700Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10432 screenA213700Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10464_10496 : List CellEndpoint := [
  ⟨3458772,3746752⟩,
  ⟨3458719,3746704⟩,
  ⟨3458667,3746656⟩,
  ⟨3458614,3746608⟩,
  ⟨3458562,3746560⟩,
  ⟨3458509,3746512⟩,
  ⟨3458457,3746464⟩,
  ⟨3458404,3746416⟩,
  ⟨3458352,3746369⟩,
  ⟨3458299,3746321⟩,
  ⟨3458247,3746273⟩,
  ⟨3458194,3746225⟩,
  ⟨3458142,3746177⟩,
  ⟨3458089,3746129⟩,
  ⟨3458037,3746081⟩,
  ⟨3457984,3746033⟩,
  ⟨3457932,3745985⟩,
  ⟨3457879,3745937⟩,
  ⟨3457827,3745889⟩,
  ⟨3457774,3745842⟩,
  ⟨3457722,3745794⟩,
  ⟨3457669,3745746⟩,
  ⟨3457617,3745698⟩,
  ⟨3457564,3745650⟩,
  ⟨3457512,3745602⟩,
  ⟨3457459,3745554⟩,
  ⟨3457407,3745506⟩,
  ⟨3457354,3745459⟩,
  ⟨3457302,3745411⟩,
  ⟨3457250,3745363⟩,
  ⟨3457197,3745315⟩,
  ⟨3457145,3745267⟩
]

theorem screenA213700Block10464_10496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10464 screenA213700Boundary10496 screenA213700Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10464 screenA213700Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10496_10528 : List CellEndpoint := [
  ⟨3457092,3745219⟩,
  ⟨3457040,3745171⟩,
  ⟨3456987,3745124⟩,
  ⟨3456935,3745076⟩,
  ⟨3456883,3745028⟩,
  ⟨3456830,3744980⟩,
  ⟨3456778,3744932⟩,
  ⟨3456725,3744885⟩,
  ⟨3456673,3744837⟩,
  ⟨3456621,3744789⟩,
  ⟨3456568,3744741⟩,
  ⟨3456516,3744693⟩,
  ⟨3456463,3744646⟩,
  ⟨3456411,3744598⟩,
  ⟨3456359,3744550⟩,
  ⟨3456306,3744502⟩,
  ⟨3456254,3744454⟩,
  ⟨3456202,3744407⟩,
  ⟨3456149,3744359⟩,
  ⟨3456097,3744311⟩,
  ⟨3456045,3744263⟩,
  ⟨3455992,3744216⟩,
  ⟨3455940,3744168⟩,
  ⟨3455888,3744120⟩,
  ⟨3455835,3744072⟩,
  ⟨3455783,3744025⟩,
  ⟨3455731,3743977⟩,
  ⟨3455678,3743929⟩,
  ⟨3455626,3743881⟩,
  ⟨3455574,3743834⟩,
  ⟨3455521,3743786⟩,
  ⟨3455469,3743738⟩
]

theorem screenA213700Block10496_10528 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10496 screenA213700Boundary10528 screenA213700Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10496 screenA213700Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10528_10560 : List CellEndpoint := [
  ⟨3455417,3743691⟩,
  ⟨3455364,3743643⟩,
  ⟨3455312,3743595⟩,
  ⟨3455260,3743547⟩,
  ⟨3455208,3743500⟩,
  ⟨3455155,3743452⟩,
  ⟨3455103,3743404⟩,
  ⟨3455051,3743357⟩,
  ⟨3454998,3743309⟩,
  ⟨3454946,3743261⟩,
  ⟨3454894,3743214⟩,
  ⟨3454842,3743166⟩,
  ⟨3454789,3743118⟩,
  ⟨3454737,3743071⟩,
  ⟨3454685,3743023⟩,
  ⟨3454633,3742975⟩,
  ⟨3454580,3742928⟩,
  ⟨3454528,3742880⟩,
  ⟨3454476,3742832⟩,
  ⟨3454424,3742785⟩,
  ⟨3454371,3742737⟩,
  ⟨3454319,3742690⟩,
  ⟨3454267,3742642⟩,
  ⟨3454215,3742594⟩,
  ⟨3454163,3742547⟩,
  ⟨3454110,3742499⟩,
  ⟨3454058,3742452⟩,
  ⟨3454006,3742404⟩,
  ⟨3453954,3742356⟩,
  ⟨3453902,3742309⟩,
  ⟨3453849,3742261⟩,
  ⟨3453797,3742214⟩
]

theorem screenA213700Block10528_10560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10528 screenA213700Boundary10560 screenA213700Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10528 screenA213700Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10560_10592 : List CellEndpoint := [
  ⟨3453745,3742166⟩,
  ⟨3453693,3742118⟩,
  ⟨3453641,3742071⟩,
  ⟨3453588,3742023⟩,
  ⟨3453536,3741976⟩,
  ⟨3453484,3741928⟩,
  ⟨3453432,3741881⟩,
  ⟨3453380,3741833⟩,
  ⟨3453328,3741785⟩,
  ⟨3453275,3741738⟩,
  ⟨3453223,3741690⟩,
  ⟨3453171,3741643⟩,
  ⟨3453119,3741595⟩,
  ⟨3453067,3741548⟩,
  ⟨3453015,3741500⟩,
  ⟨3452963,3741453⟩,
  ⟨3452911,3741405⟩,
  ⟨3452858,3741358⟩,
  ⟨3452806,3741310⟩,
  ⟨3452754,3741263⟩,
  ⟨3452702,3741215⟩,
  ⟨3452650,3741168⟩,
  ⟨3452598,3741120⟩,
  ⟨3452546,3741073⟩,
  ⟨3452494,3741025⟩,
  ⟨3452442,3740978⟩,
  ⟨3452390,3740930⟩,
  ⟨3452337,3740883⟩,
  ⟨3452285,3740835⟩,
  ⟨3452233,3740788⟩,
  ⟨3452181,3740740⟩,
  ⟨3452129,3740693⟩
]

theorem screenA213700Block10560_10592 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10560 screenA213700Boundary10592 screenA213700Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10560 screenA213700Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10592_10624 : List CellEndpoint := [
  ⟨3452077,3740645⟩,
  ⟨3452025,3740598⟩,
  ⟨3451973,3740550⟩,
  ⟨3451921,3740503⟩,
  ⟨3451869,3740456⟩,
  ⟨3451817,3740408⟩,
  ⟨3451765,3740361⟩,
  ⟨3451713,3740313⟩,
  ⟨3451661,3740266⟩,
  ⟨3451609,3740218⟩,
  ⟨3451557,3740171⟩,
  ⟨3451505,3740124⟩,
  ⟨3451453,3740076⟩,
  ⟨3451401,3740029⟩,
  ⟨3451349,3739981⟩,
  ⟨3451297,3739934⟩,
  ⟨3451245,3739887⟩,
  ⟨3451193,3739839⟩,
  ⟨3451141,3739792⟩,
  ⟨3451089,3739744⟩,
  ⟨3451037,3739697⟩,
  ⟨3450985,3739650⟩,
  ⟨3450933,3739602⟩,
  ⟨3450881,3739555⟩,
  ⟨3450829,3739508⟩,
  ⟨3450777,3739460⟩,
  ⟨3450725,3739413⟩,
  ⟨3450673,3739366⟩,
  ⟨3450621,3739318⟩,
  ⟨3450569,3739271⟩,
  ⟨3450517,3739224⟩,
  ⟨3450465,3739176⟩
]

theorem screenA213700Block10592_10624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10592 screenA213700Boundary10624 screenA213700Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10592 screenA213700Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10624_10656 : List CellEndpoint := [
  ⟨3450414,3739129⟩,
  ⟨3450362,3739082⟩,
  ⟨3450310,3739034⟩,
  ⟨3450258,3738987⟩,
  ⟨3450206,3738940⟩,
  ⟨3450154,3738892⟩,
  ⟨3450102,3738845⟩,
  ⟨3450050,3738798⟩,
  ⟨3449998,3738750⟩,
  ⟨3449946,3738703⟩,
  ⟨3449894,3738656⟩,
  ⟨3449843,3738608⟩,
  ⟨3449791,3738561⟩,
  ⟨3449739,3738514⟩,
  ⟨3449687,3738467⟩,
  ⟨3449635,3738419⟩,
  ⟨3449583,3738372⟩,
  ⟨3449531,3738325⟩,
  ⟨3449480,3738278⟩,
  ⟨3449428,3738230⟩,
  ⟨3449376,3738183⟩,
  ⟨3449324,3738136⟩,
  ⟨3449272,3738089⟩,
  ⟨3449220,3738041⟩,
  ⟨3449169,3737994⟩,
  ⟨3449117,3737947⟩,
  ⟨3449065,3737900⟩,
  ⟨3449013,3737852⟩,
  ⟨3448961,3737805⟩,
  ⟨3448909,3737758⟩,
  ⟨3448858,3737711⟩,
  ⟨3448806,3737664⟩
]

theorem screenA213700Block10624_10656 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10624 screenA213700Boundary10656 screenA213700Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10624 screenA213700Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10656_10688 : List CellEndpoint := [
  ⟨3448754,3737616⟩,
  ⟨3448702,3737569⟩,
  ⟨3448650,3737522⟩,
  ⟨3448599,3737475⟩,
  ⟨3448547,3737428⟩,
  ⟨3448495,3737380⟩,
  ⟨3448443,3737333⟩,
  ⟨3448391,3737286⟩,
  ⟨3448340,3737239⟩,
  ⟨3448288,3737192⟩,
  ⟨3448236,3737144⟩,
  ⟨3448184,3737097⟩,
  ⟨3448133,3737050⟩,
  ⟨3448081,3737003⟩,
  ⟨3448029,3736956⟩,
  ⟨3447977,3736909⟩,
  ⟨3447926,3736862⟩,
  ⟨3447874,3736814⟩,
  ⟨3447822,3736767⟩,
  ⟨3447770,3736720⟩,
  ⟨3447719,3736673⟩,
  ⟨3447667,3736626⟩,
  ⟨3447615,3736579⟩,
  ⟨3447563,3736532⟩,
  ⟨3447512,3736485⟩,
  ⟨3447460,3736437⟩,
  ⟨3447408,3736390⟩,
  ⟨3447357,3736343⟩,
  ⟨3447305,3736296⟩,
  ⟨3447253,3736249⟩,
  ⟨3447201,3736202⟩,
  ⟨3447150,3736155⟩
]

theorem screenA213700Block10656_10688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10656 screenA213700Boundary10688 screenA213700Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10656 screenA213700Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10688_10720 : List CellEndpoint := [
  ⟨3447098,3736108⟩,
  ⟨3447046,3736061⟩,
  ⟨3446995,3736014⟩,
  ⟨3446943,3735967⟩,
  ⟨3446891,3735920⟩,
  ⟨3446840,3735872⟩,
  ⟨3446788,3735825⟩,
  ⟨3446736,3735778⟩,
  ⟨3446685,3735731⟩,
  ⟨3446633,3735684⟩,
  ⟨3446581,3735637⟩,
  ⟨3446530,3735590⟩,
  ⟨3446478,3735543⟩,
  ⟨3446426,3735496⟩,
  ⟨3446375,3735449⟩,
  ⟨3446323,3735402⟩,
  ⟨3446272,3735355⟩,
  ⟨3446220,3735308⟩,
  ⟨3446168,3735261⟩,
  ⟨3446117,3735214⟩,
  ⟨3446065,3735167⟩,
  ⟨3446013,3735120⟩,
  ⟨3445962,3735073⟩,
  ⟨3445910,3735026⟩,
  ⟨3445859,3734979⟩,
  ⟨3445807,3734932⟩,
  ⟨3445755,3734885⟩,
  ⟨3445704,3734838⟩,
  ⟨3445652,3734791⟩,
  ⟨3445601,3734744⟩,
  ⟨3445549,3734697⟩,
  ⟨3445498,3734650⟩
]

theorem screenA213700Block10688_10720 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10688 screenA213700Boundary10720 screenA213700Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10688 screenA213700Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10720_10752 : List CellEndpoint := [
  ⟨3445446,3734603⟩,
  ⟨3445394,3734556⟩,
  ⟨3445343,3734509⟩,
  ⟨3445291,3734462⟩,
  ⟨3445240,3734415⟩,
  ⟨3445188,3734369⟩,
  ⟨3445137,3734322⟩,
  ⟨3445085,3734275⟩,
  ⟨3445034,3734228⟩,
  ⟨3444982,3734181⟩,
  ⟨3444931,3734134⟩,
  ⟨3444879,3734087⟩,
  ⟨3444828,3734040⟩,
  ⟨3444776,3733993⟩,
  ⟨3444725,3733946⟩,
  ⟨3444673,3733899⟩,
  ⟨3444622,3733852⟩,
  ⟨3444570,3733806⟩,
  ⟨3444519,3733759⟩,
  ⟨3444467,3733712⟩,
  ⟨3444416,3733665⟩,
  ⟨3444364,3733618⟩,
  ⟨3444313,3733571⟩,
  ⟨3444261,3733524⟩,
  ⟨3444210,3733477⟩,
  ⟨3444158,3733431⟩,
  ⟨3444107,3733384⟩,
  ⟨3444055,3733337⟩,
  ⟨3444004,3733290⟩,
  ⟨3443952,3733243⟩,
  ⟨3443901,3733196⟩,
  ⟨3443850,3733149⟩
]

theorem screenA213700Block10720_10752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10720 screenA213700Boundary10752 screenA213700Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 10720 screenA213700Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows10240_10304 : List CellEndpoint := screenA213700Rows10240_10272++screenA213700Rows10272_10304
theorem screenA213700Block10240_10304 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary10304 screenA213700Rows10240_10304 :=
  screenA213700Block10240_10272.append screenA213700Block10272_10304

def screenA213700Rows10304_10368 : List CellEndpoint := screenA213700Rows10304_10336++screenA213700Rows10336_10368
theorem screenA213700Block10304_10368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10304 screenA213700Boundary10368 screenA213700Rows10304_10368 :=
  screenA213700Block10304_10336.append screenA213700Block10336_10368

def screenA213700Rows10240_10368 : List CellEndpoint := screenA213700Rows10240_10304++screenA213700Rows10304_10368
theorem screenA213700Block10240_10368 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary10368 screenA213700Rows10240_10368 :=
  screenA213700Block10240_10304.append screenA213700Block10304_10368

def screenA213700Rows10368_10432 : List CellEndpoint := screenA213700Rows10368_10400++screenA213700Rows10400_10432
theorem screenA213700Block10368_10432 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10368 screenA213700Boundary10432 screenA213700Rows10368_10432 :=
  screenA213700Block10368_10400.append screenA213700Block10400_10432

def screenA213700Rows10432_10496 : List CellEndpoint := screenA213700Rows10432_10464++screenA213700Rows10464_10496
theorem screenA213700Block10432_10496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10432 screenA213700Boundary10496 screenA213700Rows10432_10496 :=
  screenA213700Block10432_10464.append screenA213700Block10464_10496

def screenA213700Rows10368_10496 : List CellEndpoint := screenA213700Rows10368_10432++screenA213700Rows10432_10496
theorem screenA213700Block10368_10496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10368 screenA213700Boundary10496 screenA213700Rows10368_10496 :=
  screenA213700Block10368_10432.append screenA213700Block10432_10496

def screenA213700Rows10240_10496 : List CellEndpoint := screenA213700Rows10240_10368++screenA213700Rows10368_10496
theorem screenA213700Block10240_10496 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary10496 screenA213700Rows10240_10496 :=
  screenA213700Block10240_10368.append screenA213700Block10368_10496

def screenA213700Rows10496_10560 : List CellEndpoint := screenA213700Rows10496_10528++screenA213700Rows10528_10560
theorem screenA213700Block10496_10560 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10496 screenA213700Boundary10560 screenA213700Rows10496_10560 :=
  screenA213700Block10496_10528.append screenA213700Block10528_10560

def screenA213700Rows10560_10624 : List CellEndpoint := screenA213700Rows10560_10592++screenA213700Rows10592_10624
theorem screenA213700Block10560_10624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10560 screenA213700Boundary10624 screenA213700Rows10560_10624 :=
  screenA213700Block10560_10592.append screenA213700Block10592_10624

def screenA213700Rows10496_10624 : List CellEndpoint := screenA213700Rows10496_10560++screenA213700Rows10560_10624
theorem screenA213700Block10496_10624 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10496 screenA213700Boundary10624 screenA213700Rows10496_10624 :=
  screenA213700Block10496_10560.append screenA213700Block10560_10624

def screenA213700Rows10624_10688 : List CellEndpoint := screenA213700Rows10624_10656++screenA213700Rows10656_10688
theorem screenA213700Block10624_10688 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10624 screenA213700Boundary10688 screenA213700Rows10624_10688 :=
  screenA213700Block10624_10656.append screenA213700Block10656_10688

def screenA213700Rows10688_10752 : List CellEndpoint := screenA213700Rows10688_10720++screenA213700Rows10720_10752
theorem screenA213700Block10688_10752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10688 screenA213700Boundary10752 screenA213700Rows10688_10752 :=
  screenA213700Block10688_10720.append screenA213700Block10720_10752

def screenA213700Rows10624_10752 : List CellEndpoint := screenA213700Rows10624_10688++screenA213700Rows10688_10752
theorem screenA213700Block10624_10752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10624 screenA213700Boundary10752 screenA213700Rows10624_10752 :=
  screenA213700Block10624_10688.append screenA213700Block10688_10752

def screenA213700Rows10496_10752 : List CellEndpoint := screenA213700Rows10496_10624++screenA213700Rows10624_10752
theorem screenA213700Block10496_10752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10496 screenA213700Boundary10752 screenA213700Rows10496_10752 :=
  screenA213700Block10496_10624.append screenA213700Block10624_10752

def screenA213700Rows10240_10752 : List CellEndpoint := screenA213700Rows10240_10496++screenA213700Rows10496_10752
theorem screenA213700Block10240_10752 : GridCertificateBlock screenA213700Parameters screenA213700Boundary10240 screenA213700Boundary10752 screenA213700Rows10240_10752 :=
  screenA213700Block10240_10496.append screenA213700Block10496_10752

end V8.RealModel.ScreenGrid
