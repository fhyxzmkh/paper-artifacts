import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows09216_09248 : List CellEndpoint := [
  ⟨3386525,3679210⟩,
  ⟨3386464,3679155⟩,
  ⟨3386404,3679099⟩,
  ⟨3386343,3679044⟩,
  ⟨3386283,3678988⟩,
  ⟨3386222,3678933⟩,
  ⟨3386161,3678878⟩,
  ⟨3386101,3678823⟩,
  ⟨3386040,3678767⟩,
  ⟨3385980,3678712⟩,
  ⟨3385919,3678657⟩,
  ⟨3385859,3678601⟩,
  ⟨3385798,3678546⟩,
  ⟨3385737,3678491⟩,
  ⟨3385677,3678435⟩,
  ⟨3385616,3678380⟩,
  ⟨3385556,3678325⟩,
  ⟨3385495,3678270⟩,
  ⟨3385435,3678214⟩,
  ⟨3385374,3678159⟩,
  ⟨3385314,3678104⟩,
  ⟨3385253,3678049⟩,
  ⟨3385193,3677993⟩,
  ⟨3385132,3677938⟩,
  ⟨3385072,3677883⟩,
  ⟨3385011,3677828⟩,
  ⟨3384951,3677773⟩,
  ⟨3384890,3677717⟩,
  ⟨3384830,3677662⟩,
  ⟨3384769,3677607⟩,
  ⟨3384709,3677552⟩,
  ⟨3384648,3677497⟩
]

theorem screenA130300Block09216_09248 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary09248 screenA130300Rows09216_09248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9216 screenA130300Rows09216_09248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09248_09280 : List CellEndpoint := [
  ⟨3384588,3677441⟩,
  ⟨3384527,3677386⟩,
  ⟨3384467,3677331⟩,
  ⟨3384407,3677276⟩,
  ⟨3384346,3677221⟩,
  ⟨3384286,3677166⟩,
  ⟨3384225,3677110⟩,
  ⟨3384165,3677055⟩,
  ⟨3384104,3677000⟩,
  ⟨3384044,3676945⟩,
  ⟨3383984,3676890⟩,
  ⟨3383923,3676835⟩,
  ⟨3383863,3676780⟩,
  ⟨3383803,3676724⟩,
  ⟨3383742,3676669⟩,
  ⟨3383682,3676614⟩,
  ⟨3383621,3676559⟩,
  ⟨3383561,3676504⟩,
  ⟨3383501,3676449⟩,
  ⟨3383440,3676394⟩,
  ⟨3383380,3676339⟩,
  ⟨3383320,3676284⟩,
  ⟨3383259,3676229⟩,
  ⟨3383199,3676174⟩,
  ⟨3383139,3676118⟩,
  ⟨3383078,3676063⟩,
  ⟨3383018,3676008⟩,
  ⟨3382958,3675953⟩,
  ⟨3382897,3675898⟩,
  ⟨3382837,3675843⟩,
  ⟨3382777,3675788⟩,
  ⟨3382717,3675733⟩
]

theorem screenA130300Block09248_09280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09248 screenA130300Boundary09280 screenA130300Rows09248_09280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9248 screenA130300Rows09248_09280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09280_09312 : List CellEndpoint := [
  ⟨3382656,3675678⟩,
  ⟨3382596,3675623⟩,
  ⟨3382536,3675568⟩,
  ⟨3382475,3675513⟩,
  ⟨3382415,3675458⟩,
  ⟨3382355,3675403⟩,
  ⟨3382295,3675348⟩,
  ⟨3382234,3675293⟩,
  ⟨3382174,3675238⟩,
  ⟨3382114,3675183⟩,
  ⟨3382054,3675128⟩,
  ⟨3381994,3675073⟩,
  ⟨3381933,3675018⟩,
  ⟨3381873,3674963⟩,
  ⟨3381813,3674908⟩,
  ⟨3381753,3674854⟩,
  ⟨3381692,3674799⟩,
  ⟨3381632,3674744⟩,
  ⟨3381572,3674689⟩,
  ⟨3381512,3674634⟩,
  ⟨3381452,3674579⟩,
  ⟨3381392,3674524⟩,
  ⟨3381331,3674469⟩,
  ⟨3381271,3674414⟩,
  ⟨3381211,3674359⟩,
  ⟨3381151,3674304⟩,
  ⟨3381091,3674250⟩,
  ⟨3381031,3674195⟩,
  ⟨3380970,3674140⟩,
  ⟨3380910,3674085⟩,
  ⟨3380850,3674030⟩,
  ⟨3380790,3673975⟩
]

theorem screenA130300Block09280_09312 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09280 screenA130300Boundary09312 screenA130300Rows09280_09312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9280 screenA130300Rows09280_09312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09312_09344 : List CellEndpoint := [
  ⟨3380730,3673920⟩,
  ⟨3380670,3673866⟩,
  ⟨3380610,3673811⟩,
  ⟨3380550,3673756⟩,
  ⟨3380489,3673701⟩,
  ⟨3380429,3673646⟩,
  ⟨3380369,3673591⟩,
  ⟨3380309,3673537⟩,
  ⟨3380249,3673482⟩,
  ⟨3380189,3673427⟩,
  ⟨3380129,3673372⟩,
  ⟨3380069,3673317⟩,
  ⟨3380009,3673263⟩,
  ⟨3379949,3673208⟩,
  ⟨3379889,3673153⟩,
  ⟨3379829,3673098⟩,
  ⟨3379769,3673043⟩,
  ⟨3379709,3672989⟩,
  ⟨3379649,3672934⟩,
  ⟨3379589,3672879⟩,
  ⟨3379528,3672824⟩,
  ⟨3379468,3672770⟩,
  ⟨3379408,3672715⟩,
  ⟨3379348,3672660⟩,
  ⟨3379288,3672605⟩,
  ⟨3379228,3672551⟩,
  ⟨3379168,3672496⟩,
  ⟨3379108,3672441⟩,
  ⟨3379048,3672387⟩,
  ⟨3378988,3672332⟩,
  ⟨3378929,3672277⟩,
  ⟨3378869,3672223⟩
]

theorem screenA130300Block09312_09344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09312 screenA130300Boundary09344 screenA130300Rows09312_09344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9312 screenA130300Rows09312_09344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09344_09376 : List CellEndpoint := [
  ⟨3378809,3672168⟩,
  ⟨3378749,3672113⟩,
  ⟨3378689,3672058⟩,
  ⟨3378629,3672004⟩,
  ⟨3378569,3671949⟩,
  ⟨3378509,3671894⟩,
  ⟨3378449,3671840⟩,
  ⟨3378389,3671785⟩,
  ⟨3378329,3671731⟩,
  ⟨3378269,3671676⟩,
  ⟨3378209,3671621⟩,
  ⟨3378149,3671567⟩,
  ⟨3378089,3671512⟩,
  ⟨3378030,3671457⟩,
  ⟨3377970,3671403⟩,
  ⟨3377910,3671348⟩,
  ⟨3377850,3671294⟩,
  ⟨3377790,3671239⟩,
  ⟨3377730,3671184⟩,
  ⟨3377670,3671130⟩,
  ⟨3377610,3671075⟩,
  ⟨3377551,3671021⟩,
  ⟨3377491,3670966⟩,
  ⟨3377431,3670911⟩,
  ⟨3377371,3670857⟩,
  ⟨3377311,3670802⟩,
  ⟨3377251,3670748⟩,
  ⟨3377192,3670693⟩,
  ⟨3377132,3670639⟩,
  ⟨3377072,3670584⟩,
  ⟨3377012,3670530⟩,
  ⟨3376952,3670475⟩
]

theorem screenA130300Block09344_09376 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09344 screenA130300Boundary09376 screenA130300Rows09344_09376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9344 screenA130300Rows09344_09376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09376_09408 : List CellEndpoint := [
  ⟨3376893,3670421⟩,
  ⟨3376833,3670366⟩,
  ⟨3376773,3670311⟩,
  ⟨3376713,3670257⟩,
  ⟨3376653,3670202⟩,
  ⟨3376594,3670148⟩,
  ⟨3376534,3670093⟩,
  ⟨3376474,3670039⟩,
  ⟨3376414,3669985⟩,
  ⟨3376355,3669930⟩,
  ⟨3376295,3669876⟩,
  ⟨3376235,3669821⟩,
  ⟨3376175,3669767⟩,
  ⟨3376116,3669712⟩,
  ⟨3376056,3669658⟩,
  ⟨3375996,3669603⟩,
  ⟨3375937,3669549⟩,
  ⟨3375877,3669494⟩,
  ⟨3375817,3669440⟩,
  ⟨3375757,3669386⟩,
  ⟨3375698,3669331⟩,
  ⟨3375638,3669277⟩,
  ⟨3375578,3669222⟩,
  ⟨3375519,3669168⟩,
  ⟨3375459,3669113⟩,
  ⟨3375399,3669059⟩,
  ⟨3375340,3669005⟩,
  ⟨3375280,3668950⟩,
  ⟨3375220,3668896⟩,
  ⟨3375161,3668842⟩,
  ⟨3375101,3668787⟩,
  ⟨3375041,3668733⟩
]

theorem screenA130300Block09376_09408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09376 screenA130300Boundary09408 screenA130300Rows09376_09408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9376 screenA130300Rows09376_09408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09408_09440 : List CellEndpoint := [
  ⟨3374982,3668678⟩,
  ⟨3374922,3668624⟩,
  ⟨3374863,3668570⟩,
  ⟨3374803,3668515⟩,
  ⟨3374743,3668461⟩,
  ⟨3374684,3668407⟩,
  ⟨3374624,3668352⟩,
  ⟨3374565,3668298⟩,
  ⟨3374505,3668244⟩,
  ⟨3374445,3668189⟩,
  ⟨3374386,3668135⟩,
  ⟨3374326,3668081⟩,
  ⟨3374267,3668027⟩,
  ⟨3374207,3667972⟩,
  ⟨3374147,3667918⟩,
  ⟨3374088,3667864⟩,
  ⟨3374028,3667809⟩,
  ⟨3373969,3667755⟩,
  ⟨3373909,3667701⟩,
  ⟨3373850,3667647⟩,
  ⟨3373790,3667592⟩,
  ⟨3373731,3667538⟩,
  ⟨3373671,3667484⟩,
  ⟨3373612,3667430⟩,
  ⟨3373552,3667375⟩,
  ⟨3373493,3667321⟩,
  ⟨3373433,3667267⟩,
  ⟨3373374,3667213⟩,
  ⟨3373314,3667158⟩,
  ⟨3373255,3667104⟩,
  ⟨3373195,3667050⟩,
  ⟨3373136,3666996⟩
]

theorem screenA130300Block09408_09440 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09408 screenA130300Boundary09440 screenA130300Rows09408_09440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9408 screenA130300Rows09408_09440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09440_09472 : List CellEndpoint := [
  ⟨3373076,3666942⟩,
  ⟨3373017,3666887⟩,
  ⟨3372957,3666833⟩,
  ⟨3372898,3666779⟩,
  ⟨3372838,3666725⟩,
  ⟨3372779,3666671⟩,
  ⟨3372719,3666616⟩,
  ⟨3372660,3666562⟩,
  ⟨3372601,3666508⟩,
  ⟨3372541,3666454⟩,
  ⟨3372482,3666400⟩,
  ⟨3372422,3666346⟩,
  ⟨3372363,3666292⟩,
  ⟨3372303,3666237⟩,
  ⟨3372244,3666183⟩,
  ⟨3372185,3666129⟩,
  ⟨3372125,3666075⟩,
  ⟨3372066,3666021⟩,
  ⟨3372006,3665967⟩,
  ⟨3371947,3665913⟩,
  ⟨3371888,3665859⟩,
  ⟨3371828,3665805⟩,
  ⟨3371769,3665750⟩,
  ⟨3371710,3665696⟩,
  ⟨3371650,3665642⟩,
  ⟨3371591,3665588⟩,
  ⟨3371531,3665534⟩,
  ⟨3371472,3665480⟩,
  ⟨3371413,3665426⟩,
  ⟨3371353,3665372⟩,
  ⟨3371294,3665318⟩,
  ⟨3371235,3665264⟩
]

theorem screenA130300Block09440_09472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09440 screenA130300Boundary09472 screenA130300Rows09440_09472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9440 screenA130300Rows09440_09472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09472_09504 : List CellEndpoint := [
  ⟨3371175,3665210⟩,
  ⟨3371116,3665156⟩,
  ⟨3371057,3665102⟩,
  ⟨3370998,3665048⟩,
  ⟨3370938,3664994⟩,
  ⟨3370879,3664940⟩,
  ⟨3370820,3664886⟩,
  ⟨3370760,3664832⟩,
  ⟨3370701,3664778⟩,
  ⟨3370642,3664724⟩,
  ⟨3370583,3664670⟩,
  ⟨3370523,3664616⟩,
  ⟨3370464,3664562⟩,
  ⟨3370405,3664508⟩,
  ⟨3370346,3664454⟩,
  ⟨3370286,3664400⟩,
  ⟨3370227,3664346⟩,
  ⟨3370168,3664292⟩,
  ⟨3370109,3664238⟩,
  ⟨3370049,3664184⟩,
  ⟨3369990,3664130⟩,
  ⟨3369931,3664076⟩,
  ⟨3369872,3664022⟩,
  ⟨3369813,3663968⟩,
  ⟨3369753,3663914⟩,
  ⟨3369694,3663860⟩,
  ⟨3369635,3663807⟩,
  ⟨3369576,3663753⟩,
  ⟨3369517,3663699⟩,
  ⟨3369457,3663645⟩,
  ⟨3369398,3663591⟩,
  ⟨3369339,3663537⟩
]

theorem screenA130300Block09472_09504 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09472 screenA130300Boundary09504 screenA130300Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9472 screenA130300Rows09472_09504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09504_09536 : List CellEndpoint := [
  ⟨3369280,3663483⟩,
  ⟨3369221,3663429⟩,
  ⟨3369162,3663375⟩,
  ⟨3369102,3663322⟩,
  ⟨3369043,3663268⟩,
  ⟨3368984,3663214⟩,
  ⟨3368925,3663160⟩,
  ⟨3368866,3663106⟩,
  ⟨3368807,3663052⟩,
  ⟨3368748,3662999⟩,
  ⟨3368689,3662945⟩,
  ⟨3368629,3662891⟩,
  ⟨3368570,3662837⟩,
  ⟨3368511,3662783⟩,
  ⟨3368452,3662729⟩,
  ⟨3368393,3662676⟩,
  ⟨3368334,3662622⟩,
  ⟨3368275,3662568⟩,
  ⟨3368216,3662514⟩,
  ⟨3368157,3662460⟩,
  ⟨3368098,3662407⟩,
  ⟨3368039,3662353⟩,
  ⟨3367980,3662299⟩,
  ⟨3367921,3662245⟩,
  ⟨3367862,3662192⟩,
  ⟨3367803,3662138⟩,
  ⟨3367744,3662084⟩,
  ⟨3367685,3662030⟩,
  ⟨3367626,3661977⟩,
  ⟨3367566,3661923⟩,
  ⟨3367507,3661869⟩,
  ⟨3367448,3661815⟩
]

theorem screenA130300Block09504_09536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09504 screenA130300Boundary09536 screenA130300Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9504 screenA130300Rows09504_09536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09536_09568 : List CellEndpoint := [
  ⟨3367389,3661762⟩,
  ⟨3367330,3661708⟩,
  ⟨3367271,3661654⟩,
  ⟨3367213,3661601⟩,
  ⟨3367154,3661547⟩,
  ⟨3367095,3661493⟩,
  ⟨3367036,3661439⟩,
  ⟨3366977,3661386⟩,
  ⟨3366918,3661332⟩,
  ⟨3366859,3661278⟩,
  ⟨3366800,3661225⟩,
  ⟨3366741,3661171⟩,
  ⟨3366682,3661117⟩,
  ⟨3366623,3661064⟩,
  ⟨3366564,3661010⟩,
  ⟨3366505,3660956⟩,
  ⟨3366446,3660903⟩,
  ⟨3366387,3660849⟩,
  ⟨3366328,3660796⟩,
  ⟨3366269,3660742⟩,
  ⟨3366210,3660688⟩,
  ⟨3366152,3660635⟩,
  ⟨3366093,3660581⟩,
  ⟨3366034,3660527⟩,
  ⟨3365975,3660474⟩,
  ⟨3365916,3660420⟩,
  ⟨3365857,3660367⟩,
  ⟨3365798,3660313⟩,
  ⟨3365739,3660259⟩,
  ⟨3365680,3660206⟩,
  ⟨3365622,3660152⟩,
  ⟨3365563,3660099⟩
]

theorem screenA130300Block09536_09568 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09536 screenA130300Boundary09568 screenA130300Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9536 screenA130300Rows09536_09568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09568_09600 : List CellEndpoint := [
  ⟨3365504,3660045⟩,
  ⟨3365445,3659992⟩,
  ⟨3365386,3659938⟩,
  ⟨3365327,3659885⟩,
  ⟨3365269,3659831⟩,
  ⟨3365210,3659777⟩,
  ⟨3365151,3659724⟩,
  ⟨3365092,3659670⟩,
  ⟨3365033,3659617⟩,
  ⟨3364975,3659563⟩,
  ⟨3364916,3659510⟩,
  ⟨3364857,3659456⟩,
  ⟨3364798,3659403⟩,
  ⟨3364739,3659349⟩,
  ⟨3364681,3659296⟩,
  ⟨3364622,3659242⟩,
  ⟨3364563,3659189⟩,
  ⟨3364504,3659135⟩,
  ⟨3364446,3659082⟩,
  ⟨3364387,3659028⟩,
  ⟨3364328,3658975⟩,
  ⟨3364269,3658921⟩,
  ⟨3364210,3658868⟩,
  ⟨3364152,3658815⟩,
  ⟨3364093,3658761⟩,
  ⟨3364034,3658708⟩,
  ⟨3363976,3658654⟩,
  ⟨3363917,3658601⟩,
  ⟨3363858,3658547⟩,
  ⟨3363799,3658494⟩,
  ⟨3363741,3658441⟩,
  ⟨3363682,3658387⟩
]

theorem screenA130300Block09568_09600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09568 screenA130300Boundary09600 screenA130300Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9568 screenA130300Rows09568_09600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09600_09632 : List CellEndpoint := [
  ⟨3363623,3658334⟩,
  ⟨3363565,3658280⟩,
  ⟨3363506,3658227⟩,
  ⟨3363447,3658174⟩,
  ⟨3363389,3658120⟩,
  ⟨3363330,3658067⟩,
  ⟨3363271,3658013⟩,
  ⟨3363213,3657960⟩,
  ⟨3363154,3657907⟩,
  ⟨3363095,3657853⟩,
  ⟨3363037,3657800⟩,
  ⟨3362978,3657747⟩,
  ⟨3362919,3657693⟩,
  ⟨3362861,3657640⟩,
  ⟨3362802,3657587⟩,
  ⟨3362743,3657533⟩,
  ⟨3362685,3657480⟩,
  ⟨3362626,3657427⟩,
  ⟨3362568,3657373⟩,
  ⟨3362509,3657320⟩,
  ⟨3362450,3657267⟩,
  ⟨3362392,3657213⟩,
  ⟨3362333,3657160⟩,
  ⟨3362275,3657107⟩,
  ⟨3362216,3657053⟩,
  ⟨3362158,3657000⟩,
  ⟨3362099,3656947⟩,
  ⟨3362040,3656894⟩,
  ⟨3361982,3656840⟩,
  ⟨3361923,3656787⟩,
  ⟨3361865,3656734⟩,
  ⟨3361806,3656680⟩
]

theorem screenA130300Block09600_09632 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09600 screenA130300Boundary09632 screenA130300Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9600 screenA130300Rows09600_09632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09632_09664 : List CellEndpoint := [
  ⟨3361748,3656627⟩,
  ⟨3361689,3656574⟩,
  ⟨3361631,3656521⟩,
  ⟨3361572,3656468⟩,
  ⟨3361514,3656414⟩,
  ⟨3361455,3656361⟩,
  ⟨3361397,3656308⟩,
  ⟨3361338,3656255⟩,
  ⟨3361280,3656201⟩,
  ⟨3361221,3656148⟩,
  ⟨3361163,3656095⟩,
  ⟨3361104,3656042⟩,
  ⟨3361046,3655989⟩,
  ⟨3360987,3655935⟩,
  ⟨3360929,3655882⟩,
  ⟨3360870,3655829⟩,
  ⟨3360812,3655776⟩,
  ⟨3360753,3655723⟩,
  ⟨3360695,3655670⟩,
  ⟨3360636,3655616⟩,
  ⟨3360578,3655563⟩,
  ⟨3360519,3655510⟩,
  ⟨3360461,3655457⟩,
  ⟨3360403,3655404⟩,
  ⟨3360344,3655351⟩,
  ⟨3360286,3655298⟩,
  ⟨3360227,3655244⟩,
  ⟨3360169,3655191⟩,
  ⟨3360110,3655138⟩,
  ⟨3360052,3655085⟩,
  ⟨3359994,3655032⟩,
  ⟨3359935,3654979⟩
]

theorem screenA130300Block09632_09664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09632 screenA130300Boundary09664 screenA130300Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9632 screenA130300Rows09632_09664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09664_09696 : List CellEndpoint := [
  ⟨3359877,3654926⟩,
  ⟨3359819,3654873⟩,
  ⟨3359760,3654820⟩,
  ⟨3359702,3654766⟩,
  ⟨3359643,3654713⟩,
  ⟨3359585,3654660⟩,
  ⟨3359527,3654607⟩,
  ⟨3359468,3654554⟩,
  ⟨3359410,3654501⟩,
  ⟨3359352,3654448⟩,
  ⟨3359293,3654395⟩,
  ⟨3359235,3654342⟩,
  ⟨3359177,3654289⟩,
  ⟨3359118,3654236⟩,
  ⟨3359060,3654183⟩,
  ⟨3359002,3654130⟩,
  ⟨3358943,3654077⟩,
  ⟨3358885,3654024⟩,
  ⟨3358827,3653971⟩,
  ⟨3358768,3653918⟩,
  ⟨3358710,3653865⟩,
  ⟨3358652,3653812⟩,
  ⟨3358594,3653759⟩,
  ⟨3358535,3653706⟩,
  ⟨3358477,3653653⟩,
  ⟨3358419,3653600⟩,
  ⟨3358360,3653547⟩,
  ⟨3358302,3653494⟩,
  ⟨3358244,3653441⟩,
  ⟨3358186,3653388⟩,
  ⟨3358127,3653335⟩,
  ⟨3358069,3653282⟩
]

theorem screenA130300Block09664_09696 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09664 screenA130300Boundary09696 screenA130300Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9664 screenA130300Rows09664_09696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09696_09728 : List CellEndpoint := [
  ⟨3358011,3653229⟩,
  ⟨3357953,3653176⟩,
  ⟨3357894,3653123⟩,
  ⟨3357836,3653070⟩,
  ⟨3357778,3653017⟩,
  ⟨3357720,3652964⟩,
  ⟨3357662,3652912⟩,
  ⟨3357603,3652859⟩,
  ⟨3357545,3652806⟩,
  ⟨3357487,3652753⟩,
  ⟨3357429,3652700⟩,
  ⟨3357371,3652647⟩,
  ⟨3357313,3652594⟩,
  ⟨3357254,3652541⟩,
  ⟨3357196,3652488⟩,
  ⟨3357138,3652436⟩,
  ⟨3357080,3652383⟩,
  ⟨3357022,3652330⟩,
  ⟨3356964,3652277⟩,
  ⟨3356905,3652224⟩,
  ⟨3356847,3652171⟩,
  ⟨3356789,3652118⟩,
  ⟨3356731,3652066⟩,
  ⟨3356673,3652013⟩,
  ⟨3356615,3651960⟩,
  ⟨3356557,3651907⟩,
  ⟨3356499,3651854⟩,
  ⟨3356440,3651801⟩,
  ⟨3356382,3651749⟩,
  ⟨3356324,3651696⟩,
  ⟨3356266,3651643⟩,
  ⟨3356208,3651590⟩
]

theorem screenA130300Block09696_09728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09696 screenA130300Boundary09728 screenA130300Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 9696 screenA130300Rows09696_09728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows09216_09280 : List CellEndpoint := screenA130300Rows09216_09248++screenA130300Rows09248_09280
theorem screenA130300Block09216_09280 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary09280 screenA130300Rows09216_09280 :=
  screenA130300Block09216_09248.append screenA130300Block09248_09280

def screenA130300Rows09280_09344 : List CellEndpoint := screenA130300Rows09280_09312++screenA130300Rows09312_09344
theorem screenA130300Block09280_09344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09280 screenA130300Boundary09344 screenA130300Rows09280_09344 :=
  screenA130300Block09280_09312.append screenA130300Block09312_09344

def screenA130300Rows09216_09344 : List CellEndpoint := screenA130300Rows09216_09280++screenA130300Rows09280_09344
theorem screenA130300Block09216_09344 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary09344 screenA130300Rows09216_09344 :=
  screenA130300Block09216_09280.append screenA130300Block09280_09344

def screenA130300Rows09344_09408 : List CellEndpoint := screenA130300Rows09344_09376++screenA130300Rows09376_09408
theorem screenA130300Block09344_09408 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09344 screenA130300Boundary09408 screenA130300Rows09344_09408 :=
  screenA130300Block09344_09376.append screenA130300Block09376_09408

def screenA130300Rows09408_09472 : List CellEndpoint := screenA130300Rows09408_09440++screenA130300Rows09440_09472
theorem screenA130300Block09408_09472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09408 screenA130300Boundary09472 screenA130300Rows09408_09472 :=
  screenA130300Block09408_09440.append screenA130300Block09440_09472

def screenA130300Rows09344_09472 : List CellEndpoint := screenA130300Rows09344_09408++screenA130300Rows09408_09472
theorem screenA130300Block09344_09472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09344 screenA130300Boundary09472 screenA130300Rows09344_09472 :=
  screenA130300Block09344_09408.append screenA130300Block09408_09472

def screenA130300Rows09216_09472 : List CellEndpoint := screenA130300Rows09216_09344++screenA130300Rows09344_09472
theorem screenA130300Block09216_09472 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary09472 screenA130300Rows09216_09472 :=
  screenA130300Block09216_09344.append screenA130300Block09344_09472

def screenA130300Rows09472_09536 : List CellEndpoint := screenA130300Rows09472_09504++screenA130300Rows09504_09536
theorem screenA130300Block09472_09536 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09472 screenA130300Boundary09536 screenA130300Rows09472_09536 :=
  screenA130300Block09472_09504.append screenA130300Block09504_09536

def screenA130300Rows09536_09600 : List CellEndpoint := screenA130300Rows09536_09568++screenA130300Rows09568_09600
theorem screenA130300Block09536_09600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09536 screenA130300Boundary09600 screenA130300Rows09536_09600 :=
  screenA130300Block09536_09568.append screenA130300Block09568_09600

def screenA130300Rows09472_09600 : List CellEndpoint := screenA130300Rows09472_09536++screenA130300Rows09536_09600
theorem screenA130300Block09472_09600 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09472 screenA130300Boundary09600 screenA130300Rows09472_09600 :=
  screenA130300Block09472_09536.append screenA130300Block09536_09600

def screenA130300Rows09600_09664 : List CellEndpoint := screenA130300Rows09600_09632++screenA130300Rows09632_09664
theorem screenA130300Block09600_09664 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09600 screenA130300Boundary09664 screenA130300Rows09600_09664 :=
  screenA130300Block09600_09632.append screenA130300Block09632_09664

def screenA130300Rows09664_09728 : List CellEndpoint := screenA130300Rows09664_09696++screenA130300Rows09696_09728
theorem screenA130300Block09664_09728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09664 screenA130300Boundary09728 screenA130300Rows09664_09728 :=
  screenA130300Block09664_09696.append screenA130300Block09696_09728

def screenA130300Rows09600_09728 : List CellEndpoint := screenA130300Rows09600_09664++screenA130300Rows09664_09728
theorem screenA130300Block09600_09728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09600 screenA130300Boundary09728 screenA130300Rows09600_09728 :=
  screenA130300Block09600_09664.append screenA130300Block09664_09728

def screenA130300Rows09472_09728 : List CellEndpoint := screenA130300Rows09472_09600++screenA130300Rows09600_09728
theorem screenA130300Block09472_09728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09472 screenA130300Boundary09728 screenA130300Rows09472_09728 :=
  screenA130300Block09472_09600.append screenA130300Block09600_09728

def screenA130300Rows09216_09728 : List CellEndpoint := screenA130300Rows09216_09472++screenA130300Rows09472_09728
theorem screenA130300Block09216_09728 : GridCertificateBlock screenA130300Parameters screenA130300Boundary09216 screenA130300Boundary09728 screenA130300Rows09216_09728 :=
  screenA130300Block09216_09472.append screenA130300Block09472_09728

end V8.RealModel.ScreenGrid
