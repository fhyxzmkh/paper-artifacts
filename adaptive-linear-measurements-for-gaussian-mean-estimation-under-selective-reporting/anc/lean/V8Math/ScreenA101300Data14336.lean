import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows14336_14368 : List CellEndpoint := [
  ⟨3045370,3374414⟩,
  ⟨3045326,3374376⟩,
  ⟨3045281,3374337⟩,
  ⟨3045236,3374299⟩,
  ⟨3045192,3374260⟩,
  ⟨3045147,3374222⟩,
  ⟨3045102,3374184⟩,
  ⟨3045058,3374145⟩,
  ⟨3045013,3374107⟩,
  ⟨3044968,3374068⟩,
  ⟨3044924,3374030⟩,
  ⟨3044879,3373992⟩,
  ⟨3044835,3373953⟩,
  ⟨3044790,3373915⟩,
  ⟨3044745,3373877⟩,
  ⟨3044701,3373838⟩,
  ⟨3044656,3373800⟩,
  ⟨3044611,3373762⟩,
  ⟨3044567,3373723⟩,
  ⟨3044522,3373685⟩,
  ⟨3044477,3373646⟩,
  ⟨3044433,3373608⟩,
  ⟨3044388,3373570⟩,
  ⟨3044344,3373531⟩,
  ⟨3044299,3373493⟩,
  ⟨3044254,3373455⟩,
  ⟨3044210,3373416⟩,
  ⟨3044165,3373378⟩,
  ⟨3044121,3373340⟩,
  ⟨3044076,3373301⟩,
  ⟨3044031,3373263⟩,
  ⟨3043987,3373225⟩
]

theorem screenA101300Block14336_14368 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14336 screenA101300Boundary14368 screenA101300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14336 screenA101300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14368_14400 : List CellEndpoint := [
  ⟨3043942,3373186⟩,
  ⟨3043898,3373148⟩,
  ⟨3043853,3373110⟩,
  ⟨3043808,3373071⟩,
  ⟨3043764,3373033⟩,
  ⟨3043719,3372995⟩,
  ⟨3043675,3372956⟩,
  ⟨3043630,3372918⟩,
  ⟨3043585,3372880⟩,
  ⟨3043541,3372842⟩,
  ⟨3043496,3372803⟩,
  ⟨3043452,3372765⟩,
  ⟨3043407,3372727⟩,
  ⟨3043363,3372688⟩,
  ⟨3043318,3372650⟩,
  ⟨3043273,3372612⟩,
  ⟨3043229,3372573⟩,
  ⟨3043184,3372535⟩,
  ⟨3043140,3372497⟩,
  ⟨3043095,3372459⟩,
  ⟨3043051,3372420⟩,
  ⟨3043006,3372382⟩,
  ⟨3042962,3372344⟩,
  ⟨3042917,3372306⟩,
  ⟨3042873,3372267⟩,
  ⟨3042828,3372229⟩,
  ⟨3042783,3372191⟩,
  ⟨3042739,3372152⟩,
  ⟨3042694,3372114⟩,
  ⟨3042650,3372076⟩,
  ⟨3042605,3372038⟩,
  ⟨3042561,3371999⟩
]

theorem screenA101300Block14368_14400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14368 screenA101300Boundary14400 screenA101300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14368 screenA101300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14400_14432 : List CellEndpoint := [
  ⟨3042516,3371961⟩,
  ⟨3042472,3371923⟩,
  ⟨3042427,3371885⟩,
  ⟨3042383,3371846⟩,
  ⟨3042338,3371808⟩,
  ⟨3042294,3371770⟩,
  ⟨3042249,3371732⟩,
  ⟨3042205,3371693⟩,
  ⟨3042160,3371655⟩,
  ⟨3042116,3371617⟩,
  ⟨3042071,3371579⟩,
  ⟨3042027,3371541⟩,
  ⟨3041982,3371502⟩,
  ⟨3041938,3371464⟩,
  ⟨3041893,3371426⟩,
  ⟨3041849,3371388⟩,
  ⟨3041804,3371349⟩,
  ⟨3041760,3371311⟩,
  ⟨3041715,3371273⟩,
  ⟨3041671,3371235⟩,
  ⟨3041626,3371197⟩,
  ⟨3041582,3371158⟩,
  ⟨3041537,3371120⟩,
  ⟨3041493,3371082⟩,
  ⟨3041448,3371044⟩,
  ⟨3041404,3371006⟩,
  ⟨3041359,3370967⟩,
  ⟨3041315,3370929⟩,
  ⟨3041271,3370891⟩,
  ⟨3041226,3370853⟩,
  ⟨3041182,3370815⟩,
  ⟨3041137,3370776⟩
]

theorem screenA101300Block14400_14432 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14400 screenA101300Boundary14432 screenA101300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14400 screenA101300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14432_14464 : List CellEndpoint := [
  ⟨3041093,3370738⟩,
  ⟨3041048,3370700⟩,
  ⟨3041004,3370662⟩,
  ⟨3040959,3370624⟩,
  ⟨3040915,3370586⟩,
  ⟨3040870,3370547⟩,
  ⟨3040826,3370509⟩,
  ⟨3040782,3370471⟩,
  ⟨3040737,3370433⟩,
  ⟨3040693,3370395⟩,
  ⟨3040648,3370357⟩,
  ⟨3040604,3370318⟩,
  ⟨3040559,3370280⟩,
  ⟨3040515,3370242⟩,
  ⟨3040471,3370204⟩,
  ⟨3040426,3370166⟩,
  ⟨3040382,3370128⟩,
  ⟨3040337,3370090⟩,
  ⟨3040293,3370051⟩,
  ⟨3040248,3370013⟩,
  ⟨3040204,3369975⟩,
  ⟨3040160,3369937⟩,
  ⟨3040115,3369899⟩,
  ⟨3040071,3369861⟩,
  ⟨3040026,3369823⟩,
  ⟨3039982,3369784⟩,
  ⟨3039938,3369746⟩,
  ⟨3039893,3369708⟩,
  ⟨3039849,3369670⟩,
  ⟨3039804,3369632⟩,
  ⟨3039760,3369594⟩,
  ⟨3039716,3369556⟩
]

theorem screenA101300Block14432_14464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14432 screenA101300Boundary14464 screenA101300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14432 screenA101300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14464_14496 : List CellEndpoint := [
  ⟨3039671,3369518⟩,
  ⟨3039627,3369480⟩,
  ⟨3039583,3369441⟩,
  ⟨3039538,3369403⟩,
  ⟨3039494,3369365⟩,
  ⟨3039449,3369327⟩,
  ⟨3039405,3369289⟩,
  ⟨3039361,3369251⟩,
  ⟨3039316,3369213⟩,
  ⟨3039272,3369175⟩,
  ⟨3039228,3369137⟩,
  ⟨3039183,3369099⟩,
  ⟨3039139,3369061⟩,
  ⟨3039094,3369022⟩,
  ⟨3039050,3368984⟩,
  ⟨3039006,3368946⟩,
  ⟨3038961,3368908⟩,
  ⟨3038917,3368870⟩,
  ⟨3038873,3368832⟩,
  ⟨3038828,3368794⟩,
  ⟨3038784,3368756⟩,
  ⟨3038740,3368718⟩,
  ⟨3038695,3368680⟩,
  ⟨3038651,3368642⟩,
  ⟨3038607,3368604⟩,
  ⟨3038562,3368566⟩,
  ⟨3038518,3368528⟩,
  ⟨3038474,3368490⟩,
  ⟨3038429,3368452⟩,
  ⟨3038385,3368413⟩,
  ⟨3038341,3368375⟩,
  ⟨3038296,3368337⟩
]

theorem screenA101300Block14464_14496 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14464 screenA101300Boundary14496 screenA101300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14464 screenA101300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14496_14528 : List CellEndpoint := [
  ⟨3038252,3368299⟩,
  ⟨3038208,3368261⟩,
  ⟨3038164,3368223⟩,
  ⟨3038119,3368185⟩,
  ⟨3038075,3368147⟩,
  ⟨3038031,3368109⟩,
  ⟨3037986,3368071⟩,
  ⟨3037942,3368033⟩,
  ⟨3037898,3367995⟩,
  ⟨3037853,3367957⟩,
  ⟨3037809,3367919⟩,
  ⟨3037765,3367881⟩,
  ⟨3037721,3367843⟩,
  ⟨3037676,3367805⟩,
  ⟨3037632,3367767⟩,
  ⟨3037588,3367729⟩,
  ⟨3037543,3367691⟩,
  ⟨3037499,3367653⟩,
  ⟨3037455,3367615⟩,
  ⟨3037411,3367577⟩,
  ⟨3037366,3367539⟩,
  ⟨3037322,3367501⟩,
  ⟨3037278,3367463⟩,
  ⟨3037233,3367425⟩,
  ⟨3037189,3367387⟩,
  ⟨3037145,3367349⟩,
  ⟨3037101,3367311⟩,
  ⟨3037056,3367273⟩,
  ⟨3037012,3367235⟩,
  ⟨3036968,3367197⟩,
  ⟨3036924,3367159⟩,
  ⟨3036879,3367121⟩
]

theorem screenA101300Block14496_14528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14496 screenA101300Boundary14528 screenA101300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14496 screenA101300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14528_14560 : List CellEndpoint := [
  ⟨3036835,3367083⟩,
  ⟨3036791,3367045⟩,
  ⟨3036747,3367007⟩,
  ⟨3036702,3366969⟩,
  ⟨3036658,3366932⟩,
  ⟨3036614,3366894⟩,
  ⟨3036570,3366856⟩,
  ⟨3036525,3366818⟩,
  ⟨3036481,3366780⟩,
  ⟨3036437,3366742⟩,
  ⟨3036393,3366704⟩,
  ⟨3036349,3366666⟩,
  ⟨3036304,3366628⟩,
  ⟨3036260,3366590⟩,
  ⟨3036216,3366552⟩,
  ⟨3036172,3366514⟩,
  ⟨3036127,3366476⟩,
  ⟨3036083,3366438⟩,
  ⟨3036039,3366400⟩,
  ⟨3035995,3366362⟩,
  ⟨3035951,3366325⟩,
  ⟨3035906,3366287⟩,
  ⟨3035862,3366249⟩,
  ⟨3035818,3366211⟩,
  ⟨3035774,3366173⟩,
  ⟨3035730,3366135⟩,
  ⟨3035685,3366097⟩,
  ⟨3035641,3366059⟩,
  ⟨3035597,3366021⟩,
  ⟨3035553,3365983⟩,
  ⟨3035509,3365945⟩,
  ⟨3035464,3365908⟩
]

theorem screenA101300Block14528_14560 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14528 screenA101300Boundary14560 screenA101300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14528 screenA101300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14560_14592 : List CellEndpoint := [
  ⟨3035420,3365870⟩,
  ⟨3035376,3365832⟩,
  ⟨3035332,3365794⟩,
  ⟨3035288,3365756⟩,
  ⟨3035244,3365718⟩,
  ⟨3035199,3365680⟩,
  ⟨3035155,3365642⟩,
  ⟨3035111,3365605⟩,
  ⟨3035067,3365567⟩,
  ⟨3035023,3365529⟩,
  ⟨3034979,3365491⟩,
  ⟨3034934,3365453⟩,
  ⟨3034890,3365415⟩,
  ⟨3034846,3365377⟩,
  ⟨3034802,3365339⟩,
  ⟨3034758,3365302⟩,
  ⟨3034714,3365264⟩,
  ⟨3034669,3365226⟩,
  ⟨3034625,3365188⟩,
  ⟨3034581,3365150⟩,
  ⟨3034537,3365112⟩,
  ⟨3034493,3365074⟩,
  ⟨3034449,3365037⟩,
  ⟨3034405,3364999⟩,
  ⟨3034361,3364961⟩,
  ⟨3034316,3364923⟩,
  ⟨3034272,3364885⟩,
  ⟨3034228,3364847⟩,
  ⟨3034184,3364810⟩,
  ⟨3034140,3364772⟩,
  ⟨3034096,3364734⟩,
  ⟨3034052,3364696⟩
]

theorem screenA101300Block14560_14592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14560 screenA101300Boundary14592 screenA101300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14560 screenA101300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14592_14624 : List CellEndpoint := [
  ⟨3034008,3364658⟩,
  ⟨3033963,3364620⟩,
  ⟨3033919,3364583⟩,
  ⟨3033875,3364545⟩,
  ⟨3033831,3364507⟩,
  ⟨3033787,3364469⟩,
  ⟨3033743,3364431⟩,
  ⟨3033699,3364394⟩,
  ⟨3033655,3364356⟩,
  ⟨3033611,3364318⟩,
  ⟨3033567,3364280⟩,
  ⟨3033522,3364242⟩,
  ⟨3033478,3364205⟩,
  ⟨3033434,3364167⟩,
  ⟨3033390,3364129⟩,
  ⟨3033346,3364091⟩,
  ⟨3033302,3364053⟩,
  ⟨3033258,3364016⟩,
  ⟨3033214,3363978⟩,
  ⟨3033170,3363940⟩,
  ⟨3033126,3363902⟩,
  ⟨3033082,3363865⟩,
  ⟨3033038,3363827⟩,
  ⟨3032994,3363789⟩,
  ⟨3032949,3363751⟩,
  ⟨3032905,3363713⟩,
  ⟨3032861,3363676⟩,
  ⟨3032817,3363638⟩,
  ⟨3032773,3363600⟩,
  ⟨3032729,3363562⟩,
  ⟨3032685,3363525⟩,
  ⟨3032641,3363487⟩
]

theorem screenA101300Block14592_14624 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14592 screenA101300Boundary14624 screenA101300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14592 screenA101300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14624_14656 : List CellEndpoint := [
  ⟨3032597,3363449⟩,
  ⟨3032553,3363411⟩,
  ⟨3032509,3363374⟩,
  ⟨3032465,3363336⟩,
  ⟨3032421,3363298⟩,
  ⟨3032377,3363260⟩,
  ⟨3032333,3363223⟩,
  ⟨3032289,3363185⟩,
  ⟨3032245,3363147⟩,
  ⟨3032201,3363110⟩,
  ⟨3032157,3363072⟩,
  ⟨3032113,3363034⟩,
  ⟨3032069,3362996⟩,
  ⟨3032025,3362959⟩,
  ⟨3031981,3362921⟩,
  ⟨3031937,3362883⟩,
  ⟨3031893,3362845⟩,
  ⟨3031849,3362808⟩,
  ⟨3031805,3362770⟩,
  ⟨3031761,3362732⟩,
  ⟨3031717,3362695⟩,
  ⟨3031673,3362657⟩,
  ⟨3031629,3362619⟩,
  ⟨3031585,3362581⟩,
  ⟨3031541,3362544⟩,
  ⟨3031497,3362506⟩,
  ⟨3031453,3362468⟩,
  ⟨3031409,3362431⟩,
  ⟨3031365,3362393⟩,
  ⟨3031321,3362355⟩,
  ⟨3031277,3362318⟩,
  ⟨3031233,3362280⟩
]

theorem screenA101300Block14624_14656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14624 screenA101300Boundary14656 screenA101300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14624 screenA101300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14656_14688 : List CellEndpoint := [
  ⟨3031189,3362242⟩,
  ⟨3031145,3362205⟩,
  ⟨3031101,3362167⟩,
  ⟨3031057,3362129⟩,
  ⟨3031013,3362092⟩,
  ⟨3030969,3362054⟩,
  ⟨3030925,3362016⟩,
  ⟨3030881,3361979⟩,
  ⟨3030837,3361941⟩,
  ⟨3030793,3361903⟩,
  ⟨3030749,3361866⟩,
  ⟨3030705,3361828⟩,
  ⟨3030661,3361790⟩,
  ⟨3030617,3361753⟩,
  ⟨3030573,3361715⟩,
  ⟨3030529,3361677⟩,
  ⟨3030486,3361640⟩,
  ⟨3030442,3361602⟩,
  ⟨3030398,3361564⟩,
  ⟨3030354,3361527⟩,
  ⟨3030310,3361489⟩,
  ⟨3030266,3361452⟩,
  ⟨3030222,3361414⟩,
  ⟨3030178,3361376⟩,
  ⟨3030134,3361339⟩,
  ⟨3030090,3361301⟩,
  ⟨3030046,3361263⟩,
  ⟨3030002,3361226⟩,
  ⟨3029958,3361188⟩,
  ⟨3029914,3361151⟩,
  ⟨3029870,3361113⟩,
  ⟨3029827,3361075⟩
]

theorem screenA101300Block14656_14688 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14656 screenA101300Boundary14688 screenA101300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14656 screenA101300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14688_14720 : List CellEndpoint := [
  ⟨3029783,3361038⟩,
  ⟨3029739,3361000⟩,
  ⟨3029695,3360962⟩,
  ⟨3029651,3360925⟩,
  ⟨3029607,3360887⟩,
  ⟨3029563,3360850⟩,
  ⟨3029519,3360812⟩,
  ⟨3029475,3360774⟩,
  ⟨3029431,3360737⟩,
  ⟨3029387,3360699⟩,
  ⟨3029344,3360662⟩,
  ⟨3029300,3360624⟩,
  ⟨3029256,3360587⟩,
  ⟨3029212,3360549⟩,
  ⟨3029168,3360511⟩,
  ⟨3029124,3360474⟩,
  ⟨3029080,3360436⟩,
  ⟨3029036,3360399⟩,
  ⟨3028992,3360361⟩,
  ⟨3028949,3360324⟩,
  ⟨3028905,3360286⟩,
  ⟨3028861,3360248⟩,
  ⟨3028817,3360211⟩,
  ⟨3028773,3360173⟩,
  ⟨3028729,3360136⟩,
  ⟨3028685,3360098⟩,
  ⟨3028642,3360061⟩,
  ⟨3028598,3360023⟩,
  ⟨3028554,3359986⟩,
  ⟨3028510,3359948⟩,
  ⟨3028466,3359910⟩,
  ⟨3028422,3359873⟩
]

theorem screenA101300Block14688_14720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14688 screenA101300Boundary14720 screenA101300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14688 screenA101300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14720_14752 : List CellEndpoint := [
  ⟨3028378,3359835⟩,
  ⟨3028335,3359798⟩,
  ⟨3028291,3359760⟩,
  ⟨3028247,3359723⟩,
  ⟨3028203,3359685⟩,
  ⟨3028159,3359648⟩,
  ⟨3028115,3359610⟩,
  ⟨3028072,3359573⟩,
  ⟨3028028,3359535⟩,
  ⟨3027984,3359498⟩,
  ⟨3027940,3359460⟩,
  ⟨3027896,3359423⟩,
  ⟨3027853,3359385⟩,
  ⟨3027809,3359348⟩,
  ⟨3027765,3359310⟩,
  ⟨3027721,3359272⟩,
  ⟨3027677,3359235⟩,
  ⟨3027633,3359197⟩,
  ⟨3027590,3359160⟩,
  ⟨3027546,3359122⟩,
  ⟨3027502,3359085⟩,
  ⟨3027458,3359047⟩,
  ⟨3027414,3359010⟩,
  ⟨3027371,3358973⟩,
  ⟨3027327,3358935⟩,
  ⟨3027283,3358898⟩,
  ⟨3027239,3358860⟩,
  ⟨3027196,3358823⟩,
  ⟨3027152,3358785⟩,
  ⟨3027108,3358748⟩,
  ⟨3027064,3358710⟩,
  ⟨3027020,3358673⟩
]

theorem screenA101300Block14720_14752 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14720 screenA101300Boundary14752 screenA101300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14720 screenA101300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14752_14784 : List CellEndpoint := [
  ⟨3026977,3358635⟩,
  ⟨3026933,3358598⟩,
  ⟨3026889,3358560⟩,
  ⟨3026845,3358523⟩,
  ⟨3026802,3358485⟩,
  ⟨3026758,3358448⟩,
  ⟨3026714,3358410⟩,
  ⟨3026670,3358373⟩,
  ⟨3026626,3358336⟩,
  ⟨3026583,3358298⟩,
  ⟨3026539,3358261⟩,
  ⟨3026495,3358223⟩,
  ⟨3026451,3358186⟩,
  ⟨3026408,3358148⟩,
  ⟨3026364,3358111⟩,
  ⟨3026320,3358073⟩,
  ⟨3026276,3358036⟩,
  ⟨3026233,3357999⟩,
  ⟨3026189,3357961⟩,
  ⟨3026145,3357924⟩,
  ⟨3026102,3357886⟩,
  ⟨3026058,3357849⟩,
  ⟨3026014,3357811⟩,
  ⟨3025970,3357774⟩,
  ⟨3025927,3357737⟩,
  ⟨3025883,3357699⟩,
  ⟨3025839,3357662⟩,
  ⟨3025795,3357624⟩,
  ⟨3025752,3357587⟩,
  ⟨3025708,3357550⟩,
  ⟨3025664,3357512⟩,
  ⟨3025621,3357475⟩
]

theorem screenA101300Block14752_14784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14752 screenA101300Boundary14784 screenA101300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14752 screenA101300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14784_14816 : List CellEndpoint := [
  ⟨3025577,3357437⟩,
  ⟨3025533,3357400⟩,
  ⟨3025489,3357363⟩,
  ⟨3025446,3357325⟩,
  ⟨3025402,3357288⟩,
  ⟨3025358,3357250⟩,
  ⟨3025315,3357213⟩,
  ⟨3025271,3357176⟩,
  ⟨3025227,3357138⟩,
  ⟨3025184,3357101⟩,
  ⟨3025140,3357063⟩,
  ⟨3025096,3357026⟩,
  ⟨3025053,3356989⟩,
  ⟨3025009,3356951⟩,
  ⟨3024965,3356914⟩,
  ⟨3024921,3356877⟩,
  ⟨3024878,3356839⟩,
  ⟨3024834,3356802⟩,
  ⟨3024790,3356764⟩,
  ⟨3024747,3356727⟩,
  ⟨3024703,3356690⟩,
  ⟨3024659,3356652⟩,
  ⟨3024616,3356615⟩,
  ⟨3024572,3356578⟩,
  ⟨3024528,3356540⟩,
  ⟨3024485,3356503⟩,
  ⟨3024441,3356466⟩,
  ⟨3024397,3356428⟩,
  ⟨3024354,3356391⟩,
  ⟨3024310,3356354⟩,
  ⟨3024266,3356316⟩,
  ⟨3024223,3356279⟩
]

theorem screenA101300Block14784_14816 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14784 screenA101300Boundary14816 screenA101300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14784 screenA101300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14816_14848 : List CellEndpoint := [
  ⟨3024179,3356242⟩,
  ⟨3024136,3356204⟩,
  ⟨3024092,3356167⟩,
  ⟨3024048,3356130⟩,
  ⟨3024005,3356092⟩,
  ⟨3023961,3356055⟩,
  ⟨3023917,3356018⟩,
  ⟨3023874,3355980⟩,
  ⟨3023830,3355943⟩,
  ⟨3023786,3355906⟩,
  ⟨3023743,3355868⟩,
  ⟨3023699,3355831⟩,
  ⟨3023656,3355794⟩,
  ⟨3023612,3355757⟩,
  ⟨3023568,3355719⟩,
  ⟨3023525,3355682⟩,
  ⟨3023481,3355645⟩,
  ⟨3023437,3355607⟩,
  ⟨3023394,3355570⟩,
  ⟨3023350,3355533⟩,
  ⟨3023307,3355495⟩,
  ⟨3023263,3355458⟩,
  ⟨3023219,3355421⟩,
  ⟨3023176,3355384⟩,
  ⟨3023132,3355346⟩,
  ⟨3023089,3355309⟩,
  ⟨3023045,3355272⟩,
  ⟨3023001,3355234⟩,
  ⟨3022958,3355197⟩,
  ⟨3022914,3355160⟩,
  ⟨3022871,3355123⟩,
  ⟨3022827,3355085⟩
]

theorem screenA101300Block14816_14848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14816 screenA101300Boundary14848 screenA101300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 14816 screenA101300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows14336_14400 : List CellEndpoint := screenA101300Rows14336_14368++screenA101300Rows14368_14400
theorem screenA101300Block14336_14400 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14336 screenA101300Boundary14400 screenA101300Rows14336_14400 :=
  screenA101300Block14336_14368.append screenA101300Block14368_14400

def screenA101300Rows14400_14464 : List CellEndpoint := screenA101300Rows14400_14432++screenA101300Rows14432_14464
theorem screenA101300Block14400_14464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14400 screenA101300Boundary14464 screenA101300Rows14400_14464 :=
  screenA101300Block14400_14432.append screenA101300Block14432_14464

def screenA101300Rows14336_14464 : List CellEndpoint := screenA101300Rows14336_14400++screenA101300Rows14400_14464
theorem screenA101300Block14336_14464 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14336 screenA101300Boundary14464 screenA101300Rows14336_14464 :=
  screenA101300Block14336_14400.append screenA101300Block14400_14464

def screenA101300Rows14464_14528 : List CellEndpoint := screenA101300Rows14464_14496++screenA101300Rows14496_14528
theorem screenA101300Block14464_14528 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14464 screenA101300Boundary14528 screenA101300Rows14464_14528 :=
  screenA101300Block14464_14496.append screenA101300Block14496_14528

def screenA101300Rows14528_14592 : List CellEndpoint := screenA101300Rows14528_14560++screenA101300Rows14560_14592
theorem screenA101300Block14528_14592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14528 screenA101300Boundary14592 screenA101300Rows14528_14592 :=
  screenA101300Block14528_14560.append screenA101300Block14560_14592

def screenA101300Rows14464_14592 : List CellEndpoint := screenA101300Rows14464_14528++screenA101300Rows14528_14592
theorem screenA101300Block14464_14592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14464 screenA101300Boundary14592 screenA101300Rows14464_14592 :=
  screenA101300Block14464_14528.append screenA101300Block14528_14592

def screenA101300Rows14336_14592 : List CellEndpoint := screenA101300Rows14336_14464++screenA101300Rows14464_14592
theorem screenA101300Block14336_14592 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14336 screenA101300Boundary14592 screenA101300Rows14336_14592 :=
  screenA101300Block14336_14464.append screenA101300Block14464_14592

def screenA101300Rows14592_14656 : List CellEndpoint := screenA101300Rows14592_14624++screenA101300Rows14624_14656
theorem screenA101300Block14592_14656 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14592 screenA101300Boundary14656 screenA101300Rows14592_14656 :=
  screenA101300Block14592_14624.append screenA101300Block14624_14656

def screenA101300Rows14656_14720 : List CellEndpoint := screenA101300Rows14656_14688++screenA101300Rows14688_14720
theorem screenA101300Block14656_14720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14656 screenA101300Boundary14720 screenA101300Rows14656_14720 :=
  screenA101300Block14656_14688.append screenA101300Block14688_14720

def screenA101300Rows14592_14720 : List CellEndpoint := screenA101300Rows14592_14656++screenA101300Rows14656_14720
theorem screenA101300Block14592_14720 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14592 screenA101300Boundary14720 screenA101300Rows14592_14720 :=
  screenA101300Block14592_14656.append screenA101300Block14656_14720

def screenA101300Rows14720_14784 : List CellEndpoint := screenA101300Rows14720_14752++screenA101300Rows14752_14784
theorem screenA101300Block14720_14784 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14720 screenA101300Boundary14784 screenA101300Rows14720_14784 :=
  screenA101300Block14720_14752.append screenA101300Block14752_14784

def screenA101300Rows14784_14848 : List CellEndpoint := screenA101300Rows14784_14816++screenA101300Rows14816_14848
theorem screenA101300Block14784_14848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14784 screenA101300Boundary14848 screenA101300Rows14784_14848 :=
  screenA101300Block14784_14816.append screenA101300Block14816_14848

def screenA101300Rows14720_14848 : List CellEndpoint := screenA101300Rows14720_14784++screenA101300Rows14784_14848
theorem screenA101300Block14720_14848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14720 screenA101300Boundary14848 screenA101300Rows14720_14848 :=
  screenA101300Block14720_14784.append screenA101300Block14784_14848

def screenA101300Rows14592_14848 : List CellEndpoint := screenA101300Rows14592_14720++screenA101300Rows14720_14848
theorem screenA101300Block14592_14848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14592 screenA101300Boundary14848 screenA101300Rows14592_14848 :=
  screenA101300Block14592_14720.append screenA101300Block14720_14848

def screenA101300Rows14336_14848 : List CellEndpoint := screenA101300Rows14336_14592++screenA101300Rows14592_14848
theorem screenA101300Block14336_14848 : GridCertificateBlock screenA101300Parameters screenA101300Boundary14336 screenA101300Boundary14848 screenA101300Rows14336_14848 :=
  screenA101300Block14336_14592.append screenA101300Block14592_14848

end V8.RealModel.ScreenGrid
