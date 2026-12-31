import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows14336_14368 : List CellEndpoint := [
  ⟨3113613,3436074⟩,
  ⟨3113569,3436036⟩,
  ⟨3113526,3435998⟩,
  ⟨3113482,3435960⟩,
  ⟨3113438,3435923⟩,
  ⟨3113395,3435885⟩,
  ⟨3113351,3435847⟩,
  ⟨3113308,3435809⟩,
  ⟨3113264,3435771⟩,
  ⟨3113220,3435734⟩,
  ⟨3113177,3435696⟩,
  ⟨3113133,3435658⟩,
  ⟨3113089,3435620⟩,
  ⟨3113046,3435583⟩,
  ⟨3113002,3435545⟩,
  ⟨3112958,3435507⟩,
  ⟨3112915,3435469⟩,
  ⟨3112871,3435432⟩,
  ⟨3112828,3435394⟩,
  ⟨3112784,3435356⟩,
  ⟨3112740,3435318⟩,
  ⟨3112697,3435281⟩,
  ⟨3112653,3435243⟩,
  ⟨3112610,3435205⟩,
  ⟨3112566,3435167⟩,
  ⟨3112522,3435130⟩,
  ⟨3112479,3435092⟩,
  ⟨3112435,3435054⟩,
  ⟨3112392,3435016⟩,
  ⟨3112348,3434979⟩,
  ⟨3112304,3434941⟩,
  ⟨3112261,3434903⟩
]

theorem screenA125000Block14336_14368 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary14368 screenA125000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14336 screenA125000Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14368_14400 : List CellEndpoint := [
  ⟨3112217,3434865⟩,
  ⟨3112174,3434828⟩,
  ⟨3112130,3434790⟩,
  ⟨3112086,3434752⟩,
  ⟨3112043,3434715⟩,
  ⟨3111999,3434677⟩,
  ⟨3111956,3434639⟩,
  ⟨3111912,3434601⟩,
  ⟨3111869,3434564⟩,
  ⟨3111825,3434526⟩,
  ⟨3111781,3434488⟩,
  ⟨3111738,3434451⟩,
  ⟨3111694,3434413⟩,
  ⟨3111651,3434375⟩,
  ⟨3111607,3434338⟩,
  ⟨3111564,3434300⟩,
  ⟨3111520,3434262⟩,
  ⟨3111476,3434224⟩,
  ⟨3111433,3434187⟩,
  ⟨3111389,3434149⟩,
  ⟨3111346,3434111⟩,
  ⟨3111302,3434074⟩,
  ⟨3111259,3434036⟩,
  ⟨3111215,3433998⟩,
  ⟨3111172,3433961⟩,
  ⟨3111128,3433923⟩,
  ⟨3111085,3433885⟩,
  ⟨3111041,3433848⟩,
  ⟨3110997,3433810⟩,
  ⟨3110954,3433772⟩,
  ⟨3110910,3433735⟩,
  ⟨3110867,3433697⟩
]

theorem screenA125000Block14368_14400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14368 screenA125000Boundary14400 screenA125000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14368 screenA125000Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14400_14432 : List CellEndpoint := [
  ⟨3110823,3433659⟩,
  ⟨3110780,3433622⟩,
  ⟨3110736,3433584⟩,
  ⟨3110693,3433547⟩,
  ⟨3110649,3433509⟩,
  ⟨3110606,3433471⟩,
  ⟨3110562,3433434⟩,
  ⟨3110519,3433396⟩,
  ⟨3110475,3433358⟩,
  ⟨3110432,3433321⟩,
  ⟨3110388,3433283⟩,
  ⟨3110345,3433245⟩,
  ⟨3110301,3433208⟩,
  ⟨3110258,3433170⟩,
  ⟨3110214,3433133⟩,
  ⟨3110171,3433095⟩,
  ⟨3110127,3433057⟩,
  ⟨3110084,3433020⟩,
  ⟨3110040,3432982⟩,
  ⟨3109997,3432945⟩,
  ⟨3109953,3432907⟩,
  ⟨3109910,3432869⟩,
  ⟨3109867,3432832⟩,
  ⟨3109823,3432794⟩,
  ⟨3109780,3432757⟩,
  ⟨3109736,3432719⟩,
  ⟨3109693,3432681⟩,
  ⟨3109649,3432644⟩,
  ⟨3109606,3432606⟩,
  ⟨3109562,3432569⟩,
  ⟨3109519,3432531⟩,
  ⟨3109475,3432493⟩
]

theorem screenA125000Block14400_14432 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14400 screenA125000Boundary14432 screenA125000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14400 screenA125000Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14432_14464 : List CellEndpoint := [
  ⟨3109432,3432456⟩,
  ⟨3109389,3432418⟩,
  ⟨3109345,3432381⟩,
  ⟨3109302,3432343⟩,
  ⟨3109258,3432306⟩,
  ⟨3109215,3432268⟩,
  ⟨3109171,3432230⟩,
  ⟨3109128,3432193⟩,
  ⟨3109084,3432155⟩,
  ⟨3109041,3432118⟩,
  ⟨3108998,3432080⟩,
  ⟨3108954,3432043⟩,
  ⟨3108911,3432005⟩,
  ⟨3108867,3431967⟩,
  ⟨3108824,3431930⟩,
  ⟨3108781,3431892⟩,
  ⟨3108737,3431855⟩,
  ⟨3108694,3431817⟩,
  ⟨3108650,3431780⟩,
  ⟨3108607,3431742⟩,
  ⟨3108563,3431705⟩,
  ⟨3108520,3431667⟩,
  ⟨3108477,3431630⟩,
  ⟨3108433,3431592⟩,
  ⟨3108390,3431555⟩,
  ⟨3108346,3431517⟩,
  ⟨3108303,3431480⟩,
  ⟨3108260,3431442⟩,
  ⟨3108216,3431404⟩,
  ⟨3108173,3431367⟩,
  ⟨3108129,3431329⟩,
  ⟨3108086,3431292⟩
]

theorem screenA125000Block14432_14464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14432 screenA125000Boundary14464 screenA125000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14432 screenA125000Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14464_14496 : List CellEndpoint := [
  ⟨3108043,3431254⟩,
  ⟨3107999,3431217⟩,
  ⟨3107956,3431179⟩,
  ⟨3107913,3431142⟩,
  ⟨3107869,3431104⟩,
  ⟨3107826,3431067⟩,
  ⟨3107782,3431029⟩,
  ⟨3107739,3430992⟩,
  ⟨3107696,3430954⟩,
  ⟨3107652,3430917⟩,
  ⟨3107609,3430879⟩,
  ⟨3107566,3430842⟩,
  ⟨3107522,3430805⟩,
  ⟨3107479,3430767⟩,
  ⟨3107436,3430730⟩,
  ⟨3107392,3430692⟩,
  ⟨3107349,3430655⟩,
  ⟨3107305,3430617⟩,
  ⟨3107262,3430580⟩,
  ⟨3107219,3430542⟩,
  ⟨3107175,3430505⟩,
  ⟨3107132,3430467⟩,
  ⟨3107089,3430430⟩,
  ⟨3107045,3430392⟩,
  ⟨3107002,3430355⟩,
  ⟨3106959,3430317⟩,
  ⟨3106915,3430280⟩,
  ⟨3106872,3430243⟩,
  ⟨3106829,3430205⟩,
  ⟨3106786,3430168⟩,
  ⟨3106742,3430130⟩,
  ⟨3106699,3430093⟩
]

theorem screenA125000Block14464_14496 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14464 screenA125000Boundary14496 screenA125000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14464 screenA125000Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14496_14528 : List CellEndpoint := [
  ⟨3106656,3430055⟩,
  ⟨3106612,3430018⟩,
  ⟨3106569,3429980⟩,
  ⟨3106526,3429943⟩,
  ⟨3106482,3429906⟩,
  ⟨3106439,3429868⟩,
  ⟨3106396,3429831⟩,
  ⟨3106352,3429793⟩,
  ⟨3106309,3429756⟩,
  ⟨3106266,3429719⟩,
  ⟨3106223,3429681⟩,
  ⟨3106179,3429644⟩,
  ⟨3106136,3429606⟩,
  ⟨3106093,3429569⟩,
  ⟨3106049,3429531⟩,
  ⟨3106006,3429494⟩,
  ⟨3105963,3429457⟩,
  ⟨3105920,3429419⟩,
  ⟨3105876,3429382⟩,
  ⟨3105833,3429344⟩,
  ⟨3105790,3429307⟩,
  ⟨3105746,3429270⟩,
  ⟨3105703,3429232⟩,
  ⟨3105660,3429195⟩,
  ⟨3105617,3429158⟩,
  ⟨3105573,3429120⟩,
  ⟨3105530,3429083⟩,
  ⟨3105487,3429045⟩,
  ⟨3105444,3429008⟩,
  ⟨3105400,3428971⟩,
  ⟨3105357,3428933⟩,
  ⟨3105314,3428896⟩
]

theorem screenA125000Block14496_14528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14496 screenA125000Boundary14528 screenA125000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14496 screenA125000Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14528_14560 : List CellEndpoint := [
  ⟨3105271,3428859⟩,
  ⟨3105227,3428821⟩,
  ⟨3105184,3428784⟩,
  ⟨3105141,3428746⟩,
  ⟨3105098,3428709⟩,
  ⟨3105054,3428672⟩,
  ⟨3105011,3428634⟩,
  ⟨3104968,3428597⟩,
  ⟨3104925,3428560⟩,
  ⟨3104881,3428522⟩,
  ⟨3104838,3428485⟩,
  ⟨3104795,3428448⟩,
  ⟨3104752,3428410⟩,
  ⟨3104709,3428373⟩,
  ⟨3104665,3428336⟩,
  ⟨3104622,3428298⟩,
  ⟨3104579,3428261⟩,
  ⟨3104536,3428224⟩,
  ⟨3104493,3428186⟩,
  ⟨3104449,3428149⟩,
  ⟨3104406,3428112⟩,
  ⟨3104363,3428074⟩,
  ⟨3104320,3428037⟩,
  ⟨3104277,3428000⟩,
  ⟨3104233,3427962⟩,
  ⟨3104190,3427925⟩,
  ⟨3104147,3427888⟩,
  ⟨3104104,3427851⟩,
  ⟨3104061,3427813⟩,
  ⟨3104017,3427776⟩,
  ⟨3103974,3427739⟩,
  ⟨3103931,3427701⟩
]

theorem screenA125000Block14528_14560 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14528 screenA125000Boundary14560 screenA125000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14528 screenA125000Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14560_14592 : List CellEndpoint := [
  ⟨3103888,3427664⟩,
  ⟨3103845,3427627⟩,
  ⟨3103802,3427589⟩,
  ⟨3103758,3427552⟩,
  ⟨3103715,3427515⟩,
  ⟨3103672,3427478⟩,
  ⟨3103629,3427440⟩,
  ⟨3103586,3427403⟩,
  ⟨3103543,3427366⟩,
  ⟨3103499,3427328⟩,
  ⟨3103456,3427291⟩,
  ⟨3103413,3427254⟩,
  ⟨3103370,3427217⟩,
  ⟨3103327,3427179⟩,
  ⟨3103284,3427142⟩,
  ⟨3103240,3427105⟩,
  ⟨3103197,3427068⟩,
  ⟨3103154,3427030⟩,
  ⟨3103111,3426993⟩,
  ⟨3103068,3426956⟩,
  ⟨3103025,3426919⟩,
  ⟨3102982,3426881⟩,
  ⟨3102939,3426844⟩,
  ⟨3102895,3426807⟩,
  ⟨3102852,3426770⟩,
  ⟨3102809,3426732⟩,
  ⟨3102766,3426695⟩,
  ⟨3102723,3426658⟩,
  ⟨3102680,3426621⟩,
  ⟨3102637,3426583⟩,
  ⟨3102594,3426546⟩,
  ⟨3102550,3426509⟩
]

theorem screenA125000Block14560_14592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14560 screenA125000Boundary14592 screenA125000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14560 screenA125000Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14592_14624 : List CellEndpoint := [
  ⟨3102507,3426472⟩,
  ⟨3102464,3426435⟩,
  ⟨3102421,3426397⟩,
  ⟨3102378,3426360⟩,
  ⟨3102335,3426323⟩,
  ⟨3102292,3426286⟩,
  ⟨3102249,3426248⟩,
  ⟨3102206,3426211⟩,
  ⟨3102163,3426174⟩,
  ⟨3102120,3426137⟩,
  ⟨3102076,3426100⟩,
  ⟨3102033,3426062⟩,
  ⟨3101990,3426025⟩,
  ⟨3101947,3425988⟩,
  ⟨3101904,3425951⟩,
  ⟨3101861,3425914⟩,
  ⟨3101818,3425876⟩,
  ⟨3101775,3425839⟩,
  ⟨3101732,3425802⟩,
  ⟨3101689,3425765⟩,
  ⟨3101646,3425728⟩,
  ⟨3101603,3425691⟩,
  ⟨3101560,3425653⟩,
  ⟨3101517,3425616⟩,
  ⟨3101473,3425579⟩,
  ⟨3101430,3425542⟩,
  ⟨3101387,3425505⟩,
  ⟨3101344,3425467⟩,
  ⟨3101301,3425430⟩,
  ⟨3101258,3425393⟩,
  ⟨3101215,3425356⟩,
  ⟨3101172,3425319⟩
]

theorem screenA125000Block14592_14624 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14592 screenA125000Boundary14624 screenA125000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14592 screenA125000Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14624_14656 : List CellEndpoint := [
  ⟨3101129,3425282⟩,
  ⟨3101086,3425245⟩,
  ⟨3101043,3425207⟩,
  ⟨3101000,3425170⟩,
  ⟨3100957,3425133⟩,
  ⟨3100914,3425096⟩,
  ⟨3100871,3425059⟩,
  ⟨3100828,3425022⟩,
  ⟨3100785,3424985⟩,
  ⟨3100742,3424947⟩,
  ⟨3100699,3424910⟩,
  ⟨3100656,3424873⟩,
  ⟨3100613,3424836⟩,
  ⟨3100570,3424799⟩,
  ⟨3100527,3424762⟩,
  ⟨3100484,3424725⟩,
  ⟨3100441,3424688⟩,
  ⟨3100398,3424650⟩,
  ⟨3100355,3424613⟩,
  ⟨3100312,3424576⟩,
  ⟨3100269,3424539⟩,
  ⟨3100226,3424502⟩,
  ⟨3100183,3424465⟩,
  ⟨3100140,3424428⟩,
  ⟨3100097,3424391⟩,
  ⟨3100054,3424354⟩,
  ⟨3100011,3424316⟩,
  ⟨3099968,3424279⟩,
  ⟨3099925,3424242⟩,
  ⟨3099882,3424205⟩,
  ⟨3099839,3424168⟩,
  ⟨3099796,3424131⟩
]

theorem screenA125000Block14624_14656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14624 screenA125000Boundary14656 screenA125000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14624 screenA125000Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14656_14688 : List CellEndpoint := [
  ⟨3099753,3424094⟩,
  ⟨3099710,3424057⟩,
  ⟨3099667,3424020⟩,
  ⟨3099624,3423983⟩,
  ⟨3099581,3423946⟩,
  ⟨3099538,3423909⟩,
  ⟨3099495,3423871⟩,
  ⟨3099452,3423834⟩,
  ⟨3099409,3423797⟩,
  ⟨3099366,3423760⟩,
  ⟨3099323,3423723⟩,
  ⟨3099280,3423686⟩,
  ⟨3099237,3423649⟩,
  ⟨3099194,3423612⟩,
  ⟨3099151,3423575⟩,
  ⟨3099108,3423538⟩,
  ⟨3099065,3423501⟩,
  ⟨3099022,3423464⟩,
  ⟨3098979,3423427⟩,
  ⟨3098936,3423390⟩,
  ⟨3098894,3423353⟩,
  ⟨3098851,3423316⟩,
  ⟨3098808,3423279⟩,
  ⟨3098765,3423242⟩,
  ⟨3098722,3423205⟩,
  ⟨3098679,3423167⟩,
  ⟨3098636,3423130⟩,
  ⟨3098593,3423093⟩,
  ⟨3098550,3423056⟩,
  ⟨3098507,3423019⟩,
  ⟨3098464,3422982⟩,
  ⟨3098421,3422945⟩
]

theorem screenA125000Block14656_14688 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14656 screenA125000Boundary14688 screenA125000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14656 screenA125000Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14688_14720 : List CellEndpoint := [
  ⟨3098378,3422908⟩,
  ⟨3098336,3422871⟩,
  ⟨3098293,3422834⟩,
  ⟨3098250,3422797⟩,
  ⟨3098207,3422760⟩,
  ⟨3098164,3422723⟩,
  ⟨3098121,3422686⟩,
  ⟨3098078,3422649⟩,
  ⟨3098035,3422612⟩,
  ⟨3097992,3422575⟩,
  ⟨3097949,3422538⟩,
  ⟨3097907,3422501⟩,
  ⟨3097864,3422464⟩,
  ⟨3097821,3422427⟩,
  ⟨3097778,3422390⟩,
  ⟨3097735,3422353⟩,
  ⟨3097692,3422316⟩,
  ⟨3097649,3422279⟩,
  ⟨3097606,3422242⟩,
  ⟨3097564,3422205⟩,
  ⟨3097521,3422168⟩,
  ⟨3097478,3422132⟩,
  ⟨3097435,3422095⟩,
  ⟨3097392,3422058⟩,
  ⟨3097349,3422021⟩,
  ⟨3097306,3421984⟩,
  ⟨3097264,3421947⟩,
  ⟨3097221,3421910⟩,
  ⟨3097178,3421873⟩,
  ⟨3097135,3421836⟩,
  ⟨3097092,3421799⟩,
  ⟨3097049,3421762⟩
]

theorem screenA125000Block14688_14720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14688 screenA125000Boundary14720 screenA125000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14688 screenA125000Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14720_14752 : List CellEndpoint := [
  ⟨3097007,3421725⟩,
  ⟨3096964,3421688⟩,
  ⟨3096921,3421651⟩,
  ⟨3096878,3421614⟩,
  ⟨3096835,3421577⟩,
  ⟨3096792,3421540⟩,
  ⟨3096750,3421503⟩,
  ⟨3096707,3421466⟩,
  ⟨3096664,3421430⟩,
  ⟨3096621,3421393⟩,
  ⟨3096578,3421356⟩,
  ⟨3096535,3421319⟩,
  ⟨3096493,3421282⟩,
  ⟨3096450,3421245⟩,
  ⟨3096407,3421208⟩,
  ⟨3096364,3421171⟩,
  ⟨3096321,3421134⟩,
  ⟨3096279,3421097⟩,
  ⟨3096236,3421060⟩,
  ⟨3096193,3421023⟩,
  ⟨3096150,3420987⟩,
  ⟨3096107,3420950⟩,
  ⟨3096065,3420913⟩,
  ⟨3096022,3420876⟩,
  ⟨3095979,3420839⟩,
  ⟨3095936,3420802⟩,
  ⟨3095893,3420765⟩,
  ⟨3095851,3420728⟩,
  ⟨3095808,3420691⟩,
  ⟨3095765,3420655⟩,
  ⟨3095722,3420618⟩,
  ⟨3095680,3420581⟩
]

theorem screenA125000Block14720_14752 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14720 screenA125000Boundary14752 screenA125000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14720 screenA125000Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14752_14784 : List CellEndpoint := [
  ⟨3095637,3420544⟩,
  ⟨3095594,3420507⟩,
  ⟨3095551,3420470⟩,
  ⟨3095508,3420433⟩,
  ⟨3095466,3420396⟩,
  ⟨3095423,3420360⟩,
  ⟨3095380,3420323⟩,
  ⟨3095337,3420286⟩,
  ⟨3095295,3420249⟩,
  ⟨3095252,3420212⟩,
  ⟨3095209,3420175⟩,
  ⟨3095166,3420138⟩,
  ⟨3095124,3420102⟩,
  ⟨3095081,3420065⟩,
  ⟨3095038,3420028⟩,
  ⟨3094995,3419991⟩,
  ⟨3094953,3419954⟩,
  ⟨3094910,3419917⟩,
  ⟨3094867,3419880⟩,
  ⟨3094824,3419844⟩,
  ⟨3094782,3419807⟩,
  ⟨3094739,3419770⟩,
  ⟨3094696,3419733⟩,
  ⟨3094653,3419696⟩,
  ⟨3094611,3419659⟩,
  ⟨3094568,3419623⟩,
  ⟨3094525,3419586⟩,
  ⟨3094483,3419549⟩,
  ⟨3094440,3419512⟩,
  ⟨3094397,3419475⟩,
  ⟨3094354,3419439⟩,
  ⟨3094312,3419402⟩
]

theorem screenA125000Block14752_14784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14752 screenA125000Boundary14784 screenA125000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14752 screenA125000Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14784_14816 : List CellEndpoint := [
  ⟨3094269,3419365⟩,
  ⟨3094226,3419328⟩,
  ⟨3094183,3419291⟩,
  ⟨3094141,3419255⟩,
  ⟨3094098,3419218⟩,
  ⟨3094055,3419181⟩,
  ⟨3094013,3419144⟩,
  ⟨3093970,3419107⟩,
  ⟨3093927,3419071⟩,
  ⟨3093885,3419034⟩,
  ⟨3093842,3418997⟩,
  ⟨3093799,3418960⟩,
  ⟨3093757,3418923⟩,
  ⟨3093714,3418887⟩,
  ⟨3093671,3418850⟩,
  ⟨3093628,3418813⟩,
  ⟨3093586,3418776⟩,
  ⟨3093543,3418740⟩,
  ⟨3093500,3418703⟩,
  ⟨3093458,3418666⟩,
  ⟨3093415,3418629⟩,
  ⟨3093372,3418592⟩,
  ⟨3093330,3418556⟩,
  ⟨3093287,3418519⟩,
  ⟨3093244,3418482⟩,
  ⟨3093202,3418445⟩,
  ⟨3093159,3418409⟩,
  ⟨3093116,3418372⟩,
  ⟨3093074,3418335⟩,
  ⟨3093031,3418298⟩,
  ⟨3092988,3418262⟩,
  ⟨3092946,3418225⟩
]

theorem screenA125000Block14784_14816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14784 screenA125000Boundary14816 screenA125000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14784 screenA125000Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14816_14848 : List CellEndpoint := [
  ⟨3092903,3418188⟩,
  ⟨3092861,3418151⟩,
  ⟨3092818,3418115⟩,
  ⟨3092775,3418078⟩,
  ⟨3092733,3418041⟩,
  ⟨3092690,3418005⟩,
  ⟨3092647,3417968⟩,
  ⟨3092605,3417931⟩,
  ⟨3092562,3417894⟩,
  ⟨3092519,3417858⟩,
  ⟨3092477,3417821⟩,
  ⟨3092434,3417784⟩,
  ⟨3092392,3417748⟩,
  ⟨3092349,3417711⟩,
  ⟨3092306,3417674⟩,
  ⟨3092264,3417637⟩,
  ⟨3092221,3417601⟩,
  ⟨3092179,3417564⟩,
  ⟨3092136,3417527⟩,
  ⟨3092093,3417491⟩,
  ⟨3092051,3417454⟩,
  ⟨3092008,3417417⟩,
  ⟨3091966,3417380⟩,
  ⟨3091923,3417344⟩,
  ⟨3091880,3417307⟩,
  ⟨3091838,3417270⟩,
  ⟨3091795,3417234⟩,
  ⟨3091753,3417197⟩,
  ⟨3091710,3417160⟩,
  ⟨3091667,3417124⟩,
  ⟨3091625,3417087⟩,
  ⟨3091582,3417050⟩
]

theorem screenA125000Block14816_14848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14816 screenA125000Boundary14848 screenA125000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14816 screenA125000Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14336_14400 : List CellEndpoint := screenA125000Rows14336_14368++screenA125000Rows14368_14400
theorem screenA125000Block14336_14400 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary14400 screenA125000Rows14336_14400 :=
  screenA125000Block14336_14368.append screenA125000Block14368_14400

def screenA125000Rows14400_14464 : List CellEndpoint := screenA125000Rows14400_14432++screenA125000Rows14432_14464
theorem screenA125000Block14400_14464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14400 screenA125000Boundary14464 screenA125000Rows14400_14464 :=
  screenA125000Block14400_14432.append screenA125000Block14432_14464

def screenA125000Rows14336_14464 : List CellEndpoint := screenA125000Rows14336_14400++screenA125000Rows14400_14464
theorem screenA125000Block14336_14464 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary14464 screenA125000Rows14336_14464 :=
  screenA125000Block14336_14400.append screenA125000Block14400_14464

def screenA125000Rows14464_14528 : List CellEndpoint := screenA125000Rows14464_14496++screenA125000Rows14496_14528
theorem screenA125000Block14464_14528 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14464 screenA125000Boundary14528 screenA125000Rows14464_14528 :=
  screenA125000Block14464_14496.append screenA125000Block14496_14528

def screenA125000Rows14528_14592 : List CellEndpoint := screenA125000Rows14528_14560++screenA125000Rows14560_14592
theorem screenA125000Block14528_14592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14528 screenA125000Boundary14592 screenA125000Rows14528_14592 :=
  screenA125000Block14528_14560.append screenA125000Block14560_14592

def screenA125000Rows14464_14592 : List CellEndpoint := screenA125000Rows14464_14528++screenA125000Rows14528_14592
theorem screenA125000Block14464_14592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14464 screenA125000Boundary14592 screenA125000Rows14464_14592 :=
  screenA125000Block14464_14528.append screenA125000Block14528_14592

def screenA125000Rows14336_14592 : List CellEndpoint := screenA125000Rows14336_14464++screenA125000Rows14464_14592
theorem screenA125000Block14336_14592 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary14592 screenA125000Rows14336_14592 :=
  screenA125000Block14336_14464.append screenA125000Block14464_14592

def screenA125000Rows14592_14656 : List CellEndpoint := screenA125000Rows14592_14624++screenA125000Rows14624_14656
theorem screenA125000Block14592_14656 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14592 screenA125000Boundary14656 screenA125000Rows14592_14656 :=
  screenA125000Block14592_14624.append screenA125000Block14624_14656

def screenA125000Rows14656_14720 : List CellEndpoint := screenA125000Rows14656_14688++screenA125000Rows14688_14720
theorem screenA125000Block14656_14720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14656 screenA125000Boundary14720 screenA125000Rows14656_14720 :=
  screenA125000Block14656_14688.append screenA125000Block14688_14720

def screenA125000Rows14592_14720 : List CellEndpoint := screenA125000Rows14592_14656++screenA125000Rows14656_14720
theorem screenA125000Block14592_14720 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14592 screenA125000Boundary14720 screenA125000Rows14592_14720 :=
  screenA125000Block14592_14656.append screenA125000Block14656_14720

def screenA125000Rows14720_14784 : List CellEndpoint := screenA125000Rows14720_14752++screenA125000Rows14752_14784
theorem screenA125000Block14720_14784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14720 screenA125000Boundary14784 screenA125000Rows14720_14784 :=
  screenA125000Block14720_14752.append screenA125000Block14752_14784

def screenA125000Rows14784_14848 : List CellEndpoint := screenA125000Rows14784_14816++screenA125000Rows14816_14848
theorem screenA125000Block14784_14848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14784 screenA125000Boundary14848 screenA125000Rows14784_14848 :=
  screenA125000Block14784_14816.append screenA125000Block14816_14848

def screenA125000Rows14720_14848 : List CellEndpoint := screenA125000Rows14720_14784++screenA125000Rows14784_14848
theorem screenA125000Block14720_14848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14720 screenA125000Boundary14848 screenA125000Rows14720_14848 :=
  screenA125000Block14720_14784.append screenA125000Block14784_14848

def screenA125000Rows14592_14848 : List CellEndpoint := screenA125000Rows14592_14720++screenA125000Rows14720_14848
theorem screenA125000Block14592_14848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14592 screenA125000Boundary14848 screenA125000Rows14592_14848 :=
  screenA125000Block14592_14720.append screenA125000Block14720_14848

def screenA125000Rows14336_14848 : List CellEndpoint := screenA125000Rows14336_14592++screenA125000Rows14592_14848
theorem screenA125000Block14336_14848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14336 screenA125000Boundary14848 screenA125000Rows14336_14848 :=
  screenA125000Block14336_14592.append screenA125000Block14592_14848

end V8.RealModel.ScreenGrid
