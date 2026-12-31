import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows14336_14368 : List CellEndpoint := [
  ⟨3053780,3381651⟩,
  ⟨3053735,3381613⟩,
  ⟨3053691,3381574⟩,
  ⟨3053646,3381536⟩,
  ⟨3053602,3381498⟩,
  ⟨3053557,3381459⟩,
  ⟨3053513,3381421⟩,
  ⟨3053468,3381383⟩,
  ⟨3053424,3381344⟩,
  ⟨3053379,3381306⟩,
  ⟨3053335,3381268⟩,
  ⟨3053290,3381229⟩,
  ⟨3053246,3381191⟩,
  ⟨3053201,3381153⟩,
  ⟨3053157,3381115⟩,
  ⟨3053113,3381076⟩,
  ⟨3053068,3381038⟩,
  ⟨3053024,3381000⟩,
  ⟨3052979,3380961⟩,
  ⟨3052935,3380923⟩,
  ⟨3052890,3380885⟩,
  ⟨3052846,3380847⟩,
  ⟨3052801,3380808⟩,
  ⟨3052757,3380770⟩,
  ⟨3052713,3380732⟩,
  ⟨3052668,3380693⟩,
  ⟨3052624,3380655⟩,
  ⟨3052579,3380617⟩,
  ⟨3052535,3380579⟩,
  ⟨3052490,3380540⟩,
  ⟨3052446,3380502⟩,
  ⟨3052402,3380464⟩
]

theorem screenA104000Block14336_14368 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary14368 screenA104000Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14336 screenA104000Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14368_14400 : List CellEndpoint := [
  ⟨3052357,3380426⟩,
  ⟨3052313,3380387⟩,
  ⟨3052268,3380349⟩,
  ⟨3052224,3380311⟩,
  ⟨3052180,3380273⟩,
  ⟨3052135,3380234⟩,
  ⟨3052091,3380196⟩,
  ⟨3052046,3380158⟩,
  ⟨3052002,3380120⟩,
  ⟨3051958,3380081⟩,
  ⟨3051913,3380043⟩,
  ⟨3051869,3380005⟩,
  ⟨3051824,3379967⟩,
  ⟨3051780,3379928⟩,
  ⟨3051736,3379890⟩,
  ⟨3051691,3379852⟩,
  ⟨3051647,3379814⟩,
  ⟨3051602,3379776⟩,
  ⟨3051558,3379737⟩,
  ⟨3051514,3379699⟩,
  ⟨3051469,3379661⟩,
  ⟨3051425,3379623⟩,
  ⟨3051381,3379585⟩,
  ⟨3051336,3379546⟩,
  ⟨3051292,3379508⟩,
  ⟨3051247,3379470⟩,
  ⟨3051203,3379432⟩,
  ⟨3051159,3379394⟩,
  ⟨3051114,3379355⟩,
  ⟨3051070,3379317⟩,
  ⟨3051026,3379279⟩,
  ⟨3050981,3379241⟩
]

theorem screenA104000Block14368_14400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14368 screenA104000Boundary14400 screenA104000Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14368 screenA104000Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14400_14432 : List CellEndpoint := [
  ⟨3050937,3379203⟩,
  ⟨3050893,3379164⟩,
  ⟨3050848,3379126⟩,
  ⟨3050804,3379088⟩,
  ⟨3050759,3379050⟩,
  ⟨3050715,3379012⟩,
  ⟨3050671,3378974⟩,
  ⟨3050626,3378935⟩,
  ⟨3050582,3378897⟩,
  ⟨3050538,3378859⟩,
  ⟨3050493,3378821⟩,
  ⟨3050449,3378783⟩,
  ⟨3050405,3378745⟩,
  ⟨3050360,3378706⟩,
  ⟨3050316,3378668⟩,
  ⟨3050272,3378630⟩,
  ⟨3050227,3378592⟩,
  ⟨3050183,3378554⟩,
  ⟨3050139,3378516⟩,
  ⟨3050095,3378478⟩,
  ⟨3050050,3378439⟩,
  ⟨3050006,3378401⟩,
  ⟨3049962,3378363⟩,
  ⟨3049917,3378325⟩,
  ⟨3049873,3378287⟩,
  ⟨3049829,3378249⟩,
  ⟨3049784,3378211⟩,
  ⟨3049740,3378173⟩,
  ⟨3049696,3378134⟩,
  ⟨3049652,3378096⟩,
  ⟨3049607,3378058⟩,
  ⟨3049563,3378020⟩
]

theorem screenA104000Block14400_14432 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14400 screenA104000Boundary14432 screenA104000Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14400 screenA104000Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14432_14464 : List CellEndpoint := [
  ⟨3049519,3377982⟩,
  ⟨3049474,3377944⟩,
  ⟨3049430,3377906⟩,
  ⟨3049386,3377868⟩,
  ⟨3049342,3377830⟩,
  ⟨3049297,3377791⟩,
  ⟨3049253,3377753⟩,
  ⟨3049209,3377715⟩,
  ⟨3049165,3377677⟩,
  ⟨3049120,3377639⟩,
  ⟨3049076,3377601⟩,
  ⟨3049032,3377563⟩,
  ⟨3048987,3377525⟩,
  ⟨3048943,3377487⟩,
  ⟨3048899,3377449⟩,
  ⟨3048855,3377411⟩,
  ⟨3048810,3377373⟩,
  ⟨3048766,3377334⟩,
  ⟨3048722,3377296⟩,
  ⟨3048678,3377258⟩,
  ⟨3048633,3377220⟩,
  ⟨3048589,3377182⟩,
  ⟨3048545,3377144⟩,
  ⟨3048501,3377106⟩,
  ⟨3048457,3377068⟩,
  ⟨3048412,3377030⟩,
  ⟨3048368,3376992⟩,
  ⟨3048324,3376954⟩,
  ⟨3048280,3376916⟩,
  ⟨3048235,3376878⟩,
  ⟨3048191,3376840⟩,
  ⟨3048147,3376802⟩
]

theorem screenA104000Block14432_14464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14432 screenA104000Boundary14464 screenA104000Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14432 screenA104000Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14464_14496 : List CellEndpoint := [
  ⟨3048103,3376764⟩,
  ⟨3048059,3376726⟩,
  ⟨3048014,3376688⟩,
  ⟨3047970,3376650⟩,
  ⟨3047926,3376612⟩,
  ⟨3047882,3376574⟩,
  ⟨3047838,3376536⟩,
  ⟨3047793,3376498⟩,
  ⟨3047749,3376459⟩,
  ⟨3047705,3376421⟩,
  ⟨3047661,3376383⟩,
  ⟨3047617,3376345⟩,
  ⟨3047572,3376307⟩,
  ⟨3047528,3376269⟩,
  ⟨3047484,3376231⟩,
  ⟨3047440,3376193⟩,
  ⟨3047396,3376155⟩,
  ⟨3047352,3376117⟩,
  ⟨3047307,3376079⟩,
  ⟨3047263,3376041⟩,
  ⟨3047219,3376003⟩,
  ⟨3047175,3375965⟩,
  ⟨3047131,3375927⟩,
  ⟨3047087,3375889⟩,
  ⟨3047042,3375851⟩,
  ⟨3046998,3375814⟩,
  ⟨3046954,3375776⟩,
  ⟨3046910,3375738⟩,
  ⟨3046866,3375700⟩,
  ⟨3046822,3375662⟩,
  ⟨3046778,3375624⟩,
  ⟨3046733,3375586⟩
]

theorem screenA104000Block14464_14496 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14464 screenA104000Boundary14496 screenA104000Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14464 screenA104000Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14496_14528 : List CellEndpoint := [
  ⟨3046689,3375548⟩,
  ⟨3046645,3375510⟩,
  ⟨3046601,3375472⟩,
  ⟨3046557,3375434⟩,
  ⟨3046513,3375396⟩,
  ⟨3046469,3375358⟩,
  ⟨3046424,3375320⟩,
  ⟨3046380,3375282⟩,
  ⟨3046336,3375244⟩,
  ⟨3046292,3375206⟩,
  ⟨3046248,3375168⟩,
  ⟨3046204,3375130⟩,
  ⟨3046160,3375092⟩,
  ⟨3046116,3375054⟩,
  ⟨3046072,3375016⟩,
  ⟨3046027,3374978⟩,
  ⟨3045983,3374941⟩,
  ⟨3045939,3374903⟩,
  ⟨3045895,3374865⟩,
  ⟨3045851,3374827⟩,
  ⟨3045807,3374789⟩,
  ⟨3045763,3374751⟩,
  ⟨3045719,3374713⟩,
  ⟨3045675,3374675⟩,
  ⟨3045631,3374637⟩,
  ⟨3045586,3374599⟩,
  ⟨3045542,3374561⟩,
  ⟨3045498,3374523⟩,
  ⟨3045454,3374486⟩,
  ⟨3045410,3374448⟩,
  ⟨3045366,3374410⟩,
  ⟨3045322,3374372⟩
]

theorem screenA104000Block14496_14528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14496 screenA104000Boundary14528 screenA104000Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14496 screenA104000Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14528_14560 : List CellEndpoint := [
  ⟨3045278,3374334⟩,
  ⟨3045234,3374296⟩,
  ⟨3045190,3374258⟩,
  ⟨3045146,3374220⟩,
  ⟨3045102,3374182⟩,
  ⟨3045058,3374145⟩,
  ⟨3045013,3374107⟩,
  ⟨3044969,3374069⟩,
  ⟨3044925,3374031⟩,
  ⟨3044881,3373993⟩,
  ⟨3044837,3373955⟩,
  ⟨3044793,3373917⟩,
  ⟨3044749,3373879⟩,
  ⟨3044705,3373842⟩,
  ⟨3044661,3373804⟩,
  ⟨3044617,3373766⟩,
  ⟨3044573,3373728⟩,
  ⟨3044529,3373690⟩,
  ⟨3044485,3373652⟩,
  ⟨3044441,3373614⟩,
  ⟨3044397,3373577⟩,
  ⟨3044353,3373539⟩,
  ⟨3044309,3373501⟩,
  ⟨3044265,3373463⟩,
  ⟨3044221,3373425⟩,
  ⟨3044177,3373387⟩,
  ⟨3044133,3373350⟩,
  ⟨3044089,3373312⟩,
  ⟨3044045,3373274⟩,
  ⟨3044001,3373236⟩,
  ⟨3043957,3373198⟩,
  ⟨3043912,3373160⟩
]

theorem screenA104000Block14528_14560 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14528 screenA104000Boundary14560 screenA104000Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14528 screenA104000Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14560_14592 : List CellEndpoint := [
  ⟨3043868,3373123⟩,
  ⟨3043824,3373085⟩,
  ⟨3043780,3373047⟩,
  ⟨3043736,3373009⟩,
  ⟨3043692,3372971⟩,
  ⟨3043648,3372934⟩,
  ⟨3043604,3372896⟩,
  ⟨3043560,3372858⟩,
  ⟨3043516,3372820⟩,
  ⟨3043472,3372782⟩,
  ⟨3043429,3372744⟩,
  ⟨3043385,3372707⟩,
  ⟨3043341,3372669⟩,
  ⟨3043297,3372631⟩,
  ⟨3043253,3372593⟩,
  ⟨3043209,3372556⟩,
  ⟨3043165,3372518⟩,
  ⟨3043121,3372480⟩,
  ⟨3043077,3372442⟩,
  ⟨3043033,3372404⟩,
  ⟨3042989,3372367⟩,
  ⟨3042945,3372329⟩,
  ⟨3042901,3372291⟩,
  ⟨3042857,3372253⟩,
  ⟨3042813,3372216⟩,
  ⟨3042769,3372178⟩,
  ⟨3042725,3372140⟩,
  ⟨3042681,3372102⟩,
  ⟨3042637,3372064⟩,
  ⟨3042593,3372027⟩,
  ⟨3042549,3371989⟩,
  ⟨3042505,3371951⟩
]

theorem screenA104000Block14560_14592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14560 screenA104000Boundary14592 screenA104000Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14560 screenA104000Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14592_14624 : List CellEndpoint := [
  ⟨3042461,3371913⟩,
  ⟨3042417,3371876⟩,
  ⟨3042373,3371838⟩,
  ⟨3042330,3371800⟩,
  ⟨3042286,3371762⟩,
  ⟨3042242,3371725⟩,
  ⟨3042198,3371687⟩,
  ⟨3042154,3371649⟩,
  ⟨3042110,3371612⟩,
  ⟨3042066,3371574⟩,
  ⟨3042022,3371536⟩,
  ⟨3041978,3371498⟩,
  ⟨3041934,3371461⟩,
  ⟨3041890,3371423⟩,
  ⟨3041846,3371385⟩,
  ⟨3041803,3371347⟩,
  ⟨3041759,3371310⟩,
  ⟨3041715,3371272⟩,
  ⟨3041671,3371234⟩,
  ⟨3041627,3371197⟩,
  ⟨3041583,3371159⟩,
  ⟨3041539,3371121⟩,
  ⟨3041495,3371084⟩,
  ⟨3041451,3371046⟩,
  ⟨3041407,3371008⟩,
  ⟨3041364,3370970⟩,
  ⟨3041320,3370933⟩,
  ⟨3041276,3370895⟩,
  ⟨3041232,3370857⟩,
  ⟨3041188,3370820⟩,
  ⟨3041144,3370782⟩,
  ⟨3041100,3370744⟩
]

theorem screenA104000Block14592_14624 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14592 screenA104000Boundary14624 screenA104000Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14592 screenA104000Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14624_14656 : List CellEndpoint := [
  ⟨3041056,3370707⟩,
  ⟨3041013,3370669⟩,
  ⟨3040969,3370631⟩,
  ⟨3040925,3370594⟩,
  ⟨3040881,3370556⟩,
  ⟨3040837,3370518⟩,
  ⟨3040793,3370481⟩,
  ⟨3040749,3370443⟩,
  ⟨3040706,3370405⟩,
  ⟨3040662,3370368⟩,
  ⟨3040618,3370330⟩,
  ⟨3040574,3370292⟩,
  ⟨3040530,3370255⟩,
  ⟨3040486,3370217⟩,
  ⟨3040442,3370179⟩,
  ⟨3040399,3370142⟩,
  ⟨3040355,3370104⟩,
  ⟨3040311,3370066⟩,
  ⟨3040267,3370029⟩,
  ⟨3040223,3369991⟩,
  ⟨3040179,3369953⟩,
  ⟨3040136,3369916⟩,
  ⟨3040092,3369878⟩,
  ⟨3040048,3369841⟩,
  ⟨3040004,3369803⟩,
  ⟨3039960,3369765⟩,
  ⟨3039917,3369728⟩,
  ⟨3039873,3369690⟩,
  ⟨3039829,3369652⟩,
  ⟨3039785,3369615⟩,
  ⟨3039741,3369577⟩,
  ⟨3039697,3369540⟩
]

theorem screenA104000Block14624_14656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14624 screenA104000Boundary14656 screenA104000Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14624 screenA104000Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14656_14688 : List CellEndpoint := [
  ⟨3039654,3369502⟩,
  ⟨3039610,3369464⟩,
  ⟨3039566,3369427⟩,
  ⟨3039522,3369389⟩,
  ⟨3039478,3369352⟩,
  ⟨3039435,3369314⟩,
  ⟨3039391,3369276⟩,
  ⟨3039347,3369239⟩,
  ⟨3039303,3369201⟩,
  ⟨3039260,3369164⟩,
  ⟨3039216,3369126⟩,
  ⟨3039172,3369088⟩,
  ⟨3039128,3369051⟩,
  ⟨3039084,3369013⟩,
  ⟨3039041,3368976⟩,
  ⟨3038997,3368938⟩,
  ⟨3038953,3368901⟩,
  ⟨3038909,3368863⟩,
  ⟨3038866,3368825⟩,
  ⟨3038822,3368788⟩,
  ⟨3038778,3368750⟩,
  ⟨3038734,3368713⟩,
  ⟨3038691,3368675⟩,
  ⟨3038647,3368638⟩,
  ⟨3038603,3368600⟩,
  ⟨3038559,3368562⟩,
  ⟨3038516,3368525⟩,
  ⟨3038472,3368487⟩,
  ⟨3038428,3368450⟩,
  ⟨3038384,3368412⟩,
  ⟨3038341,3368375⟩,
  ⟨3038297,3368337⟩
]

theorem screenA104000Block14656_14688 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14656 screenA104000Boundary14688 screenA104000Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14656 screenA104000Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14688_14720 : List CellEndpoint := [
  ⟨3038253,3368300⟩,
  ⟨3038209,3368262⟩,
  ⟨3038166,3368225⟩,
  ⟨3038122,3368187⟩,
  ⟨3038078,3368150⟩,
  ⟨3038034,3368112⟩,
  ⟨3037991,3368074⟩,
  ⟨3037947,3368037⟩,
  ⟨3037903,3367999⟩,
  ⟨3037860,3367962⟩,
  ⟨3037816,3367924⟩,
  ⟨3037772,3367887⟩,
  ⟨3037728,3367849⟩,
  ⟨3037685,3367812⟩,
  ⟨3037641,3367774⟩,
  ⟨3037597,3367737⟩,
  ⟨3037554,3367699⟩,
  ⟨3037510,3367662⟩,
  ⟨3037466,3367624⟩,
  ⟨3037422,3367587⟩,
  ⟨3037379,3367549⟩,
  ⟨3037335,3367512⟩,
  ⟨3037291,3367474⟩,
  ⟨3037248,3367437⟩,
  ⟨3037204,3367399⟩,
  ⟨3037160,3367362⟩,
  ⟨3037117,3367324⟩,
  ⟨3037073,3367287⟩,
  ⟨3037029,3367249⟩,
  ⟨3036986,3367212⟩,
  ⟨3036942,3367175⟩,
  ⟨3036898,3367137⟩
]

theorem screenA104000Block14688_14720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14688 screenA104000Boundary14720 screenA104000Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14688 screenA104000Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14720_14752 : List CellEndpoint := [
  ⟨3036855,3367100⟩,
  ⟨3036811,3367062⟩,
  ⟨3036767,3367025⟩,
  ⟨3036724,3366987⟩,
  ⟨3036680,3366950⟩,
  ⟨3036636,3366912⟩,
  ⟨3036593,3366875⟩,
  ⟨3036549,3366837⟩,
  ⟨3036505,3366800⟩,
  ⟨3036462,3366762⟩,
  ⟨3036418,3366725⟩,
  ⟨3036374,3366688⟩,
  ⟨3036331,3366650⟩,
  ⟨3036287,3366613⟩,
  ⟨3036243,3366575⟩,
  ⟨3036200,3366538⟩,
  ⟨3036156,3366500⟩,
  ⟨3036112,3366463⟩,
  ⟨3036069,3366425⟩,
  ⟨3036025,3366388⟩,
  ⟨3035982,3366351⟩,
  ⟨3035938,3366313⟩,
  ⟨3035894,3366276⟩,
  ⟨3035851,3366238⟩,
  ⟨3035807,3366201⟩,
  ⟨3035763,3366164⟩,
  ⟨3035720,3366126⟩,
  ⟨3035676,3366089⟩,
  ⟨3035633,3366051⟩,
  ⟨3035589,3366014⟩,
  ⟨3035545,3365977⟩,
  ⟨3035502,3365939⟩
]

theorem screenA104000Block14720_14752 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14720 screenA104000Boundary14752 screenA104000Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14720 screenA104000Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14752_14784 : List CellEndpoint := [
  ⟨3035458,3365902⟩,
  ⟨3035415,3365864⟩,
  ⟨3035371,3365827⟩,
  ⟨3035327,3365790⟩,
  ⟨3035284,3365752⟩,
  ⟨3035240,3365715⟩,
  ⟨3035197,3365677⟩,
  ⟨3035153,3365640⟩,
  ⟨3035109,3365603⟩,
  ⟨3035066,3365565⟩,
  ⟨3035022,3365528⟩,
  ⟨3034979,3365490⟩,
  ⟨3034935,3365453⟩,
  ⟨3034891,3365416⟩,
  ⟨3034848,3365378⟩,
  ⟨3034804,3365341⟩,
  ⟨3034761,3365304⟩,
  ⟨3034717,3365266⟩,
  ⟨3034674,3365229⟩,
  ⟨3034630,3365192⟩,
  ⟨3034586,3365154⟩,
  ⟨3034543,3365117⟩,
  ⟨3034499,3365079⟩,
  ⟨3034456,3365042⟩,
  ⟨3034412,3365005⟩,
  ⟨3034369,3364967⟩,
  ⟨3034325,3364930⟩,
  ⟨3034282,3364893⟩,
  ⟨3034238,3364855⟩,
  ⟨3034194,3364818⟩,
  ⟨3034151,3364781⟩,
  ⟨3034107,3364743⟩
]

theorem screenA104000Block14752_14784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14752 screenA104000Boundary14784 screenA104000Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14752 screenA104000Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14784_14816 : List CellEndpoint := [
  ⟨3034064,3364706⟩,
  ⟨3034020,3364669⟩,
  ⟨3033977,3364631⟩,
  ⟨3033933,3364594⟩,
  ⟨3033890,3364557⟩,
  ⟨3033846,3364519⟩,
  ⟨3033803,3364482⟩,
  ⟨3033759,3364445⟩,
  ⟨3033716,3364408⟩,
  ⟨3033672,3364370⟩,
  ⟨3033629,3364333⟩,
  ⟨3033585,3364296⟩,
  ⟨3033542,3364258⟩,
  ⟨3033498,3364221⟩,
  ⟨3033455,3364184⟩,
  ⟨3033411,3364146⟩,
  ⟨3033368,3364109⟩,
  ⟨3033324,3364072⟩,
  ⟨3033281,3364034⟩,
  ⟨3033237,3363997⟩,
  ⟨3033194,3363960⟩,
  ⟨3033150,3363923⟩,
  ⟨3033107,3363885⟩,
  ⟨3033063,3363848⟩,
  ⟨3033020,3363811⟩,
  ⟨3032976,3363774⟩,
  ⟨3032933,3363736⟩,
  ⟨3032889,3363699⟩,
  ⟨3032846,3363662⟩,
  ⟨3032802,3363624⟩,
  ⟨3032759,3363587⟩,
  ⟨3032715,3363550⟩
]

theorem screenA104000Block14784_14816 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14784 screenA104000Boundary14816 screenA104000Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14784 screenA104000Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14816_14848 : List CellEndpoint := [
  ⟨3032672,3363513⟩,
  ⟨3032628,3363475⟩,
  ⟨3032585,3363438⟩,
  ⟨3032541,3363401⟩,
  ⟨3032498,3363364⟩,
  ⟨3032454,3363326⟩,
  ⟨3032411,3363289⟩,
  ⟨3032368,3363252⟩,
  ⟨3032324,3363215⟩,
  ⟨3032281,3363177⟩,
  ⟨3032237,3363140⟩,
  ⟨3032194,3363103⟩,
  ⟨3032150,3363066⟩,
  ⟨3032107,3363028⟩,
  ⟨3032063,3362991⟩,
  ⟨3032020,3362954⟩,
  ⟨3031977,3362917⟩,
  ⟨3031933,3362880⟩,
  ⟨3031890,3362842⟩,
  ⟨3031846,3362805⟩,
  ⟨3031803,3362768⟩,
  ⟨3031759,3362731⟩,
  ⟨3031716,3362693⟩,
  ⟨3031673,3362656⟩,
  ⟨3031629,3362619⟩,
  ⟨3031586,3362582⟩,
  ⟨3031542,3362545⟩,
  ⟨3031499,3362507⟩,
  ⟨3031455,3362470⟩,
  ⟨3031412,3362433⟩,
  ⟨3031369,3362396⟩,
  ⟨3031325,3362359⟩
]

theorem screenA104000Block14816_14848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14816 screenA104000Boundary14848 screenA104000Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 14816 screenA104000Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows14336_14400 : List CellEndpoint := screenA104000Rows14336_14368++screenA104000Rows14368_14400
theorem screenA104000Block14336_14400 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary14400 screenA104000Rows14336_14400 :=
  screenA104000Block14336_14368.append screenA104000Block14368_14400

def screenA104000Rows14400_14464 : List CellEndpoint := screenA104000Rows14400_14432++screenA104000Rows14432_14464
theorem screenA104000Block14400_14464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14400 screenA104000Boundary14464 screenA104000Rows14400_14464 :=
  screenA104000Block14400_14432.append screenA104000Block14432_14464

def screenA104000Rows14336_14464 : List CellEndpoint := screenA104000Rows14336_14400++screenA104000Rows14400_14464
theorem screenA104000Block14336_14464 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary14464 screenA104000Rows14336_14464 :=
  screenA104000Block14336_14400.append screenA104000Block14400_14464

def screenA104000Rows14464_14528 : List CellEndpoint := screenA104000Rows14464_14496++screenA104000Rows14496_14528
theorem screenA104000Block14464_14528 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14464 screenA104000Boundary14528 screenA104000Rows14464_14528 :=
  screenA104000Block14464_14496.append screenA104000Block14496_14528

def screenA104000Rows14528_14592 : List CellEndpoint := screenA104000Rows14528_14560++screenA104000Rows14560_14592
theorem screenA104000Block14528_14592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14528 screenA104000Boundary14592 screenA104000Rows14528_14592 :=
  screenA104000Block14528_14560.append screenA104000Block14560_14592

def screenA104000Rows14464_14592 : List CellEndpoint := screenA104000Rows14464_14528++screenA104000Rows14528_14592
theorem screenA104000Block14464_14592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14464 screenA104000Boundary14592 screenA104000Rows14464_14592 :=
  screenA104000Block14464_14528.append screenA104000Block14528_14592

def screenA104000Rows14336_14592 : List CellEndpoint := screenA104000Rows14336_14464++screenA104000Rows14464_14592
theorem screenA104000Block14336_14592 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary14592 screenA104000Rows14336_14592 :=
  screenA104000Block14336_14464.append screenA104000Block14464_14592

def screenA104000Rows14592_14656 : List CellEndpoint := screenA104000Rows14592_14624++screenA104000Rows14624_14656
theorem screenA104000Block14592_14656 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14592 screenA104000Boundary14656 screenA104000Rows14592_14656 :=
  screenA104000Block14592_14624.append screenA104000Block14624_14656

def screenA104000Rows14656_14720 : List CellEndpoint := screenA104000Rows14656_14688++screenA104000Rows14688_14720
theorem screenA104000Block14656_14720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14656 screenA104000Boundary14720 screenA104000Rows14656_14720 :=
  screenA104000Block14656_14688.append screenA104000Block14688_14720

def screenA104000Rows14592_14720 : List CellEndpoint := screenA104000Rows14592_14656++screenA104000Rows14656_14720
theorem screenA104000Block14592_14720 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14592 screenA104000Boundary14720 screenA104000Rows14592_14720 :=
  screenA104000Block14592_14656.append screenA104000Block14656_14720

def screenA104000Rows14720_14784 : List CellEndpoint := screenA104000Rows14720_14752++screenA104000Rows14752_14784
theorem screenA104000Block14720_14784 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14720 screenA104000Boundary14784 screenA104000Rows14720_14784 :=
  screenA104000Block14720_14752.append screenA104000Block14752_14784

def screenA104000Rows14784_14848 : List CellEndpoint := screenA104000Rows14784_14816++screenA104000Rows14816_14848
theorem screenA104000Block14784_14848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14784 screenA104000Boundary14848 screenA104000Rows14784_14848 :=
  screenA104000Block14784_14816.append screenA104000Block14816_14848

def screenA104000Rows14720_14848 : List CellEndpoint := screenA104000Rows14720_14784++screenA104000Rows14784_14848
theorem screenA104000Block14720_14848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14720 screenA104000Boundary14848 screenA104000Rows14720_14848 :=
  screenA104000Block14720_14784.append screenA104000Block14784_14848

def screenA104000Rows14592_14848 : List CellEndpoint := screenA104000Rows14592_14720++screenA104000Rows14720_14848
theorem screenA104000Block14592_14848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14592 screenA104000Boundary14848 screenA104000Rows14592_14848 :=
  screenA104000Block14592_14720.append screenA104000Block14720_14848

def screenA104000Rows14336_14848 : List CellEndpoint := screenA104000Rows14336_14592++screenA104000Rows14592_14848
theorem screenA104000Block14336_14848 : GridCertificateBlock screenA104000Parameters screenA104000Boundary14336 screenA104000Boundary14848 screenA104000Rows14336_14848 :=
  screenA104000Block14336_14592.append screenA104000Block14592_14848

end V8.RealModel.ScreenGrid
