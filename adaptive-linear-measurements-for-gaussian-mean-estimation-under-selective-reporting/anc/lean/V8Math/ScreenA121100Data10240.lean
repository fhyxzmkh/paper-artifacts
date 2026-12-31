import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows10240_10272 : List CellEndpoint := [
  ⟨3305738,3605915⟩,
  ⟨3305682,3605864⟩,
  ⟨3305625,3605814⟩,
  ⟨3305569,3605763⟩,
  ⟨3305513,3605712⟩,
  ⟨3305457,3605662⟩,
  ⟨3305400,3605611⟩,
  ⟨3305344,3605560⟩,
  ⟨3305288,3605509⟩,
  ⟨3305232,3605459⟩,
  ⟨3305175,3605408⟩,
  ⟨3305119,3605357⟩,
  ⟨3305063,3605307⟩,
  ⟨3305007,3605256⟩,
  ⟨3304950,3605205⟩,
  ⟨3304894,3605155⟩,
  ⟨3304838,3605104⟩,
  ⟨3304782,3605054⟩,
  ⟨3304726,3605003⟩,
  ⟨3304669,3604952⟩,
  ⟨3304613,3604902⟩,
  ⟨3304557,3604851⟩,
  ⟨3304501,3604800⟩,
  ⟨3304445,3604750⟩,
  ⟨3304388,3604699⟩,
  ⟨3304332,3604649⟩,
  ⟨3304276,3604598⟩,
  ⟨3304220,3604547⟩,
  ⟨3304164,3604497⟩,
  ⟨3304108,3604446⟩,
  ⟨3304051,3604396⟩,
  ⟨3303995,3604345⟩
]

theorem screenA121100Block10240_10272 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary10272 screenA121100Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10240 screenA121100Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10272_10304 : List CellEndpoint := [
  ⟨3303939,3604294⟩,
  ⟨3303883,3604244⟩,
  ⟨3303827,3604193⟩,
  ⟨3303771,3604143⟩,
  ⟨3303715,3604092⟩,
  ⟨3303659,3604042⟩,
  ⟨3303602,3603991⟩,
  ⟨3303546,3603941⟩,
  ⟨3303490,3603890⟩,
  ⟨3303434,3603839⟩,
  ⟨3303378,3603789⟩,
  ⟨3303322,3603738⟩,
  ⟨3303266,3603688⟩,
  ⟨3303210,3603637⟩,
  ⟨3303154,3603587⟩,
  ⟨3303098,3603536⟩,
  ⟨3303041,3603486⟩,
  ⟨3302985,3603435⟩,
  ⟨3302929,3603385⟩,
  ⟨3302873,3603334⟩,
  ⟨3302817,3603284⟩,
  ⟨3302761,3603233⟩,
  ⟨3302705,3603183⟩,
  ⟨3302649,3603132⟩,
  ⟨3302593,3603082⟩,
  ⟨3302537,3603031⟩,
  ⟨3302481,3602981⟩,
  ⟨3302425,3602931⟩,
  ⟨3302369,3602880⟩,
  ⟨3302313,3602830⟩,
  ⟨3302257,3602779⟩,
  ⟨3302201,3602729⟩
]

theorem screenA121100Block10272_10304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10272 screenA121100Boundary10304 screenA121100Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10272 screenA121100Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10304_10336 : List CellEndpoint := [
  ⟨3302145,3602678⟩,
  ⟨3302089,3602628⟩,
  ⟨3302033,3602577⟩,
  ⟨3301977,3602527⟩,
  ⟨3301921,3602477⟩,
  ⟨3301865,3602426⟩,
  ⟨3301809,3602376⟩,
  ⟨3301753,3602325⟩,
  ⟨3301697,3602275⟩,
  ⟨3301641,3602225⟩,
  ⟨3301585,3602174⟩,
  ⟨3301529,3602124⟩,
  ⟨3301473,3602073⟩,
  ⟨3301417,3602023⟩,
  ⟨3301361,3601973⟩,
  ⟨3301305,3601922⟩,
  ⟨3301249,3601872⟩,
  ⟨3301193,3601821⟩,
  ⟨3301137,3601771⟩,
  ⟨3301081,3601721⟩,
  ⟨3301025,3601670⟩,
  ⟨3300969,3601620⟩,
  ⟨3300913,3601570⟩,
  ⟨3300857,3601519⟩,
  ⟨3300802,3601469⟩,
  ⟨3300746,3601419⟩,
  ⟨3300690,3601368⟩,
  ⟨3300634,3601318⟩,
  ⟨3300578,3601268⟩,
  ⟨3300522,3601217⟩,
  ⟨3300466,3601167⟩,
  ⟨3300410,3601117⟩
]

theorem screenA121100Block10304_10336 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10304 screenA121100Boundary10336 screenA121100Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10304 screenA121100Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10336_10368 : List CellEndpoint := [
  ⟨3300354,3601066⟩,
  ⟨3300298,3601016⟩,
  ⟨3300243,3600966⟩,
  ⟨3300187,3600916⟩,
  ⟨3300131,3600865⟩,
  ⟨3300075,3600815⟩,
  ⟨3300019,3600765⟩,
  ⟨3299963,3600714⟩,
  ⟨3299907,3600664⟩,
  ⟨3299852,3600614⟩,
  ⟨3299796,3600564⟩,
  ⟨3299740,3600513⟩,
  ⟨3299684,3600463⟩,
  ⟨3299628,3600413⟩,
  ⟨3299572,3600363⟩,
  ⟨3299517,3600312⟩,
  ⟨3299461,3600262⟩,
  ⟨3299405,3600212⟩,
  ⟨3299349,3600162⟩,
  ⟨3299293,3600112⟩,
  ⟨3299238,3600061⟩,
  ⟨3299182,3600011⟩,
  ⟨3299126,3599961⟩,
  ⟨3299070,3599911⟩,
  ⟨3299014,3599860⟩,
  ⟨3298959,3599810⟩,
  ⟨3298903,3599760⟩,
  ⟨3298847,3599710⟩,
  ⟨3298791,3599660⟩,
  ⟨3298736,3599610⟩,
  ⟨3298680,3599559⟩,
  ⟨3298624,3599509⟩
]

theorem screenA121100Block10336_10368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10336 screenA121100Boundary10368 screenA121100Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10336 screenA121100Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10368_10400 : List CellEndpoint := [
  ⟨3298568,3599459⟩,
  ⟨3298513,3599409⟩,
  ⟨3298457,3599359⟩,
  ⟨3298401,3599309⟩,
  ⟨3298345,3599258⟩,
  ⟨3298290,3599208⟩,
  ⟨3298234,3599158⟩,
  ⟨3298178,3599108⟩,
  ⟨3298123,3599058⟩,
  ⟨3298067,3599008⟩,
  ⟨3298011,3598958⟩,
  ⟨3297955,3598907⟩,
  ⟨3297900,3598857⟩,
  ⟨3297844,3598807⟩,
  ⟨3297788,3598757⟩,
  ⟨3297733,3598707⟩,
  ⟨3297677,3598657⟩,
  ⟨3297621,3598607⟩,
  ⟨3297566,3598557⟩,
  ⟨3297510,3598507⟩,
  ⟨3297454,3598457⟩,
  ⟨3297399,3598406⟩,
  ⟨3297343,3598356⟩,
  ⟨3297287,3598306⟩,
  ⟨3297232,3598256⟩,
  ⟨3297176,3598206⟩,
  ⟨3297120,3598156⟩,
  ⟨3297065,3598106⟩,
  ⟨3297009,3598056⟩,
  ⟨3296954,3598006⟩,
  ⟨3296898,3597956⟩,
  ⟨3296842,3597906⟩
]

theorem screenA121100Block10368_10400 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10368 screenA121100Boundary10400 screenA121100Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10368 screenA121100Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10400_10432 : List CellEndpoint := [
  ⟨3296787,3597856⟩,
  ⟨3296731,3597806⟩,
  ⟨3296676,3597756⟩,
  ⟨3296620,3597706⟩,
  ⟨3296564,3597656⟩,
  ⟨3296509,3597606⟩,
  ⟨3296453,3597556⟩,
  ⟨3296398,3597506⟩,
  ⟨3296342,3597456⟩,
  ⟨3296286,3597406⟩,
  ⟨3296231,3597356⟩,
  ⟨3296175,3597306⟩,
  ⟨3296120,3597256⟩,
  ⟨3296064,3597206⟩,
  ⟨3296009,3597156⟩,
  ⟨3295953,3597106⟩,
  ⟨3295897,3597056⟩,
  ⟨3295842,3597006⟩,
  ⟨3295786,3596956⟩,
  ⟨3295731,3596906⟩,
  ⟨3295675,3596856⟩,
  ⟨3295620,3596806⟩,
  ⟨3295564,3596756⟩,
  ⟨3295509,3596706⟩,
  ⟨3295453,3596656⟩,
  ⟨3295398,3596606⟩,
  ⟨3295342,3596556⟩,
  ⟨3295287,3596507⟩,
  ⟨3295231,3596457⟩,
  ⟨3295176,3596407⟩,
  ⟨3295120,3596357⟩,
  ⟨3295065,3596307⟩
]

theorem screenA121100Block10400_10432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10400 screenA121100Boundary10432 screenA121100Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10400 screenA121100Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10432_10464 : List CellEndpoint := [
  ⟨3295009,3596257⟩,
  ⟨3294954,3596207⟩,
  ⟨3294898,3596157⟩,
  ⟨3294843,3596107⟩,
  ⟨3294787,3596057⟩,
  ⟨3294732,3596008⟩,
  ⟨3294676,3595958⟩,
  ⟨3294621,3595908⟩,
  ⟨3294565,3595858⟩,
  ⟨3294510,3595808⟩,
  ⟨3294454,3595758⟩,
  ⟨3294399,3595708⟩,
  ⟨3294343,3595659⟩,
  ⟨3294288,3595609⟩,
  ⟨3294233,3595559⟩,
  ⟨3294177,3595509⟩,
  ⟨3294122,3595459⟩,
  ⟨3294066,3595409⟩,
  ⟨3294011,3595360⟩,
  ⟨3293956,3595310⟩,
  ⟨3293900,3595260⟩,
  ⟨3293845,3595210⟩,
  ⟨3293789,3595160⟩,
  ⟨3293734,3595111⟩,
  ⟨3293679,3595061⟩,
  ⟨3293623,3595011⟩,
  ⟨3293568,3594961⟩,
  ⟨3293512,3594911⟩,
  ⟨3293457,3594862⟩,
  ⟨3293402,3594812⟩,
  ⟨3293346,3594762⟩,
  ⟨3293291,3594712⟩
]

theorem screenA121100Block10432_10464 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10432 screenA121100Boundary10464 screenA121100Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10432 screenA121100Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10464_10496 : List CellEndpoint := [
  ⟨3293236,3594662⟩,
  ⟨3293180,3594613⟩,
  ⟨3293125,3594563⟩,
  ⟨3293070,3594513⟩,
  ⟨3293014,3594463⟩,
  ⟨3292959,3594414⟩,
  ⟨3292904,3594364⟩,
  ⟨3292848,3594314⟩,
  ⟨3292793,3594264⟩,
  ⟨3292738,3594215⟩,
  ⟨3292682,3594165⟩,
  ⟨3292627,3594115⟩,
  ⟨3292572,3594066⟩,
  ⟨3292516,3594016⟩,
  ⟨3292461,3593966⟩,
  ⟨3292406,3593916⟩,
  ⟨3292351,3593867⟩,
  ⟨3292295,3593817⟩,
  ⟨3292240,3593767⟩,
  ⟨3292185,3593718⟩,
  ⟨3292129,3593668⟩,
  ⟨3292074,3593618⟩,
  ⟨3292019,3593569⟩,
  ⟨3291964,3593519⟩,
  ⟨3291908,3593469⟩,
  ⟨3291853,3593420⟩,
  ⟨3291798,3593370⟩,
  ⟨3291743,3593320⟩,
  ⟨3291687,3593271⟩,
  ⟨3291632,3593221⟩,
  ⟨3291577,3593171⟩,
  ⟨3291522,3593122⟩
]

theorem screenA121100Block10464_10496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10464 screenA121100Boundary10496 screenA121100Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10464 screenA121100Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10496_10528 : List CellEndpoint := [
  ⟨3291466,3593072⟩,
  ⟨3291411,3593023⟩,
  ⟨3291356,3592973⟩,
  ⟨3291301,3592923⟩,
  ⟨3291246,3592874⟩,
  ⟨3291190,3592824⟩,
  ⟨3291135,3592774⟩,
  ⟨3291080,3592725⟩,
  ⟨3291025,3592675⟩,
  ⟨3290970,3592626⟩,
  ⟨3290914,3592576⟩,
  ⟨3290859,3592526⟩,
  ⟨3290804,3592477⟩,
  ⟨3290749,3592427⟩,
  ⟨3290694,3592378⟩,
  ⟨3290639,3592328⟩,
  ⟨3290583,3592279⟩,
  ⟨3290528,3592229⟩,
  ⟨3290473,3592179⟩,
  ⟨3290418,3592130⟩,
  ⟨3290363,3592080⟩,
  ⟨3290308,3592031⟩,
  ⟨3290252,3591981⟩,
  ⟨3290197,3591932⟩,
  ⟨3290142,3591882⟩,
  ⟨3290087,3591833⟩,
  ⟨3290032,3591783⟩,
  ⟨3289977,3591734⟩,
  ⟨3289922,3591684⟩,
  ⟨3289867,3591635⟩,
  ⟨3289812,3591585⟩,
  ⟨3289756,3591536⟩
]

theorem screenA121100Block10496_10528 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10496 screenA121100Boundary10528 screenA121100Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10496 screenA121100Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10528_10560 : List CellEndpoint := [
  ⟨3289701,3591486⟩,
  ⟨3289646,3591437⟩,
  ⟨3289591,3591387⟩,
  ⟨3289536,3591338⟩,
  ⟨3289481,3591288⟩,
  ⟨3289426,3591239⟩,
  ⟨3289371,3591189⟩,
  ⟨3289316,3591140⟩,
  ⟨3289261,3591090⟩,
  ⟨3289206,3591041⟩,
  ⟨3289151,3590991⟩,
  ⟨3289095,3590942⟩,
  ⟨3289040,3590892⟩,
  ⟨3288985,3590843⟩,
  ⟨3288930,3590793⟩,
  ⟨3288875,3590744⟩,
  ⟨3288820,3590695⟩,
  ⟨3288765,3590645⟩,
  ⟨3288710,3590596⟩,
  ⟨3288655,3590546⟩,
  ⟨3288600,3590497⟩,
  ⟨3288545,3590447⟩,
  ⟨3288490,3590398⟩,
  ⟨3288435,3590349⟩,
  ⟨3288380,3590299⟩,
  ⟨3288325,3590250⟩,
  ⟨3288270,3590200⟩,
  ⟨3288215,3590151⟩,
  ⟨3288160,3590102⟩,
  ⟨3288105,3590052⟩,
  ⟨3288050,3590003⟩,
  ⟨3287995,3589954⟩
]

theorem screenA121100Block10528_10560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10528 screenA121100Boundary10560 screenA121100Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10528 screenA121100Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10560_10592 : List CellEndpoint := [
  ⟨3287940,3589904⟩,
  ⟨3287885,3589855⟩,
  ⟨3287830,3589805⟩,
  ⟨3287775,3589756⟩,
  ⟨3287720,3589707⟩,
  ⟨3287665,3589657⟩,
  ⟨3287611,3589608⟩,
  ⟨3287556,3589559⟩,
  ⟨3287501,3589509⟩,
  ⟨3287446,3589460⟩,
  ⟨3287391,3589411⟩,
  ⟨3287336,3589361⟩,
  ⟨3287281,3589312⟩,
  ⟨3287226,3589263⟩,
  ⟨3287171,3589213⟩,
  ⟨3287116,3589164⟩,
  ⟨3287061,3589115⟩,
  ⟨3287006,3589065⟩,
  ⟨3286951,3589016⟩,
  ⟨3286897,3588967⟩,
  ⟨3286842,3588918⟩,
  ⟨3286787,3588868⟩,
  ⟨3286732,3588819⟩,
  ⟨3286677,3588770⟩,
  ⟨3286622,3588720⟩,
  ⟨3286567,3588671⟩,
  ⟨3286512,3588622⟩,
  ⟨3286458,3588573⟩,
  ⟨3286403,3588523⟩,
  ⟨3286348,3588474⟩,
  ⟨3286293,3588425⟩,
  ⟨3286238,3588376⟩
]

theorem screenA121100Block10560_10592 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10560 screenA121100Boundary10592 screenA121100Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10560 screenA121100Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10592_10624 : List CellEndpoint := [
  ⟨3286183,3588326⟩,
  ⟨3286128,3588277⟩,
  ⟨3286074,3588228⟩,
  ⟨3286019,3588179⟩,
  ⟨3285964,3588129⟩,
  ⟨3285909,3588080⟩,
  ⟨3285854,3588031⟩,
  ⟨3285799,3587982⟩,
  ⟨3285745,3587933⟩,
  ⟨3285690,3587883⟩,
  ⟨3285635,3587834⟩,
  ⟨3285580,3587785⟩,
  ⟨3285525,3587736⟩,
  ⟨3285471,3587687⟩,
  ⟨3285416,3587637⟩,
  ⟨3285361,3587588⟩,
  ⟨3285306,3587539⟩,
  ⟨3285252,3587490⟩,
  ⟨3285197,3587441⟩,
  ⟨3285142,3587392⟩,
  ⟨3285087,3587342⟩,
  ⟨3285032,3587293⟩,
  ⟨3284978,3587244⟩,
  ⟨3284923,3587195⟩,
  ⟨3284868,3587146⟩,
  ⟨3284813,3587097⟩,
  ⟨3284759,3587048⟩,
  ⟨3284704,3586998⟩,
  ⟨3284649,3586949⟩,
  ⟨3284594,3586900⟩,
  ⟨3284540,3586851⟩,
  ⟨3284485,3586802⟩
]

theorem screenA121100Block10592_10624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10592 screenA121100Boundary10624 screenA121100Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10592 screenA121100Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10624_10656 : List CellEndpoint := [
  ⟨3284430,3586753⟩,
  ⟨3284376,3586704⟩,
  ⟨3284321,3586655⟩,
  ⟨3284266,3586605⟩,
  ⟨3284211,3586556⟩,
  ⟨3284157,3586507⟩,
  ⟨3284102,3586458⟩,
  ⟨3284047,3586409⟩,
  ⟨3283993,3586360⟩,
  ⟨3283938,3586311⟩,
  ⟨3283883,3586262⟩,
  ⟨3283829,3586213⟩,
  ⟨3283774,3586164⟩,
  ⟨3283719,3586115⟩,
  ⟨3283665,3586066⟩,
  ⟨3283610,3586017⟩,
  ⟨3283555,3585968⟩,
  ⟨3283501,3585919⟩,
  ⟨3283446,3585869⟩,
  ⟨3283391,3585820⟩,
  ⟨3283337,3585771⟩,
  ⟨3283282,3585722⟩,
  ⟨3283228,3585673⟩,
  ⟨3283173,3585624⟩,
  ⟨3283118,3585575⟩,
  ⟨3283064,3585526⟩,
  ⟨3283009,3585477⟩,
  ⟨3282954,3585428⟩,
  ⟨3282900,3585379⟩,
  ⟨3282845,3585330⟩,
  ⟨3282791,3585281⟩,
  ⟨3282736,3585232⟩
]

theorem screenA121100Block10624_10656 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10624 screenA121100Boundary10656 screenA121100Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10624 screenA121100Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10656_10688 : List CellEndpoint := [
  ⟨3282681,3585183⟩,
  ⟨3282627,3585134⟩,
  ⟨3282572,3585085⟩,
  ⟨3282518,3585036⟩,
  ⟨3282463,3584987⟩,
  ⟨3282409,3584938⟩,
  ⟨3282354,3584890⟩,
  ⟨3282299,3584841⟩,
  ⟨3282245,3584792⟩,
  ⟨3282190,3584743⟩,
  ⟨3282136,3584694⟩,
  ⟨3282081,3584645⟩,
  ⟨3282027,3584596⟩,
  ⟨3281972,3584547⟩,
  ⟨3281918,3584498⟩,
  ⟨3281863,3584449⟩,
  ⟨3281809,3584400⟩,
  ⟨3281754,3584351⟩,
  ⟨3281700,3584302⟩,
  ⟨3281645,3584253⟩,
  ⟨3281591,3584205⟩,
  ⟨3281536,3584156⟩,
  ⟨3281481,3584107⟩,
  ⟨3281427,3584058⟩,
  ⟨3281372,3584009⟩,
  ⟨3281318,3583960⟩,
  ⟨3281263,3583911⟩,
  ⟨3281209,3583862⟩,
  ⟨3281155,3583813⟩,
  ⟨3281100,3583765⟩,
  ⟨3281046,3583716⟩,
  ⟨3280991,3583667⟩
]

theorem screenA121100Block10656_10688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10656 screenA121100Boundary10688 screenA121100Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10656 screenA121100Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10688_10720 : List CellEndpoint := [
  ⟨3280937,3583618⟩,
  ⟨3280882,3583569⟩,
  ⟨3280828,3583520⟩,
  ⟨3280773,3583471⟩,
  ⟨3280719,3583423⟩,
  ⟨3280664,3583374⟩,
  ⟨3280610,3583325⟩,
  ⟨3280555,3583276⟩,
  ⟨3280501,3583227⟩,
  ⟨3280447,3583178⟩,
  ⟨3280392,3583130⟩,
  ⟨3280338,3583081⟩,
  ⟨3280283,3583032⟩,
  ⟨3280229,3582983⟩,
  ⟨3280174,3582934⟩,
  ⟨3280120,3582886⟩,
  ⟨3280066,3582837⟩,
  ⟨3280011,3582788⟩,
  ⟨3279957,3582739⟩,
  ⟨3279902,3582690⟩,
  ⟨3279848,3582642⟩,
  ⟨3279794,3582593⟩,
  ⟨3279739,3582544⟩,
  ⟨3279685,3582495⟩,
  ⟨3279630,3582447⟩,
  ⟨3279576,3582398⟩,
  ⟨3279522,3582349⟩,
  ⟨3279467,3582300⟩,
  ⟨3279413,3582252⟩,
  ⟨3279359,3582203⟩,
  ⟨3279304,3582154⟩,
  ⟨3279250,3582105⟩
]

theorem screenA121100Block10688_10720 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10688 screenA121100Boundary10720 screenA121100Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10688 screenA121100Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10720_10752 : List CellEndpoint := [
  ⟨3279196,3582057⟩,
  ⟨3279141,3582008⟩,
  ⟨3279087,3581959⟩,
  ⟨3279033,3581911⟩,
  ⟨3278978,3581862⟩,
  ⟨3278924,3581813⟩,
  ⟨3278870,3581764⟩,
  ⟨3278815,3581716⟩,
  ⟨3278761,3581667⟩,
  ⟨3278707,3581618⟩,
  ⟨3278652,3581570⟩,
  ⟨3278598,3581521⟩,
  ⟨3278544,3581472⟩,
  ⟨3278489,3581424⟩,
  ⟨3278435,3581375⟩,
  ⟨3278381,3581326⟩,
  ⟨3278327,3581278⟩,
  ⟨3278272,3581229⟩,
  ⟨3278218,3581180⟩,
  ⟨3278164,3581132⟩,
  ⟨3278109,3581083⟩,
  ⟨3278055,3581034⟩,
  ⟨3278001,3580986⟩,
  ⟨3277947,3580937⟩,
  ⟨3277892,3580888⟩,
  ⟨3277838,3580840⟩,
  ⟨3277784,3580791⟩,
  ⟨3277730,3580743⟩,
  ⟨3277675,3580694⟩,
  ⟨3277621,3580645⟩,
  ⟨3277567,3580597⟩,
  ⟨3277513,3580548⟩
]

theorem screenA121100Block10720_10752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10720 screenA121100Boundary10752 screenA121100Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 10720 screenA121100Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows10240_10304 : List CellEndpoint := screenA121100Rows10240_10272++screenA121100Rows10272_10304
theorem screenA121100Block10240_10304 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary10304 screenA121100Rows10240_10304 :=
  screenA121100Block10240_10272.append screenA121100Block10272_10304

def screenA121100Rows10304_10368 : List CellEndpoint := screenA121100Rows10304_10336++screenA121100Rows10336_10368
theorem screenA121100Block10304_10368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10304 screenA121100Boundary10368 screenA121100Rows10304_10368 :=
  screenA121100Block10304_10336.append screenA121100Block10336_10368

def screenA121100Rows10240_10368 : List CellEndpoint := screenA121100Rows10240_10304++screenA121100Rows10304_10368
theorem screenA121100Block10240_10368 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary10368 screenA121100Rows10240_10368 :=
  screenA121100Block10240_10304.append screenA121100Block10304_10368

def screenA121100Rows10368_10432 : List CellEndpoint := screenA121100Rows10368_10400++screenA121100Rows10400_10432
theorem screenA121100Block10368_10432 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10368 screenA121100Boundary10432 screenA121100Rows10368_10432 :=
  screenA121100Block10368_10400.append screenA121100Block10400_10432

def screenA121100Rows10432_10496 : List CellEndpoint := screenA121100Rows10432_10464++screenA121100Rows10464_10496
theorem screenA121100Block10432_10496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10432 screenA121100Boundary10496 screenA121100Rows10432_10496 :=
  screenA121100Block10432_10464.append screenA121100Block10464_10496

def screenA121100Rows10368_10496 : List CellEndpoint := screenA121100Rows10368_10432++screenA121100Rows10432_10496
theorem screenA121100Block10368_10496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10368 screenA121100Boundary10496 screenA121100Rows10368_10496 :=
  screenA121100Block10368_10432.append screenA121100Block10432_10496

def screenA121100Rows10240_10496 : List CellEndpoint := screenA121100Rows10240_10368++screenA121100Rows10368_10496
theorem screenA121100Block10240_10496 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary10496 screenA121100Rows10240_10496 :=
  screenA121100Block10240_10368.append screenA121100Block10368_10496

def screenA121100Rows10496_10560 : List CellEndpoint := screenA121100Rows10496_10528++screenA121100Rows10528_10560
theorem screenA121100Block10496_10560 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10496 screenA121100Boundary10560 screenA121100Rows10496_10560 :=
  screenA121100Block10496_10528.append screenA121100Block10528_10560

def screenA121100Rows10560_10624 : List CellEndpoint := screenA121100Rows10560_10592++screenA121100Rows10592_10624
theorem screenA121100Block10560_10624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10560 screenA121100Boundary10624 screenA121100Rows10560_10624 :=
  screenA121100Block10560_10592.append screenA121100Block10592_10624

def screenA121100Rows10496_10624 : List CellEndpoint := screenA121100Rows10496_10560++screenA121100Rows10560_10624
theorem screenA121100Block10496_10624 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10496 screenA121100Boundary10624 screenA121100Rows10496_10624 :=
  screenA121100Block10496_10560.append screenA121100Block10560_10624

def screenA121100Rows10624_10688 : List CellEndpoint := screenA121100Rows10624_10656++screenA121100Rows10656_10688
theorem screenA121100Block10624_10688 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10624 screenA121100Boundary10688 screenA121100Rows10624_10688 :=
  screenA121100Block10624_10656.append screenA121100Block10656_10688

def screenA121100Rows10688_10752 : List CellEndpoint := screenA121100Rows10688_10720++screenA121100Rows10720_10752
theorem screenA121100Block10688_10752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10688 screenA121100Boundary10752 screenA121100Rows10688_10752 :=
  screenA121100Block10688_10720.append screenA121100Block10720_10752

def screenA121100Rows10624_10752 : List CellEndpoint := screenA121100Rows10624_10688++screenA121100Rows10688_10752
theorem screenA121100Block10624_10752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10624 screenA121100Boundary10752 screenA121100Rows10624_10752 :=
  screenA121100Block10624_10688.append screenA121100Block10688_10752

def screenA121100Rows10496_10752 : List CellEndpoint := screenA121100Rows10496_10624++screenA121100Rows10624_10752
theorem screenA121100Block10496_10752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10496 screenA121100Boundary10752 screenA121100Rows10496_10752 :=
  screenA121100Block10496_10624.append screenA121100Block10624_10752

def screenA121100Rows10240_10752 : List CellEndpoint := screenA121100Rows10240_10496++screenA121100Rows10496_10752
theorem screenA121100Block10240_10752 : GridCertificateBlock screenA121100Parameters screenA121100Boundary10240 screenA121100Boundary10752 screenA121100Rows10240_10752 :=
  screenA121100Block10240_10496.append screenA121100Block10496_10752

end V8.RealModel.ScreenGrid
