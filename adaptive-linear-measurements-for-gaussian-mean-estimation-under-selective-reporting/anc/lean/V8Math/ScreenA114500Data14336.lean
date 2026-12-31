import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows14336_14368 : List CellEndpoint := [
  ⟨3085077,3408712⟩,
  ⟨3085033,3408674⟩,
  ⟨3084989,3408636⟩,
  ⟨3084946,3408598⟩,
  ⟨3084902,3408560⟩,
  ⟨3084858,3408522⟩,
  ⟨3084814,3408484⟩,
  ⟨3084770,3408446⟩,
  ⟨3084726,3408408⟩,
  ⟨3084683,3408370⟩,
  ⟨3084639,3408332⟩,
  ⟨3084595,3408294⟩,
  ⟨3084551,3408256⟩,
  ⟨3084507,3408218⟩,
  ⟨3084463,3408180⟩,
  ⟨3084420,3408141⟩,
  ⟨3084376,3408103⟩,
  ⟨3084332,3408065⟩,
  ⟨3084288,3408027⟩,
  ⟨3084244,3407989⟩,
  ⟨3084200,3407951⟩,
  ⟨3084157,3407913⟩,
  ⟨3084113,3407875⟩,
  ⟨3084069,3407837⟩,
  ⟨3084025,3407799⟩,
  ⟨3083981,3407761⟩,
  ⟨3083938,3407723⟩,
  ⟨3083894,3407685⟩,
  ⟨3083850,3407647⟩,
  ⟨3083806,3407609⟩,
  ⟨3083763,3407571⟩,
  ⟨3083719,3407533⟩
]

theorem screenA114500Block14336_14368 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary14368 screenA114500Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14336 screenA114500Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14368_14400 : List CellEndpoint := [
  ⟨3083675,3407495⟩,
  ⟨3083631,3407457⟩,
  ⟨3083587,3407419⟩,
  ⟨3083544,3407381⟩,
  ⟨3083500,3407343⟩,
  ⟨3083456,3407305⟩,
  ⟨3083412,3407267⟩,
  ⟨3083368,3407229⟩,
  ⟨3083325,3407192⟩,
  ⟨3083281,3407154⟩,
  ⟨3083237,3407116⟩,
  ⟨3083193,3407078⟩,
  ⟨3083150,3407040⟩,
  ⟨3083106,3407002⟩,
  ⟨3083062,3406964⟩,
  ⟨3083018,3406926⟩,
  ⟨3082975,3406888⟩,
  ⟨3082931,3406850⟩,
  ⟨3082887,3406812⟩,
  ⟨3082843,3406774⟩,
  ⟨3082800,3406736⟩,
  ⟨3082756,3406698⟩,
  ⟨3082712,3406660⟩,
  ⟨3082668,3406622⟩,
  ⟨3082625,3406584⟩,
  ⟨3082581,3406546⟩,
  ⟨3082537,3406508⟩,
  ⟨3082493,3406470⟩,
  ⟨3082450,3406433⟩,
  ⟨3082406,3406395⟩,
  ⟨3082362,3406357⟩,
  ⟨3082319,3406319⟩
]

theorem screenA114500Block14368_14400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14368 screenA114500Boundary14400 screenA114500Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14368 screenA114500Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14400_14432 : List CellEndpoint := [
  ⟨3082275,3406281⟩,
  ⟨3082231,3406243⟩,
  ⟨3082187,3406205⟩,
  ⟨3082144,3406167⟩,
  ⟨3082100,3406129⟩,
  ⟨3082056,3406091⟩,
  ⟨3082013,3406053⟩,
  ⟨3081969,3406016⟩,
  ⟨3081925,3405978⟩,
  ⟨3081882,3405940⟩,
  ⟨3081838,3405902⟩,
  ⟨3081794,3405864⟩,
  ⟨3081750,3405826⟩,
  ⟨3081707,3405788⟩,
  ⟨3081663,3405750⟩,
  ⟨3081619,3405712⟩,
  ⟨3081576,3405675⟩,
  ⟨3081532,3405637⟩,
  ⟨3081488,3405599⟩,
  ⟨3081445,3405561⟩,
  ⟨3081401,3405523⟩,
  ⟨3081357,3405485⟩,
  ⟨3081314,3405447⟩,
  ⟨3081270,3405409⟩,
  ⟨3081226,3405372⟩,
  ⟨3081183,3405334⟩,
  ⟨3081139,3405296⟩,
  ⟨3081095,3405258⟩,
  ⟨3081052,3405220⟩,
  ⟨3081008,3405182⟩,
  ⟨3080964,3405144⟩,
  ⟨3080921,3405107⟩
]

theorem screenA114500Block14400_14432 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14400 screenA114500Boundary14432 screenA114500Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14400 screenA114500Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14432_14464 : List CellEndpoint := [
  ⟨3080877,3405069⟩,
  ⟨3080833,3405031⟩,
  ⟨3080790,3404993⟩,
  ⟨3080746,3404955⟩,
  ⟨3080703,3404917⟩,
  ⟨3080659,3404880⟩,
  ⟨3080615,3404842⟩,
  ⟨3080572,3404804⟩,
  ⟨3080528,3404766⟩,
  ⟨3080484,3404728⟩,
  ⟨3080441,3404690⟩,
  ⟨3080397,3404653⟩,
  ⟨3080354,3404615⟩,
  ⟨3080310,3404577⟩,
  ⟨3080266,3404539⟩,
  ⟨3080223,3404501⟩,
  ⟨3080179,3404464⟩,
  ⟨3080135,3404426⟩,
  ⟨3080092,3404388⟩,
  ⟨3080048,3404350⟩,
  ⟨3080005,3404312⟩,
  ⟨3079961,3404275⟩,
  ⟨3079917,3404237⟩,
  ⟨3079874,3404199⟩,
  ⟨3079830,3404161⟩,
  ⟨3079787,3404123⟩,
  ⟨3079743,3404086⟩,
  ⟨3079699,3404048⟩,
  ⟨3079656,3404010⟩,
  ⟨3079612,3403972⟩,
  ⟨3079569,3403934⟩,
  ⟨3079525,3403897⟩
]

theorem screenA114500Block14432_14464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14432 screenA114500Boundary14464 screenA114500Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14432 screenA114500Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14464_14496 : List CellEndpoint := [
  ⟨3079481,3403859⟩,
  ⟨3079438,3403821⟩,
  ⟨3079394,3403783⟩,
  ⟨3079351,3403746⟩,
  ⟨3079307,3403708⟩,
  ⟨3079264,3403670⟩,
  ⟨3079220,3403632⟩,
  ⟨3079176,3403595⟩,
  ⟨3079133,3403557⟩,
  ⟨3079089,3403519⟩,
  ⟨3079046,3403481⟩,
  ⟨3079002,3403444⟩,
  ⟨3078959,3403406⟩,
  ⟨3078915,3403368⟩,
  ⟨3078872,3403330⟩,
  ⟨3078828,3403293⟩,
  ⟨3078784,3403255⟩,
  ⟨3078741,3403217⟩,
  ⟨3078697,3403179⟩,
  ⟨3078654,3403142⟩,
  ⟨3078610,3403104⟩,
  ⟨3078567,3403066⟩,
  ⟨3078523,3403028⟩,
  ⟨3078480,3402991⟩,
  ⟨3078436,3402953⟩,
  ⟨3078393,3402915⟩,
  ⟨3078349,3402878⟩,
  ⟨3078306,3402840⟩,
  ⟨3078262,3402802⟩,
  ⟨3078219,3402764⟩,
  ⟨3078175,3402727⟩,
  ⟨3078132,3402689⟩
]

theorem screenA114500Block14464_14496 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14464 screenA114500Boundary14496 screenA114500Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14464 screenA114500Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14496_14528 : List CellEndpoint := [
  ⟨3078088,3402651⟩,
  ⟨3078045,3402614⟩,
  ⟨3078001,3402576⟩,
  ⟨3077958,3402538⟩,
  ⟨3077914,3402501⟩,
  ⟨3077871,3402463⟩,
  ⟨3077827,3402425⟩,
  ⟨3077784,3402388⟩,
  ⟨3077740,3402350⟩,
  ⟨3077697,3402312⟩,
  ⟨3077653,3402275⟩,
  ⟨3077610,3402237⟩,
  ⟨3077566,3402199⟩,
  ⟨3077523,3402161⟩,
  ⟨3077479,3402124⟩,
  ⟨3077436,3402086⟩,
  ⟨3077392,3402048⟩,
  ⟨3077349,3402011⟩,
  ⟨3077305,3401973⟩,
  ⟨3077262,3401935⟩,
  ⟨3077218,3401898⟩,
  ⟨3077175,3401860⟩,
  ⟨3077131,3401823⟩,
  ⟨3077088,3401785⟩,
  ⟨3077044,3401747⟩,
  ⟨3077001,3401710⟩,
  ⟨3076958,3401672⟩,
  ⟨3076914,3401634⟩,
  ⟨3076871,3401597⟩,
  ⟨3076827,3401559⟩,
  ⟨3076784,3401521⟩,
  ⟨3076740,3401484⟩
]

theorem screenA114500Block14496_14528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14496 screenA114500Boundary14528 screenA114500Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14496 screenA114500Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14528_14560 : List CellEndpoint := [
  ⟨3076697,3401446⟩,
  ⟨3076653,3401409⟩,
  ⟨3076610,3401371⟩,
  ⟨3076566,3401333⟩,
  ⟨3076523,3401296⟩,
  ⟨3076480,3401258⟩,
  ⟨3076436,3401220⟩,
  ⟨3076393,3401183⟩,
  ⟨3076349,3401145⟩,
  ⟨3076306,3401108⟩,
  ⟨3076262,3401070⟩,
  ⟨3076219,3401032⟩,
  ⟨3076176,3400995⟩,
  ⟨3076132,3400957⟩,
  ⟨3076089,3400920⟩,
  ⟨3076045,3400882⟩,
  ⟨3076002,3400844⟩,
  ⟨3075959,3400807⟩,
  ⟨3075915,3400769⟩,
  ⟨3075872,3400732⟩,
  ⟨3075828,3400694⟩,
  ⟨3075785,3400656⟩,
  ⟨3075742,3400619⟩,
  ⟨3075698,3400581⟩,
  ⟨3075655,3400544⟩,
  ⟨3075611,3400506⟩,
  ⟨3075568,3400469⟩,
  ⟨3075525,3400431⟩,
  ⟨3075481,3400393⟩,
  ⟨3075438,3400356⟩,
  ⟨3075395,3400318⟩,
  ⟨3075351,3400281⟩
]

theorem screenA114500Block14528_14560 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14528 screenA114500Boundary14560 screenA114500Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14528 screenA114500Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14560_14592 : List CellEndpoint := [
  ⟨3075308,3400243⟩,
  ⟨3075264,3400206⟩,
  ⟨3075221,3400168⟩,
  ⟨3075178,3400131⟩,
  ⟨3075134,3400093⟩,
  ⟨3075091,3400055⟩,
  ⟨3075048,3400018⟩,
  ⟨3075004,3399980⟩,
  ⟨3074961,3399943⟩,
  ⟨3074917,3399905⟩,
  ⟨3074874,3399868⟩,
  ⟨3074831,3399830⟩,
  ⟨3074787,3399793⟩,
  ⟨3074744,3399755⟩,
  ⟨3074701,3399718⟩,
  ⟨3074657,3399680⟩,
  ⟨3074614,3399643⟩,
  ⟨3074571,3399605⟩,
  ⟨3074527,3399568⟩,
  ⟨3074484,3399530⟩,
  ⟨3074441,3399492⟩,
  ⟨3074397,3399455⟩,
  ⟨3074354,3399417⟩,
  ⟨3074311,3399380⟩,
  ⟨3074267,3399342⟩,
  ⟨3074224,3399305⟩,
  ⟨3074181,3399267⟩,
  ⟨3074138,3399230⟩,
  ⟨3074094,3399192⟩,
  ⟨3074051,3399155⟩,
  ⟨3074008,3399117⟩,
  ⟨3073964,3399080⟩
]

theorem screenA114500Block14560_14592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14560 screenA114500Boundary14592 screenA114500Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14560 screenA114500Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14592_14624 : List CellEndpoint := [
  ⟨3073921,3399042⟩,
  ⟨3073878,3399005⟩,
  ⟨3073834,3398968⟩,
  ⟨3073791,3398930⟩,
  ⟨3073748,3398893⟩,
  ⟨3073705,3398855⟩,
  ⟨3073661,3398818⟩,
  ⟨3073618,3398780⟩,
  ⟨3073575,3398743⟩,
  ⟨3073531,3398705⟩,
  ⟨3073488,3398668⟩,
  ⟨3073445,3398630⟩,
  ⟨3073402,3398593⟩,
  ⟨3073358,3398555⟩,
  ⟨3073315,3398518⟩,
  ⟨3073272,3398480⟩,
  ⟨3073228,3398443⟩,
  ⟨3073185,3398406⟩,
  ⟨3073142,3398368⟩,
  ⟨3073099,3398331⟩,
  ⟨3073055,3398293⟩,
  ⟨3073012,3398256⟩,
  ⟨3072969,3398218⟩,
  ⟨3072926,3398181⟩,
  ⟨3072882,3398143⟩,
  ⟨3072839,3398106⟩,
  ⟨3072796,3398069⟩,
  ⟨3072753,3398031⟩,
  ⟨3072709,3397994⟩,
  ⟨3072666,3397956⟩,
  ⟨3072623,3397919⟩,
  ⟨3072580,3397881⟩
]

theorem screenA114500Block14592_14624 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14592 screenA114500Boundary14624 screenA114500Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14592 screenA114500Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14624_14656 : List CellEndpoint := [
  ⟨3072536,3397844⟩,
  ⟨3072493,3397807⟩,
  ⟨3072450,3397769⟩,
  ⟨3072407,3397732⟩,
  ⟨3072363,3397694⟩,
  ⟨3072320,3397657⟩,
  ⟨3072277,3397620⟩,
  ⟨3072234,3397582⟩,
  ⟨3072190,3397545⟩,
  ⟨3072147,3397507⟩,
  ⟨3072104,3397470⟩,
  ⟨3072061,3397433⟩,
  ⟨3072018,3397395⟩,
  ⟨3071974,3397358⟩,
  ⟨3071931,3397320⟩,
  ⟨3071888,3397283⟩,
  ⟨3071845,3397246⟩,
  ⟨3071802,3397208⟩,
  ⟨3071758,3397171⟩,
  ⟨3071715,3397134⟩,
  ⟨3071672,3397096⟩,
  ⟨3071629,3397059⟩,
  ⟨3071586,3397021⟩,
  ⟨3071542,3396984⟩,
  ⟨3071499,3396947⟩,
  ⟨3071456,3396909⟩,
  ⟨3071413,3396872⟩,
  ⟨3071370,3396835⟩,
  ⟨3071326,3396797⟩,
  ⟨3071283,3396760⟩,
  ⟨3071240,3396723⟩,
  ⟨3071197,3396685⟩
]

theorem screenA114500Block14624_14656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14624 screenA114500Boundary14656 screenA114500Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14624 screenA114500Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14656_14688 : List CellEndpoint := [
  ⟨3071154,3396648⟩,
  ⟨3071110,3396611⟩,
  ⟨3071067,3396573⟩,
  ⟨3071024,3396536⟩,
  ⟨3070981,3396499⟩,
  ⟨3070938,3396461⟩,
  ⟨3070895,3396424⟩,
  ⟨3070851,3396387⟩,
  ⟨3070808,3396349⟩,
  ⟨3070765,3396312⟩,
  ⟨3070722,3396275⟩,
  ⟨3070679,3396237⟩,
  ⟨3070636,3396200⟩,
  ⟨3070593,3396163⟩,
  ⟨3070549,3396125⟩,
  ⟨3070506,3396088⟩,
  ⟨3070463,3396051⟩,
  ⟨3070420,3396013⟩,
  ⟨3070377,3395976⟩,
  ⟨3070334,3395939⟩,
  ⟨3070291,3395901⟩,
  ⟨3070247,3395864⟩,
  ⟨3070204,3395827⟩,
  ⟨3070161,3395789⟩,
  ⟨3070118,3395752⟩,
  ⟨3070075,3395715⟩,
  ⟨3070032,3395678⟩,
  ⟨3069989,3395640⟩,
  ⟨3069946,3395603⟩,
  ⟨3069903,3395566⟩,
  ⟨3069859,3395528⟩,
  ⟨3069816,3395491⟩
]

theorem screenA114500Block14656_14688 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14656 screenA114500Boundary14688 screenA114500Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14656 screenA114500Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14688_14720 : List CellEndpoint := [
  ⟨3069773,3395454⟩,
  ⟨3069730,3395417⟩,
  ⟨3069687,3395379⟩,
  ⟨3069644,3395342⟩,
  ⟨3069601,3395305⟩,
  ⟨3069558,3395268⟩,
  ⟨3069515,3395230⟩,
  ⟨3069472,3395193⟩,
  ⟨3069428,3395156⟩,
  ⟨3069385,3395119⟩,
  ⟨3069342,3395081⟩,
  ⟨3069299,3395044⟩,
  ⟨3069256,3395007⟩,
  ⟨3069213,3394970⟩,
  ⟨3069170,3394932⟩,
  ⟨3069127,3394895⟩,
  ⟨3069084,3394858⟩,
  ⟨3069041,3394821⟩,
  ⟨3068998,3394783⟩,
  ⟨3068955,3394746⟩,
  ⟨3068912,3394709⟩,
  ⟨3068869,3394672⟩,
  ⟨3068825,3394634⟩,
  ⟨3068782,3394597⟩,
  ⟨3068739,3394560⟩,
  ⟨3068696,3394523⟩,
  ⟨3068653,3394485⟩,
  ⟨3068610,3394448⟩,
  ⟨3068567,3394411⟩,
  ⟨3068524,3394374⟩,
  ⟨3068481,3394337⟩,
  ⟨3068438,3394299⟩
]

theorem screenA114500Block14688_14720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14688 screenA114500Boundary14720 screenA114500Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14688 screenA114500Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14720_14752 : List CellEndpoint := [
  ⟨3068395,3394262⟩,
  ⟨3068352,3394225⟩,
  ⟨3068309,3394188⟩,
  ⟨3068266,3394151⟩,
  ⟨3068223,3394113⟩,
  ⟨3068180,3394076⟩,
  ⟨3068137,3394039⟩,
  ⟨3068094,3394002⟩,
  ⟨3068051,3393965⟩,
  ⟨3068008,3393927⟩,
  ⟨3067965,3393890⟩,
  ⟨3067922,3393853⟩,
  ⟨3067879,3393816⟩,
  ⟨3067836,3393779⟩,
  ⟨3067793,3393742⟩,
  ⟨3067750,3393704⟩,
  ⟨3067707,3393667⟩,
  ⟨3067664,3393630⟩,
  ⟨3067621,3393593⟩,
  ⟨3067578,3393556⟩,
  ⟨3067535,3393519⟩,
  ⟨3067492,3393481⟩,
  ⟨3067449,3393444⟩,
  ⟨3067406,3393407⟩,
  ⟨3067363,3393370⟩,
  ⟨3067320,3393333⟩,
  ⟨3067277,3393296⟩,
  ⟨3067234,3393258⟩,
  ⟨3067191,3393221⟩,
  ⟨3067148,3393184⟩,
  ⟨3067105,3393147⟩,
  ⟨3067062,3393110⟩
]

theorem screenA114500Block14720_14752 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14720 screenA114500Boundary14752 screenA114500Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14720 screenA114500Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14752_14784 : List CellEndpoint := [
  ⟨3067019,3393073⟩,
  ⟨3066976,3393036⟩,
  ⟨3066933,3392998⟩,
  ⟨3066890,3392961⟩,
  ⟨3066847,3392924⟩,
  ⟨3066804,3392887⟩,
  ⟨3066761,3392850⟩,
  ⟨3066718,3392813⟩,
  ⟨3066675,3392776⟩,
  ⟨3066632,3392739⟩,
  ⟨3066589,3392701⟩,
  ⟨3066546,3392664⟩,
  ⟨3066503,3392627⟩,
  ⟨3066460,3392590⟩,
  ⟨3066418,3392553⟩,
  ⟨3066375,3392516⟩,
  ⟨3066332,3392479⟩,
  ⟨3066289,3392442⟩,
  ⟨3066246,3392405⟩,
  ⟨3066203,3392368⟩,
  ⟨3066160,3392330⟩,
  ⟨3066117,3392293⟩,
  ⟨3066074,3392256⟩,
  ⟨3066031,3392219⟩,
  ⟨3065988,3392182⟩,
  ⟨3065945,3392145⟩,
  ⟨3065902,3392108⟩,
  ⟨3065859,3392071⟩,
  ⟨3065817,3392034⟩,
  ⟨3065774,3391997⟩,
  ⟨3065731,3391960⟩,
  ⟨3065688,3391923⟩
]

theorem screenA114500Block14752_14784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14752 screenA114500Boundary14784 screenA114500Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14752 screenA114500Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14784_14816 : List CellEndpoint := [
  ⟨3065645,3391885⟩,
  ⟨3065602,3391848⟩,
  ⟨3065559,3391811⟩,
  ⟨3065516,3391774⟩,
  ⟨3065473,3391737⟩,
  ⟨3065430,3391700⟩,
  ⟨3065387,3391663⟩,
  ⟨3065345,3391626⟩,
  ⟨3065302,3391589⟩,
  ⟨3065259,3391552⟩,
  ⟨3065216,3391515⟩,
  ⟨3065173,3391478⟩,
  ⟨3065130,3391441⟩,
  ⟨3065087,3391404⟩,
  ⟨3065044,3391367⟩,
  ⟨3065001,3391330⟩,
  ⟨3064959,3391293⟩,
  ⟨3064916,3391256⟩,
  ⟨3064873,3391219⟩,
  ⟨3064830,3391182⟩,
  ⟨3064787,3391145⟩,
  ⟨3064744,3391108⟩,
  ⟨3064701,3391070⟩,
  ⟨3064659,3391033⟩,
  ⟨3064616,3390996⟩,
  ⟨3064573,3390959⟩,
  ⟨3064530,3390922⟩,
  ⟨3064487,3390885⟩,
  ⟨3064444,3390848⟩,
  ⟨3064401,3390811⟩,
  ⟨3064359,3390774⟩,
  ⟨3064316,3390737⟩
]

theorem screenA114500Block14784_14816 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14784 screenA114500Boundary14816 screenA114500Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14784 screenA114500Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14816_14848 : List CellEndpoint := [
  ⟨3064273,3390700⟩,
  ⟨3064230,3390663⟩,
  ⟨3064187,3390626⟩,
  ⟨3064144,3390589⟩,
  ⟨3064102,3390552⟩,
  ⟨3064059,3390515⟩,
  ⟨3064016,3390478⟩,
  ⟨3063973,3390441⟩,
  ⟨3063930,3390404⟩,
  ⟨3063887,3390367⟩,
  ⟨3063845,3390331⟩,
  ⟨3063802,3390294⟩,
  ⟨3063759,3390257⟩,
  ⟨3063716,3390220⟩,
  ⟨3063673,3390183⟩,
  ⟨3063631,3390146⟩,
  ⟨3063588,3390109⟩,
  ⟨3063545,3390072⟩,
  ⟨3063502,3390035⟩,
  ⟨3063459,3389998⟩,
  ⟨3063417,3389961⟩,
  ⟨3063374,3389924⟩,
  ⟨3063331,3389887⟩,
  ⟨3063288,3389850⟩,
  ⟨3063245,3389813⟩,
  ⟨3063203,3389776⟩,
  ⟨3063160,3389739⟩,
  ⟨3063117,3389702⟩,
  ⟨3063074,3389665⟩,
  ⟨3063031,3389628⟩,
  ⟨3062989,3389591⟩,
  ⟨3062946,3389554⟩
]

theorem screenA114500Block14816_14848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14816 screenA114500Boundary14848 screenA114500Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 14816 screenA114500Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows14336_14400 : List CellEndpoint := screenA114500Rows14336_14368++screenA114500Rows14368_14400
theorem screenA114500Block14336_14400 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary14400 screenA114500Rows14336_14400 :=
  screenA114500Block14336_14368.append screenA114500Block14368_14400

def screenA114500Rows14400_14464 : List CellEndpoint := screenA114500Rows14400_14432++screenA114500Rows14432_14464
theorem screenA114500Block14400_14464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14400 screenA114500Boundary14464 screenA114500Rows14400_14464 :=
  screenA114500Block14400_14432.append screenA114500Block14432_14464

def screenA114500Rows14336_14464 : List CellEndpoint := screenA114500Rows14336_14400++screenA114500Rows14400_14464
theorem screenA114500Block14336_14464 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary14464 screenA114500Rows14336_14464 :=
  screenA114500Block14336_14400.append screenA114500Block14400_14464

def screenA114500Rows14464_14528 : List CellEndpoint := screenA114500Rows14464_14496++screenA114500Rows14496_14528
theorem screenA114500Block14464_14528 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14464 screenA114500Boundary14528 screenA114500Rows14464_14528 :=
  screenA114500Block14464_14496.append screenA114500Block14496_14528

def screenA114500Rows14528_14592 : List CellEndpoint := screenA114500Rows14528_14560++screenA114500Rows14560_14592
theorem screenA114500Block14528_14592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14528 screenA114500Boundary14592 screenA114500Rows14528_14592 :=
  screenA114500Block14528_14560.append screenA114500Block14560_14592

def screenA114500Rows14464_14592 : List CellEndpoint := screenA114500Rows14464_14528++screenA114500Rows14528_14592
theorem screenA114500Block14464_14592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14464 screenA114500Boundary14592 screenA114500Rows14464_14592 :=
  screenA114500Block14464_14528.append screenA114500Block14528_14592

def screenA114500Rows14336_14592 : List CellEndpoint := screenA114500Rows14336_14464++screenA114500Rows14464_14592
theorem screenA114500Block14336_14592 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary14592 screenA114500Rows14336_14592 :=
  screenA114500Block14336_14464.append screenA114500Block14464_14592

def screenA114500Rows14592_14656 : List CellEndpoint := screenA114500Rows14592_14624++screenA114500Rows14624_14656
theorem screenA114500Block14592_14656 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14592 screenA114500Boundary14656 screenA114500Rows14592_14656 :=
  screenA114500Block14592_14624.append screenA114500Block14624_14656

def screenA114500Rows14656_14720 : List CellEndpoint := screenA114500Rows14656_14688++screenA114500Rows14688_14720
theorem screenA114500Block14656_14720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14656 screenA114500Boundary14720 screenA114500Rows14656_14720 :=
  screenA114500Block14656_14688.append screenA114500Block14688_14720

def screenA114500Rows14592_14720 : List CellEndpoint := screenA114500Rows14592_14656++screenA114500Rows14656_14720
theorem screenA114500Block14592_14720 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14592 screenA114500Boundary14720 screenA114500Rows14592_14720 :=
  screenA114500Block14592_14656.append screenA114500Block14656_14720

def screenA114500Rows14720_14784 : List CellEndpoint := screenA114500Rows14720_14752++screenA114500Rows14752_14784
theorem screenA114500Block14720_14784 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14720 screenA114500Boundary14784 screenA114500Rows14720_14784 :=
  screenA114500Block14720_14752.append screenA114500Block14752_14784

def screenA114500Rows14784_14848 : List CellEndpoint := screenA114500Rows14784_14816++screenA114500Rows14816_14848
theorem screenA114500Block14784_14848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14784 screenA114500Boundary14848 screenA114500Rows14784_14848 :=
  screenA114500Block14784_14816.append screenA114500Block14816_14848

def screenA114500Rows14720_14848 : List CellEndpoint := screenA114500Rows14720_14784++screenA114500Rows14784_14848
theorem screenA114500Block14720_14848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14720 screenA114500Boundary14848 screenA114500Rows14720_14848 :=
  screenA114500Block14720_14784.append screenA114500Block14784_14848

def screenA114500Rows14592_14848 : List CellEndpoint := screenA114500Rows14592_14720++screenA114500Rows14720_14848
theorem screenA114500Block14592_14848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14592 screenA114500Boundary14848 screenA114500Rows14592_14848 :=
  screenA114500Block14592_14720.append screenA114500Block14720_14848

def screenA114500Rows14336_14848 : List CellEndpoint := screenA114500Rows14336_14592++screenA114500Rows14592_14848
theorem screenA114500Block14336_14848 : GridCertificateBlock screenA114500Parameters screenA114500Boundary14336 screenA114500Boundary14848 screenA114500Rows14336_14848 :=
  screenA114500Block14336_14592.append screenA114500Block14592_14848

end V8.RealModel.ScreenGrid
