import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows14336_14368 : List CellEndpoint := [
  ⟨3301691,3605390⟩,
  ⟨3301650,3605354⟩,
  ⟨3301609,3605318⟩,
  ⟨3301568,3605282⟩,
  ⟨3301527,3605246⟩,
  ⟨3301486,3605209⟩,
  ⟨3301445,3605173⟩,
  ⟨3301405,3605137⟩,
  ⟨3301364,3605101⟩,
  ⟨3301323,3605064⟩,
  ⟨3301282,3605028⟩,
  ⟨3301241,3604992⟩,
  ⟨3301200,3604956⟩,
  ⟨3301159,3604920⟩,
  ⟨3301119,3604883⟩,
  ⟨3301078,3604847⟩,
  ⟨3301037,3604811⟩,
  ⟨3300996,3604775⟩,
  ⟨3300955,3604739⟩,
  ⟨3300914,3604702⟩,
  ⟨3300874,3604666⟩,
  ⟨3300833,3604630⟩,
  ⟨3300792,3604594⟩,
  ⟨3300751,3604558⟩,
  ⟨3300710,3604522⟩,
  ⟨3300669,3604485⟩,
  ⟨3300629,3604449⟩,
  ⟨3300588,3604413⟩,
  ⟨3300547,3604377⟩,
  ⟨3300506,3604341⟩,
  ⟨3300465,3604305⟩,
  ⟨3300424,3604268⟩
]

theorem screenA230300Block14336_14368 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary14368 screenA230300Rows14336_14368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14336 screenA230300Rows14336_14368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14368_14400 : List CellEndpoint := [
  ⟨3300384,3604232⟩,
  ⟨3300343,3604196⟩,
  ⟨3300302,3604160⟩,
  ⟨3300261,3604124⟩,
  ⟨3300220,3604088⟩,
  ⟨3300180,3604051⟩,
  ⟨3300139,3604015⟩,
  ⟨3300098,3603979⟩,
  ⟨3300057,3603943⟩,
  ⟨3300016,3603907⟩,
  ⟨3299976,3603871⟩,
  ⟨3299935,3603835⟩,
  ⟨3299894,3603799⟩,
  ⟨3299853,3603762⟩,
  ⟨3299812,3603726⟩,
  ⟨3299772,3603690⟩,
  ⟨3299731,3603654⟩,
  ⟨3299690,3603618⟩,
  ⟨3299649,3603582⟩,
  ⟨3299609,3603546⟩,
  ⟨3299568,3603510⟩,
  ⟨3299527,3603473⟩,
  ⟨3299486,3603437⟩,
  ⟨3299445,3603401⟩,
  ⟨3299405,3603365⟩,
  ⟨3299364,3603329⟩,
  ⟨3299323,3603293⟩,
  ⟨3299282,3603257⟩,
  ⟨3299242,3603221⟩,
  ⟨3299201,3603185⟩,
  ⟨3299160,3603149⟩,
  ⟨3299119,3603112⟩
]

theorem screenA230300Block14368_14400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14368 screenA230300Boundary14400 screenA230300Rows14368_14400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14368 screenA230300Rows14368_14400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14400_14432 : List CellEndpoint := [
  ⟨3299079,3603076⟩,
  ⟨3299038,3603040⟩,
  ⟨3298997,3603004⟩,
  ⟨3298957,3602968⟩,
  ⟨3298916,3602932⟩,
  ⟨3298875,3602896⟩,
  ⟨3298834,3602860⟩,
  ⟨3298794,3602824⟩,
  ⟨3298753,3602788⟩,
  ⟨3298712,3602752⟩,
  ⟨3298671,3602716⟩,
  ⟨3298631,3602680⟩,
  ⟨3298590,3602643⟩,
  ⟨3298549,3602607⟩,
  ⟨3298509,3602571⟩,
  ⟨3298468,3602535⟩,
  ⟨3298427,3602499⟩,
  ⟨3298386,3602463⟩,
  ⟨3298346,3602427⟩,
  ⟨3298305,3602391⟩,
  ⟨3298264,3602355⟩,
  ⟨3298224,3602319⟩,
  ⟨3298183,3602283⟩,
  ⟨3298142,3602247⟩,
  ⟨3298102,3602211⟩,
  ⟨3298061,3602175⟩,
  ⟨3298020,3602139⟩,
  ⟨3297980,3602103⟩,
  ⟨3297939,3602067⟩,
  ⟨3297898,3602031⟩,
  ⟨3297858,3601995⟩,
  ⟨3297817,3601959⟩
]

theorem screenA230300Block14400_14432 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14400 screenA230300Boundary14432 screenA230300Rows14400_14432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14400 screenA230300Rows14400_14432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14432_14464 : List CellEndpoint := [
  ⟨3297776,3601923⟩,
  ⟨3297736,3601887⟩,
  ⟨3297695,3601851⟩,
  ⟨3297654,3601815⟩,
  ⟨3297614,3601779⟩,
  ⟨3297573,3601743⟩,
  ⟨3297532,3601707⟩,
  ⟨3297492,3601671⟩,
  ⟨3297451,3601635⟩,
  ⟨3297410,3601599⟩,
  ⟨3297370,3601563⟩,
  ⟨3297329,3601527⟩,
  ⟨3297288,3601491⟩,
  ⟨3297248,3601455⟩,
  ⟨3297207,3601419⟩,
  ⟨3297166,3601383⟩,
  ⟨3297126,3601347⟩,
  ⟨3297085,3601311⟩,
  ⟨3297044,3601275⟩,
  ⟨3297004,3601239⟩,
  ⟨3296963,3601203⟩,
  ⟨3296923,3601167⟩,
  ⟨3296882,3601131⟩,
  ⟨3296841,3601095⟩,
  ⟨3296801,3601059⟩,
  ⟨3296760,3601023⟩,
  ⟨3296719,3600987⟩,
  ⟨3296679,3600951⟩,
  ⟨3296638,3600915⟩,
  ⟨3296598,3600879⟩,
  ⟨3296557,3600843⟩,
  ⟨3296516,3600807⟩
]

theorem screenA230300Block14432_14464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14432 screenA230300Boundary14464 screenA230300Rows14432_14464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14432 screenA230300Rows14432_14464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14464_14496 : List CellEndpoint := [
  ⟨3296476,3600771⟩,
  ⟨3296435,3600735⟩,
  ⟨3296395,3600699⟩,
  ⟨3296354,3600663⟩,
  ⟨3296313,3600627⟩,
  ⟨3296273,3600592⟩,
  ⟨3296232,3600556⟩,
  ⟨3296192,3600520⟩,
  ⟨3296151,3600484⟩,
  ⟨3296110,3600448⟩,
  ⟨3296070,3600412⟩,
  ⟨3296029,3600376⟩,
  ⟨3295989,3600340⟩,
  ⟨3295948,3600304⟩,
  ⟨3295907,3600268⟩,
  ⟨3295867,3600232⟩,
  ⟨3295826,3600196⟩,
  ⟨3295786,3600160⟩,
  ⟨3295745,3600125⟩,
  ⟨3295705,3600089⟩,
  ⟨3295664,3600053⟩,
  ⟨3295623,3600017⟩,
  ⟨3295583,3599981⟩,
  ⟨3295542,3599945⟩,
  ⟨3295502,3599909⟩,
  ⟨3295461,3599873⟩,
  ⟨3295421,3599837⟩,
  ⟨3295380,3599801⟩,
  ⟨3295339,3599766⟩,
  ⟨3295299,3599730⟩,
  ⟨3295258,3599694⟩,
  ⟨3295218,3599658⟩
]

theorem screenA230300Block14464_14496 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14464 screenA230300Boundary14496 screenA230300Rows14464_14496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14464 screenA230300Rows14464_14496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14496_14528 : List CellEndpoint := [
  ⟨3295177,3599622⟩,
  ⟨3295137,3599586⟩,
  ⟨3295096,3599550⟩,
  ⟨3295056,3599514⟩,
  ⟨3295015,3599479⟩,
  ⟨3294975,3599443⟩,
  ⟨3294934,3599407⟩,
  ⟨3294894,3599371⟩,
  ⟨3294853,3599335⟩,
  ⟨3294813,3599299⟩,
  ⟨3294772,3599263⟩,
  ⟨3294731,3599227⟩,
  ⟨3294691,3599192⟩,
  ⟨3294650,3599156⟩,
  ⟨3294610,3599120⟩,
  ⟨3294569,3599084⟩,
  ⟨3294529,3599048⟩,
  ⟨3294488,3599012⟩,
  ⟨3294448,3598977⟩,
  ⟨3294407,3598941⟩,
  ⟨3294367,3598905⟩,
  ⟨3294326,3598869⟩,
  ⟨3294286,3598833⟩,
  ⟨3294245,3598797⟩,
  ⟨3294205,3598762⟩,
  ⟨3294164,3598726⟩,
  ⟨3294124,3598690⟩,
  ⟨3294083,3598654⟩,
  ⟨3294043,3598618⟩,
  ⟨3294003,3598582⟩,
  ⟨3293962,3598547⟩,
  ⟨3293922,3598511⟩
]

theorem screenA230300Block14496_14528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14496 screenA230300Boundary14528 screenA230300Rows14496_14528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14496 screenA230300Rows14496_14528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14528_14560 : List CellEndpoint := [
  ⟨3293881,3598475⟩,
  ⟨3293841,3598439⟩,
  ⟨3293800,3598403⟩,
  ⟨3293760,3598368⟩,
  ⟨3293719,3598332⟩,
  ⟨3293679,3598296⟩,
  ⟨3293638,3598260⟩,
  ⟨3293598,3598224⟩,
  ⟨3293557,3598189⟩,
  ⟨3293517,3598153⟩,
  ⟨3293477,3598117⟩,
  ⟨3293436,3598081⟩,
  ⟨3293396,3598045⟩,
  ⟨3293355,3598010⟩,
  ⟨3293315,3597974⟩,
  ⟨3293274,3597938⟩,
  ⟨3293234,3597902⟩,
  ⟨3293193,3597867⟩,
  ⟨3293153,3597831⟩,
  ⟨3293113,3597795⟩,
  ⟨3293072,3597759⟩,
  ⟨3293032,3597723⟩,
  ⟨3292991,3597688⟩,
  ⟨3292951,3597652⟩,
  ⟨3292910,3597616⟩,
  ⟨3292870,3597580⟩,
  ⟨3292830,3597545⟩,
  ⟨3292789,3597509⟩,
  ⟨3292749,3597473⟩,
  ⟨3292708,3597437⟩,
  ⟨3292668,3597402⟩,
  ⟨3292628,3597366⟩
]

theorem screenA230300Block14528_14560 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14528 screenA230300Boundary14560 screenA230300Rows14528_14560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14528 screenA230300Rows14528_14560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14560_14592 : List CellEndpoint := [
  ⟨3292587,3597330⟩,
  ⟨3292547,3597294⟩,
  ⟨3292506,3597259⟩,
  ⟨3292466,3597223⟩,
  ⟨3292426,3597187⟩,
  ⟨3292385,3597152⟩,
  ⟨3292345,3597116⟩,
  ⟨3292304,3597080⟩,
  ⟨3292264,3597044⟩,
  ⟨3292224,3597009⟩,
  ⟨3292183,3596973⟩,
  ⟨3292143,3596937⟩,
  ⟨3292103,3596901⟩,
  ⟨3292062,3596866⟩,
  ⟨3292022,3596830⟩,
  ⟨3291981,3596794⟩,
  ⟨3291941,3596759⟩,
  ⟨3291901,3596723⟩,
  ⟨3291860,3596687⟩,
  ⟨3291820,3596652⟩,
  ⟨3291780,3596616⟩,
  ⟨3291739,3596580⟩,
  ⟨3291699,3596544⟩,
  ⟨3291658,3596509⟩,
  ⟨3291618,3596473⟩,
  ⟨3291578,3596437⟩,
  ⟨3291537,3596402⟩,
  ⟨3291497,3596366⟩,
  ⟨3291457,3596330⟩,
  ⟨3291416,3596295⟩,
  ⟨3291376,3596259⟩,
  ⟨3291336,3596223⟩
]

theorem screenA230300Block14560_14592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14560 screenA230300Boundary14592 screenA230300Rows14560_14592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14560 screenA230300Rows14560_14592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14592_14624 : List CellEndpoint := [
  ⟨3291295,3596188⟩,
  ⟨3291255,3596152⟩,
  ⟨3291215,3596116⟩,
  ⟨3291174,3596081⟩,
  ⟨3291134,3596045⟩,
  ⟨3291094,3596009⟩,
  ⟨3291053,3595974⟩,
  ⟨3291013,3595938⟩,
  ⟨3290973,3595902⟩,
  ⟨3290932,3595867⟩,
  ⟨3290892,3595831⟩,
  ⟨3290852,3595795⟩,
  ⟨3290811,3595760⟩,
  ⟨3290771,3595724⟩,
  ⟨3290731,3595688⟩,
  ⟨3290690,3595653⟩,
  ⟨3290650,3595617⟩,
  ⟨3290610,3595581⟩,
  ⟨3290570,3595546⟩,
  ⟨3290529,3595510⟩,
  ⟨3290489,3595475⟩,
  ⟨3290449,3595439⟩,
  ⟨3290408,3595403⟩,
  ⟨3290368,3595368⟩,
  ⟨3290328,3595332⟩,
  ⟨3290287,3595296⟩,
  ⟨3290247,3595261⟩,
  ⟨3290207,3595225⟩,
  ⟨3290167,3595190⟩,
  ⟨3290126,3595154⟩,
  ⟨3290086,3595118⟩,
  ⟨3290046,3595083⟩
]

theorem screenA230300Block14592_14624 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14592 screenA230300Boundary14624 screenA230300Rows14592_14624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14592 screenA230300Rows14592_14624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14624_14656 : List CellEndpoint := [
  ⟨3290005,3595047⟩,
  ⟨3289965,3595012⟩,
  ⟨3289925,3594976⟩,
  ⟨3289885,3594940⟩,
  ⟨3289844,3594905⟩,
  ⟨3289804,3594869⟩,
  ⟨3289764,3594834⟩,
  ⟨3289724,3594798⟩,
  ⟨3289683,3594762⟩,
  ⟨3289643,3594727⟩,
  ⟨3289603,3594691⟩,
  ⟨3289563,3594656⟩,
  ⟨3289522,3594620⟩,
  ⟨3289482,3594584⟩,
  ⟨3289442,3594549⟩,
  ⟨3289402,3594513⟩,
  ⟨3289361,3594478⟩,
  ⟨3289321,3594442⟩,
  ⟨3289281,3594407⟩,
  ⟨3289241,3594371⟩,
  ⟨3289200,3594336⟩,
  ⟨3289160,3594300⟩,
  ⟨3289120,3594264⟩,
  ⟨3289080,3594229⟩,
  ⟨3289039,3594193⟩,
  ⟨3288999,3594158⟩,
  ⟨3288959,3594122⟩,
  ⟨3288919,3594087⟩,
  ⟨3288879,3594051⟩,
  ⟨3288838,3594016⟩,
  ⟨3288798,3593980⟩,
  ⟨3288758,3593944⟩
]

theorem screenA230300Block14624_14656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14624 screenA230300Boundary14656 screenA230300Rows14624_14656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14624 screenA230300Rows14624_14656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14656_14688 : List CellEndpoint := [
  ⟨3288718,3593909⟩,
  ⟨3288677,3593873⟩,
  ⟨3288637,3593838⟩,
  ⟨3288597,3593802⟩,
  ⟨3288557,3593767⟩,
  ⟨3288517,3593731⟩,
  ⟨3288476,3593696⟩,
  ⟨3288436,3593660⟩,
  ⟨3288396,3593625⟩,
  ⟨3288356,3593589⟩,
  ⟨3288316,3593554⟩,
  ⟨3288276,3593518⟩,
  ⟨3288235,3593483⟩,
  ⟨3288195,3593447⟩,
  ⟨3288155,3593412⟩,
  ⟨3288115,3593376⟩,
  ⟨3288075,3593341⟩,
  ⟨3288034,3593305⟩,
  ⟨3287994,3593270⟩,
  ⟨3287954,3593234⟩,
  ⟨3287914,3593199⟩,
  ⟨3287874,3593163⟩,
  ⟨3287834,3593128⟩,
  ⟨3287793,3593092⟩,
  ⟨3287753,3593057⟩,
  ⟨3287713,3593021⟩,
  ⟨3287673,3592986⟩,
  ⟨3287633,3592950⟩,
  ⟨3287593,3592915⟩,
  ⟨3287553,3592879⟩,
  ⟨3287512,3592844⟩,
  ⟨3287472,3592808⟩
]

theorem screenA230300Block14656_14688 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14656 screenA230300Boundary14688 screenA230300Rows14656_14688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14656 screenA230300Rows14656_14688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14688_14720 : List CellEndpoint := [
  ⟨3287432,3592773⟩,
  ⟨3287392,3592737⟩,
  ⟨3287352,3592702⟩,
  ⟨3287312,3592666⟩,
  ⟨3287272,3592631⟩,
  ⟨3287231,3592595⟩,
  ⟨3287191,3592560⟩,
  ⟨3287151,3592525⟩,
  ⟨3287111,3592489⟩,
  ⟨3287071,3592454⟩,
  ⟨3287031,3592418⟩,
  ⟨3286991,3592383⟩,
  ⟨3286951,3592347⟩,
  ⟨3286910,3592312⟩,
  ⟨3286870,3592276⟩,
  ⟨3286830,3592241⟩,
  ⟨3286790,3592206⟩,
  ⟨3286750,3592170⟩,
  ⟨3286710,3592135⟩,
  ⟨3286670,3592099⟩,
  ⟨3286630,3592064⟩,
  ⟨3286590,3592028⟩,
  ⟨3286550,3591993⟩,
  ⟨3286509,3591958⟩,
  ⟨3286469,3591922⟩,
  ⟨3286429,3591887⟩,
  ⟨3286389,3591851⟩,
  ⟨3286349,3591816⟩,
  ⟨3286309,3591781⟩,
  ⟨3286269,3591745⟩,
  ⟨3286229,3591710⟩,
  ⟨3286189,3591674⟩
]

theorem screenA230300Block14688_14720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14688 screenA230300Boundary14720 screenA230300Rows14688_14720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14688 screenA230300Rows14688_14720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14720_14752 : List CellEndpoint := [
  ⟨3286149,3591639⟩,
  ⟨3286109,3591603⟩,
  ⟨3286069,3591568⟩,
  ⟨3286029,3591533⟩,
  ⟨3285988,3591497⟩,
  ⟨3285948,3591462⟩,
  ⟨3285908,3591427⟩,
  ⟨3285868,3591391⟩,
  ⟨3285828,3591356⟩,
  ⟨3285788,3591320⟩,
  ⟨3285748,3591285⟩,
  ⟨3285708,3591250⟩,
  ⟨3285668,3591214⟩,
  ⟨3285628,3591179⟩,
  ⟨3285588,3591143⟩,
  ⟨3285548,3591108⟩,
  ⟨3285508,3591073⟩,
  ⟨3285468,3591037⟩,
  ⟨3285428,3591002⟩,
  ⟨3285388,3590967⟩,
  ⟨3285348,3590931⟩,
  ⟨3285308,3590896⟩,
  ⟨3285268,3590861⟩,
  ⟨3285228,3590825⟩,
  ⟨3285188,3590790⟩,
  ⟨3285148,3590754⟩,
  ⟨3285108,3590719⟩,
  ⟨3285067,3590684⟩,
  ⟨3285027,3590648⟩,
  ⟨3284987,3590613⟩,
  ⟨3284947,3590578⟩,
  ⟨3284907,3590542⟩
]

theorem screenA230300Block14720_14752 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14720 screenA230300Boundary14752 screenA230300Rows14720_14752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14720 screenA230300Rows14720_14752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14752_14784 : List CellEndpoint := [
  ⟨3284867,3590507⟩,
  ⟨3284827,3590472⟩,
  ⟨3284787,3590436⟩,
  ⟨3284747,3590401⟩,
  ⟨3284707,3590366⟩,
  ⟨3284667,3590330⟩,
  ⟨3284627,3590295⟩,
  ⟨3284587,3590260⟩,
  ⟨3284547,3590224⟩,
  ⟨3284507,3590189⟩,
  ⟨3284467,3590154⟩,
  ⟨3284427,3590119⟩,
  ⟨3284387,3590083⟩,
  ⟨3284347,3590048⟩,
  ⟨3284307,3590013⟩,
  ⟨3284267,3589977⟩,
  ⟨3284227,3589942⟩,
  ⟨3284187,3589907⟩,
  ⟨3284147,3589871⟩,
  ⟨3284108,3589836⟩,
  ⟨3284068,3589801⟩,
  ⟨3284028,3589766⟩,
  ⟨3283988,3589730⟩,
  ⟨3283948,3589695⟩,
  ⟨3283908,3589660⟩,
  ⟨3283868,3589624⟩,
  ⟨3283828,3589589⟩,
  ⟨3283788,3589554⟩,
  ⟨3283748,3589519⟩,
  ⟨3283708,3589483⟩,
  ⟨3283668,3589448⟩,
  ⟨3283628,3589413⟩
]

theorem screenA230300Block14752_14784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14752 screenA230300Boundary14784 screenA230300Rows14752_14784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14752 screenA230300Rows14752_14784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14784_14816 : List CellEndpoint := [
  ⟨3283588,3589377⟩,
  ⟨3283548,3589342⟩,
  ⟨3283508,3589307⟩,
  ⟨3283468,3589272⟩,
  ⟨3283428,3589236⟩,
  ⟨3283388,3589201⟩,
  ⟨3283348,3589166⟩,
  ⟨3283308,3589131⟩,
  ⟨3283268,3589095⟩,
  ⟨3283229,3589060⟩,
  ⟨3283189,3589025⟩,
  ⟨3283149,3588990⟩,
  ⟨3283109,3588954⟩,
  ⟨3283069,3588919⟩,
  ⟨3283029,3588884⟩,
  ⟨3282989,3588849⟩,
  ⟨3282949,3588813⟩,
  ⟨3282909,3588778⟩,
  ⟨3282869,3588743⟩,
  ⟨3282829,3588708⟩,
  ⟨3282789,3588672⟩,
  ⟨3282750,3588637⟩,
  ⟨3282710,3588602⟩,
  ⟨3282670,3588567⟩,
  ⟨3282630,3588532⟩,
  ⟨3282590,3588496⟩,
  ⟨3282550,3588461⟩,
  ⟨3282510,3588426⟩,
  ⟨3282470,3588391⟩,
  ⟨3282430,3588356⟩,
  ⟨3282390,3588320⟩,
  ⟨3282351,3588285⟩
]

theorem screenA230300Block14784_14816 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14784 screenA230300Boundary14816 screenA230300Rows14784_14816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14784 screenA230300Rows14784_14816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14816_14848 : List CellEndpoint := [
  ⟨3282311,3588250⟩,
  ⟨3282271,3588215⟩,
  ⟨3282231,3588180⟩,
  ⟨3282191,3588144⟩,
  ⟨3282151,3588109⟩,
  ⟨3282111,3588074⟩,
  ⟨3282071,3588039⟩,
  ⟨3282032,3588004⟩,
  ⟨3281992,3587968⟩,
  ⟨3281952,3587933⟩,
  ⟨3281912,3587898⟩,
  ⟨3281872,3587863⟩,
  ⟨3281832,3587828⟩,
  ⟨3281792,3587792⟩,
  ⟨3281753,3587757⟩,
  ⟨3281713,3587722⟩,
  ⟨3281673,3587687⟩,
  ⟨3281633,3587652⟩,
  ⟨3281593,3587617⟩,
  ⟨3281553,3587581⟩,
  ⟨3281513,3587546⟩,
  ⟨3281474,3587511⟩,
  ⟨3281434,3587476⟩,
  ⟨3281394,3587441⟩,
  ⟨3281354,3587406⟩,
  ⟨3281314,3587371⟩,
  ⟨3281274,3587335⟩,
  ⟨3281235,3587300⟩,
  ⟨3281195,3587265⟩,
  ⟨3281155,3587230⟩,
  ⟨3281115,3587195⟩,
  ⟨3281075,3587160⟩
]

theorem screenA230300Block14816_14848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14816 screenA230300Boundary14848 screenA230300Rows14816_14848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14816 screenA230300Rows14816_14848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14336_14400 : List CellEndpoint := screenA230300Rows14336_14368++screenA230300Rows14368_14400
theorem screenA230300Block14336_14400 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary14400 screenA230300Rows14336_14400 :=
  screenA230300Block14336_14368.append screenA230300Block14368_14400

def screenA230300Rows14400_14464 : List CellEndpoint := screenA230300Rows14400_14432++screenA230300Rows14432_14464
theorem screenA230300Block14400_14464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14400 screenA230300Boundary14464 screenA230300Rows14400_14464 :=
  screenA230300Block14400_14432.append screenA230300Block14432_14464

def screenA230300Rows14336_14464 : List CellEndpoint := screenA230300Rows14336_14400++screenA230300Rows14400_14464
theorem screenA230300Block14336_14464 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary14464 screenA230300Rows14336_14464 :=
  screenA230300Block14336_14400.append screenA230300Block14400_14464

def screenA230300Rows14464_14528 : List CellEndpoint := screenA230300Rows14464_14496++screenA230300Rows14496_14528
theorem screenA230300Block14464_14528 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14464 screenA230300Boundary14528 screenA230300Rows14464_14528 :=
  screenA230300Block14464_14496.append screenA230300Block14496_14528

def screenA230300Rows14528_14592 : List CellEndpoint := screenA230300Rows14528_14560++screenA230300Rows14560_14592
theorem screenA230300Block14528_14592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14528 screenA230300Boundary14592 screenA230300Rows14528_14592 :=
  screenA230300Block14528_14560.append screenA230300Block14560_14592

def screenA230300Rows14464_14592 : List CellEndpoint := screenA230300Rows14464_14528++screenA230300Rows14528_14592
theorem screenA230300Block14464_14592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14464 screenA230300Boundary14592 screenA230300Rows14464_14592 :=
  screenA230300Block14464_14528.append screenA230300Block14528_14592

def screenA230300Rows14336_14592 : List CellEndpoint := screenA230300Rows14336_14464++screenA230300Rows14464_14592
theorem screenA230300Block14336_14592 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary14592 screenA230300Rows14336_14592 :=
  screenA230300Block14336_14464.append screenA230300Block14464_14592

def screenA230300Rows14592_14656 : List CellEndpoint := screenA230300Rows14592_14624++screenA230300Rows14624_14656
theorem screenA230300Block14592_14656 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14592 screenA230300Boundary14656 screenA230300Rows14592_14656 :=
  screenA230300Block14592_14624.append screenA230300Block14624_14656

def screenA230300Rows14656_14720 : List CellEndpoint := screenA230300Rows14656_14688++screenA230300Rows14688_14720
theorem screenA230300Block14656_14720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14656 screenA230300Boundary14720 screenA230300Rows14656_14720 :=
  screenA230300Block14656_14688.append screenA230300Block14688_14720

def screenA230300Rows14592_14720 : List CellEndpoint := screenA230300Rows14592_14656++screenA230300Rows14656_14720
theorem screenA230300Block14592_14720 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14592 screenA230300Boundary14720 screenA230300Rows14592_14720 :=
  screenA230300Block14592_14656.append screenA230300Block14656_14720

def screenA230300Rows14720_14784 : List CellEndpoint := screenA230300Rows14720_14752++screenA230300Rows14752_14784
theorem screenA230300Block14720_14784 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14720 screenA230300Boundary14784 screenA230300Rows14720_14784 :=
  screenA230300Block14720_14752.append screenA230300Block14752_14784

def screenA230300Rows14784_14848 : List CellEndpoint := screenA230300Rows14784_14816++screenA230300Rows14816_14848
theorem screenA230300Block14784_14848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14784 screenA230300Boundary14848 screenA230300Rows14784_14848 :=
  screenA230300Block14784_14816.append screenA230300Block14816_14848

def screenA230300Rows14720_14848 : List CellEndpoint := screenA230300Rows14720_14784++screenA230300Rows14784_14848
theorem screenA230300Block14720_14848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14720 screenA230300Boundary14848 screenA230300Rows14720_14848 :=
  screenA230300Block14720_14784.append screenA230300Block14784_14848

def screenA230300Rows14592_14848 : List CellEndpoint := screenA230300Rows14592_14720++screenA230300Rows14720_14848
theorem screenA230300Block14592_14848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14592 screenA230300Boundary14848 screenA230300Rows14592_14848 :=
  screenA230300Block14592_14720.append screenA230300Block14720_14848

def screenA230300Rows14336_14848 : List CellEndpoint := screenA230300Rows14336_14592++screenA230300Rows14592_14848
theorem screenA230300Block14336_14848 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14336 screenA230300Boundary14848 screenA230300Rows14336_14848 :=
  screenA230300Block14336_14592.append screenA230300Block14592_14848

end V8.RealModel.ScreenGrid
