import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows08192_08224 : List CellEndpoint := [
  ⟨3431256,3720187⟩,
  ⟨3431189,3720126⟩,
  ⟨3431122,3720064⟩,
  ⟨3431054,3720002⟩,
  ⟨3430987,3719941⟩,
  ⟨3430920,3719879⟩,
  ⟨3430853,3719817⟩,
  ⟨3430786,3719756⟩,
  ⟨3430719,3719694⟩,
  ⟨3430652,3719633⟩,
  ⟨3430585,3719571⟩,
  ⟨3430518,3719509⟩,
  ⟨3430451,3719448⟩,
  ⟨3430384,3719386⟩,
  ⟨3430317,3719325⟩,
  ⟨3430250,3719263⟩,
  ⟨3430183,3719202⟩,
  ⟨3430116,3719140⟩,
  ⟨3430049,3719079⟩,
  ⟨3429982,3719017⟩,
  ⟨3429915,3718955⟩,
  ⟨3429848,3718894⟩,
  ⟨3429781,3718832⟩,
  ⟨3429714,3718771⟩,
  ⟨3429647,3718709⟩,
  ⟨3429580,3718648⟩,
  ⟨3429513,3718586⟩,
  ⟨3429446,3718525⟩,
  ⟨3429379,3718463⟩,
  ⟨3429312,3718402⟩,
  ⟨3429245,3718341⟩,
  ⟨3429179,3718279⟩
]

theorem screenA121100Block08192_08224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary08224 screenA121100Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8192 screenA121100Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08224_08256 : List CellEndpoint := [
  ⟨3429112,3718218⟩,
  ⟨3429045,3718156⟩,
  ⟨3428978,3718095⟩,
  ⟨3428911,3718033⟩,
  ⟨3428844,3717972⟩,
  ⟨3428777,3717910⟩,
  ⟨3428710,3717849⟩,
  ⟨3428644,3717788⟩,
  ⟨3428577,3717726⟩,
  ⟨3428510,3717665⟩,
  ⟨3428443,3717603⟩,
  ⟨3428376,3717542⟩,
  ⟨3428309,3717481⟩,
  ⟨3428243,3717419⟩,
  ⟨3428176,3717358⟩,
  ⟨3428109,3717297⟩,
  ⟨3428042,3717235⟩,
  ⟨3427975,3717174⟩,
  ⟨3427909,3717113⟩,
  ⟨3427842,3717051⟩,
  ⟨3427775,3716990⟩,
  ⟨3427708,3716929⟩,
  ⟨3427642,3716867⟩,
  ⟨3427575,3716806⟩,
  ⟨3427508,3716745⟩,
  ⟨3427441,3716683⟩,
  ⟨3427375,3716622⟩,
  ⟨3427308,3716561⟩,
  ⟨3427241,3716500⟩,
  ⟨3427174,3716438⟩,
  ⟨3427108,3716377⟩,
  ⟨3427041,3716316⟩
]

theorem screenA121100Block08224_08256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08224 screenA121100Boundary08256 screenA121100Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8224 screenA121100Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08256_08288 : List CellEndpoint := [
  ⟨3426974,3716255⟩,
  ⟨3426908,3716193⟩,
  ⟨3426841,3716132⟩,
  ⟨3426774,3716071⟩,
  ⟨3426708,3716010⟩,
  ⟨3426641,3715949⟩,
  ⟨3426574,3715887⟩,
  ⟨3426508,3715826⟩,
  ⟨3426441,3715765⟩,
  ⟨3426375,3715704⟩,
  ⟨3426308,3715643⟩,
  ⟨3426241,3715581⟩,
  ⟨3426175,3715520⟩,
  ⟨3426108,3715459⟩,
  ⟨3426041,3715398⟩,
  ⟨3425975,3715337⟩,
  ⟨3425908,3715276⟩,
  ⟨3425842,3715215⟩,
  ⟨3425775,3715153⟩,
  ⟨3425709,3715092⟩,
  ⟨3425642,3715031⟩,
  ⟨3425576,3714970⟩,
  ⟨3425509,3714909⟩,
  ⟨3425442,3714848⟩,
  ⟨3425376,3714787⟩,
  ⟨3425309,3714726⟩,
  ⟨3425243,3714665⟩,
  ⟨3425176,3714604⟩,
  ⟨3425110,3714543⟩,
  ⟨3425043,3714481⟩,
  ⟨3424977,3714420⟩,
  ⟨3424910,3714359⟩
]

theorem screenA121100Block08256_08288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08256 screenA121100Boundary08288 screenA121100Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8256 screenA121100Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08288_08320 : List CellEndpoint := [
  ⟨3424844,3714298⟩,
  ⟨3424777,3714237⟩,
  ⟨3424711,3714176⟩,
  ⟨3424645,3714115⟩,
  ⟨3424578,3714054⟩,
  ⟨3424512,3713993⟩,
  ⟨3424445,3713932⟩,
  ⟨3424379,3713871⟩,
  ⟨3424312,3713810⟩,
  ⟨3424246,3713749⟩,
  ⟨3424179,3713688⟩,
  ⟨3424113,3713627⟩,
  ⟨3424047,3713566⟩,
  ⟨3423980,3713506⟩,
  ⟨3423914,3713445⟩,
  ⟨3423848,3713384⟩,
  ⟨3423781,3713323⟩,
  ⟨3423715,3713262⟩,
  ⟨3423648,3713201⟩,
  ⟨3423582,3713140⟩,
  ⟨3423516,3713079⟩,
  ⟨3423449,3713018⟩,
  ⟨3423383,3712957⟩,
  ⟨3423317,3712896⟩,
  ⟨3423250,3712836⟩,
  ⟨3423184,3712775⟩,
  ⟨3423118,3712714⟩,
  ⟨3423051,3712653⟩,
  ⟨3422985,3712592⟩,
  ⟨3422919,3712531⟩,
  ⟨3422852,3712470⟩,
  ⟨3422786,3712410⟩
]

theorem screenA121100Block08288_08320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08288 screenA121100Boundary08320 screenA121100Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8288 screenA121100Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08320_08352 : List CellEndpoint := [
  ⟨3422720,3712349⟩,
  ⟨3422654,3712288⟩,
  ⟨3422587,3712227⟩,
  ⟨3422521,3712166⟩,
  ⟨3422455,3712105⟩,
  ⟨3422389,3712045⟩,
  ⟨3422322,3711984⟩,
  ⟨3422256,3711923⟩,
  ⟨3422190,3711862⟩,
  ⟨3422124,3711802⟩,
  ⟨3422057,3711741⟩,
  ⟨3421991,3711680⟩,
  ⟨3421925,3711619⟩,
  ⟨3421859,3711559⟩,
  ⟨3421793,3711498⟩,
  ⟨3421726,3711437⟩,
  ⟨3421660,3711376⟩,
  ⟨3421594,3711316⟩,
  ⟨3421528,3711255⟩,
  ⟨3421462,3711194⟩,
  ⟨3421396,3711134⟩,
  ⟨3421330,3711073⟩,
  ⟨3421263,3711012⟩,
  ⟨3421197,3710951⟩,
  ⟨3421131,3710891⟩,
  ⟨3421065,3710830⟩,
  ⟨3420999,3710769⟩,
  ⟨3420933,3710709⟩,
  ⟨3420867,3710648⟩,
  ⟨3420801,3710588⟩,
  ⟨3420734,3710527⟩,
  ⟨3420668,3710466⟩
]

theorem screenA121100Block08320_08352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08320 screenA121100Boundary08352 screenA121100Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8320 screenA121100Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08352_08384 : List CellEndpoint := [
  ⟨3420602,3710406⟩,
  ⟨3420536,3710345⟩,
  ⟨3420470,3710284⟩,
  ⟨3420404,3710224⟩,
  ⟨3420338,3710163⟩,
  ⟨3420272,3710103⟩,
  ⟨3420206,3710042⟩,
  ⟨3420140,3709981⟩,
  ⟨3420074,3709921⟩,
  ⟨3420008,3709860⟩,
  ⟨3419942,3709800⟩,
  ⟨3419876,3709739⟩,
  ⟨3419810,3709679⟩,
  ⟨3419744,3709618⟩,
  ⟨3419678,3709558⟩,
  ⟨3419612,3709497⟩,
  ⟨3419546,3709437⟩,
  ⟨3419480,3709376⟩,
  ⟨3419414,3709316⟩,
  ⟨3419348,3709255⟩,
  ⟨3419282,3709195⟩,
  ⟨3419216,3709134⟩,
  ⟨3419150,3709074⟩,
  ⟨3419085,3709013⟩,
  ⟨3419019,3708953⟩,
  ⟨3418953,3708892⟩,
  ⟨3418887,3708832⟩,
  ⟨3418821,3708771⟩,
  ⟨3418755,3708711⟩,
  ⟨3418689,3708650⟩,
  ⟨3418623,3708590⟩,
  ⟨3418557,3708530⟩
]

theorem screenA121100Block08352_08384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08352 screenA121100Boundary08384 screenA121100Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8352 screenA121100Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08384_08416 : List CellEndpoint := [
  ⟨3418492,3708469⟩,
  ⟨3418426,3708409⟩,
  ⟨3418360,3708348⟩,
  ⟨3418294,3708288⟩,
  ⟨3418228,3708227⟩,
  ⟨3418162,3708167⟩,
  ⟨3418097,3708107⟩,
  ⟨3418031,3708046⟩,
  ⟨3417965,3707986⟩,
  ⟨3417899,3707926⟩,
  ⟨3417833,3707865⟩,
  ⟨3417768,3707805⟩,
  ⟨3417702,3707745⟩,
  ⟨3417636,3707684⟩,
  ⟨3417570,3707624⟩,
  ⟨3417504,3707564⟩,
  ⟨3417439,3707503⟩,
  ⟨3417373,3707443⟩,
  ⟨3417307,3707383⟩,
  ⟨3417241,3707322⟩,
  ⟨3417176,3707262⟩,
  ⟨3417110,3707202⟩,
  ⟨3417044,3707141⟩,
  ⟨3416978,3707081⟩,
  ⟨3416913,3707021⟩,
  ⟨3416847,3706961⟩,
  ⟨3416781,3706900⟩,
  ⟨3416716,3706840⟩,
  ⟨3416650,3706780⟩,
  ⟨3416584,3706720⟩,
  ⟨3416519,3706659⟩,
  ⟨3416453,3706599⟩
]

theorem screenA121100Block08384_08416 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08384 screenA121100Boundary08416 screenA121100Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8384 screenA121100Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08416_08448 : List CellEndpoint := [
  ⟨3416387,3706539⟩,
  ⟨3416322,3706479⟩,
  ⟨3416256,3706419⟩,
  ⟨3416190,3706358⟩,
  ⟨3416125,3706298⟩,
  ⟨3416059,3706238⟩,
  ⟨3415993,3706178⟩,
  ⟨3415928,3706118⟩,
  ⟨3415862,3706058⟩,
  ⟨3415796,3705997⟩,
  ⟨3415731,3705937⟩,
  ⟨3415665,3705877⟩,
  ⟨3415600,3705817⟩,
  ⟨3415534,3705757⟩,
  ⟨3415468,3705697⟩,
  ⟨3415403,3705637⟩,
  ⟨3415337,3705576⟩,
  ⟨3415272,3705516⟩,
  ⟨3415206,3705456⟩,
  ⟨3415141,3705396⟩,
  ⟨3415075,3705336⟩,
  ⟨3415010,3705276⟩,
  ⟨3414944,3705216⟩,
  ⟨3414879,3705156⟩,
  ⟨3414813,3705096⟩,
  ⟨3414747,3705036⟩,
  ⟨3414682,3704976⟩,
  ⟨3414616,3704916⟩,
  ⟨3414551,3704856⟩,
  ⟨3414485,3704795⟩,
  ⟨3414420,3704735⟩,
  ⟨3414355,3704675⟩
]

theorem screenA121100Block08416_08448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08416 screenA121100Boundary08448 screenA121100Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8416 screenA121100Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08448_08480 : List CellEndpoint := [
  ⟨3414289,3704615⟩,
  ⟨3414224,3704555⟩,
  ⟨3414158,3704495⟩,
  ⟨3414093,3704435⟩,
  ⟨3414027,3704375⟩,
  ⟨3413962,3704315⟩,
  ⟨3413896,3704255⟩,
  ⟨3413831,3704195⟩,
  ⟨3413766,3704135⟩,
  ⟨3413700,3704076⟩,
  ⟨3413635,3704016⟩,
  ⟨3413569,3703956⟩,
  ⟨3413504,3703896⟩,
  ⟨3413439,3703836⟩,
  ⟨3413373,3703776⟩,
  ⟨3413308,3703716⟩,
  ⟨3413242,3703656⟩,
  ⟨3413177,3703596⟩,
  ⟨3413112,3703536⟩,
  ⟨3413046,3703476⟩,
  ⟨3412981,3703416⟩,
  ⟨3412916,3703356⟩,
  ⟨3412850,3703297⟩,
  ⟨3412785,3703237⟩,
  ⟨3412720,3703177⟩,
  ⟨3412654,3703117⟩,
  ⟨3412589,3703057⟩,
  ⟨3412524,3702997⟩,
  ⟨3412459,3702937⟩,
  ⟨3412393,3702878⟩,
  ⟨3412328,3702818⟩,
  ⟨3412263,3702758⟩
]

theorem screenA121100Block08448_08480 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08448 screenA121100Boundary08480 screenA121100Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8448 screenA121100Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08480_08512 : List CellEndpoint := [
  ⟨3412198,3702698⟩,
  ⟨3412132,3702638⟩,
  ⟨3412067,3702579⟩,
  ⟨3412002,3702519⟩,
  ⟨3411937,3702459⟩,
  ⟨3411871,3702399⟩,
  ⟨3411806,3702339⟩,
  ⟨3411741,3702280⟩,
  ⟨3411676,3702220⟩,
  ⟨3411610,3702160⟩,
  ⟨3411545,3702100⟩,
  ⟨3411480,3702041⟩,
  ⟨3411415,3701981⟩,
  ⟨3411350,3701921⟩,
  ⟨3411285,3701861⟩,
  ⟨3411219,3701802⟩,
  ⟨3411154,3701742⟩,
  ⟨3411089,3701682⟩,
  ⟨3411024,3701622⟩,
  ⟨3410959,3701563⟩,
  ⟨3410894,3701503⟩,
  ⟨3410828,3701443⟩,
  ⟨3410763,3701384⟩,
  ⟨3410698,3701324⟩,
  ⟨3410633,3701264⟩,
  ⟨3410568,3701205⟩,
  ⟨3410503,3701145⟩,
  ⟨3410438,3701085⟩,
  ⟨3410373,3701026⟩,
  ⟨3410308,3700966⟩,
  ⟨3410242,3700907⟩,
  ⟨3410177,3700847⟩
]

theorem screenA121100Block08480_08512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08480 screenA121100Boundary08512 screenA121100Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8480 screenA121100Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08512_08544 : List CellEndpoint := [
  ⟨3410112,3700787⟩,
  ⟨3410047,3700728⟩,
  ⟨3409982,3700668⟩,
  ⟨3409917,3700608⟩,
  ⟨3409852,3700549⟩,
  ⟨3409787,3700489⟩,
  ⟨3409722,3700430⟩,
  ⟨3409657,3700370⟩,
  ⟨3409592,3700311⟩,
  ⟨3409527,3700251⟩,
  ⟨3409462,3700191⟩,
  ⟨3409397,3700132⟩,
  ⟨3409332,3700072⟩,
  ⟨3409267,3700013⟩,
  ⟨3409202,3699953⟩,
  ⟨3409137,3699894⟩,
  ⟨3409072,3699834⟩,
  ⟨3409007,3699775⟩,
  ⟨3408942,3699715⟩,
  ⟨3408877,3699656⟩,
  ⟨3408812,3699596⟩,
  ⟨3408747,3699537⟩,
  ⟨3408682,3699477⟩,
  ⟨3408617,3699418⟩,
  ⟨3408552,3699358⟩,
  ⟨3408487,3699299⟩,
  ⟨3408422,3699239⟩,
  ⟨3408357,3699180⟩,
  ⟨3408293,3699120⟩,
  ⟨3408228,3699061⟩,
  ⟨3408163,3699002⟩,
  ⟨3408098,3698942⟩
]

theorem screenA121100Block08512_08544 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08512 screenA121100Boundary08544 screenA121100Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8512 screenA121100Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08544_08576 : List CellEndpoint := [
  ⟨3408033,3698883⟩,
  ⟨3407968,3698823⟩,
  ⟨3407903,3698764⟩,
  ⟨3407838,3698704⟩,
  ⟨3407774,3698645⟩,
  ⟨3407709,3698586⟩,
  ⟨3407644,3698526⟩,
  ⟨3407579,3698467⟩,
  ⟨3407514,3698407⟩,
  ⟨3407449,3698348⟩,
  ⟨3407385,3698289⟩,
  ⟨3407320,3698229⟩,
  ⟨3407255,3698170⟩,
  ⟨3407190,3698111⟩,
  ⟨3407125,3698051⟩,
  ⟨3407061,3697992⟩,
  ⟨3406996,3697933⟩,
  ⟨3406931,3697873⟩,
  ⟨3406866,3697814⟩,
  ⟨3406802,3697755⟩,
  ⟨3406737,3697695⟩,
  ⟨3406672,3697636⟩,
  ⟨3406607,3697577⟩,
  ⟨3406543,3697518⟩,
  ⟨3406478,3697458⟩,
  ⟨3406413,3697399⟩,
  ⟨3406349,3697340⟩,
  ⟨3406284,3697281⟩,
  ⟨3406219,3697221⟩,
  ⟨3406154,3697162⟩,
  ⟨3406090,3697103⟩,
  ⟨3406025,3697044⟩
]

theorem screenA121100Block08544_08576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08544 screenA121100Boundary08576 screenA121100Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8544 screenA121100Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08576_08608 : List CellEndpoint := [
  ⟨3405960,3696984⟩,
  ⟨3405896,3696925⟩,
  ⟨3405831,3696866⟩,
  ⟨3405766,3696807⟩,
  ⟨3405702,3696747⟩,
  ⟨3405637,3696688⟩,
  ⟨3405572,3696629⟩,
  ⟨3405508,3696570⟩,
  ⟨3405443,3696511⟩,
  ⟨3405379,3696452⟩,
  ⟨3405314,3696392⟩,
  ⟨3405249,3696333⟩,
  ⟨3405185,3696274⟩,
  ⟨3405120,3696215⟩,
  ⟨3405056,3696156⟩,
  ⟨3404991,3696097⟩,
  ⟨3404926,3696037⟩,
  ⟨3404862,3695978⟩,
  ⟨3404797,3695919⟩,
  ⟨3404733,3695860⟩,
  ⟨3404668,3695801⟩,
  ⟨3404604,3695742⟩,
  ⟨3404539,3695683⟩,
  ⟨3404474,3695624⟩,
  ⟨3404410,3695565⟩,
  ⟨3404345,3695506⟩,
  ⟨3404281,3695446⟩,
  ⟨3404216,3695387⟩,
  ⟨3404152,3695328⟩,
  ⟨3404087,3695269⟩,
  ⟨3404023,3695210⟩,
  ⟨3403958,3695151⟩
]

theorem screenA121100Block08576_08608 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08576 screenA121100Boundary08608 screenA121100Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8576 screenA121100Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08608_08640 : List CellEndpoint := [
  ⟨3403894,3695092⟩,
  ⟨3403829,3695033⟩,
  ⟨3403765,3694974⟩,
  ⟨3403700,3694915⟩,
  ⟨3403636,3694856⟩,
  ⟨3403571,3694797⟩,
  ⟨3403507,3694738⟩,
  ⟨3403442,3694679⟩,
  ⟨3403378,3694620⟩,
  ⟨3403314,3694561⟩,
  ⟨3403249,3694502⟩,
  ⟨3403185,3694443⟩,
  ⟨3403120,3694384⟩,
  ⟨3403056,3694325⟩,
  ⟨3402991,3694266⟩,
  ⟨3402927,3694207⟩,
  ⟨3402863,3694148⟩,
  ⟨3402798,3694089⟩,
  ⟨3402734,3694031⟩,
  ⟨3402670,3693972⟩,
  ⟨3402605,3693913⟩,
  ⟨3402541,3693854⟩,
  ⟨3402476,3693795⟩,
  ⟨3402412,3693736⟩,
  ⟨3402348,3693677⟩,
  ⟨3402283,3693618⟩,
  ⟨3402219,3693559⟩,
  ⟨3402155,3693500⟩,
  ⟨3402090,3693442⟩,
  ⟨3402026,3693383⟩,
  ⟨3401962,3693324⟩,
  ⟨3401897,3693265⟩
]

theorem screenA121100Block08608_08640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08608 screenA121100Boundary08640 screenA121100Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8608 screenA121100Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08640_08672 : List CellEndpoint := [
  ⟨3401833,3693206⟩,
  ⟨3401769,3693147⟩,
  ⟨3401705,3693089⟩,
  ⟨3401640,3693030⟩,
  ⟨3401576,3692971⟩,
  ⟨3401512,3692912⟩,
  ⟨3401447,3692853⟩,
  ⟨3401383,3692794⟩,
  ⟨3401319,3692736⟩,
  ⟨3401255,3692677⟩,
  ⟨3401190,3692618⟩,
  ⟨3401126,3692559⟩,
  ⟨3401062,3692501⟩,
  ⟨3400998,3692442⟩,
  ⟨3400934,3692383⟩,
  ⟨3400869,3692324⟩,
  ⟨3400805,3692265⟩,
  ⟨3400741,3692207⟩,
  ⟨3400677,3692148⟩,
  ⟨3400613,3692089⟩,
  ⟨3400548,3692031⟩,
  ⟨3400484,3691972⟩,
  ⟨3400420,3691913⟩,
  ⟨3400356,3691854⟩,
  ⟨3400292,3691796⟩,
  ⟨3400228,3691737⟩,
  ⟨3400164,3691678⟩,
  ⟨3400099,3691620⟩,
  ⟨3400035,3691561⟩,
  ⟨3399971,3691502⟩,
  ⟨3399907,3691444⟩,
  ⟨3399843,3691385⟩
]

theorem screenA121100Block08640_08672 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08640 screenA121100Boundary08672 screenA121100Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8640 screenA121100Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08672_08704 : List CellEndpoint := [
  ⟨3399779,3691326⟩,
  ⟨3399715,3691268⟩,
  ⟨3399651,3691209⟩,
  ⟨3399587,3691150⟩,
  ⟨3399523,3691092⟩,
  ⟨3399458,3691033⟩,
  ⟨3399394,3690975⟩,
  ⟨3399330,3690916⟩,
  ⟨3399266,3690857⟩,
  ⟨3399202,3690799⟩,
  ⟨3399138,3690740⟩,
  ⟨3399074,3690682⟩,
  ⟨3399010,3690623⟩,
  ⟨3398946,3690564⟩,
  ⟨3398882,3690506⟩,
  ⟨3398818,3690447⟩,
  ⟨3398754,3690389⟩,
  ⟨3398690,3690330⟩,
  ⟨3398626,3690272⟩,
  ⟨3398562,3690213⟩,
  ⟨3398498,3690155⟩,
  ⟨3398434,3690096⟩,
  ⟨3398370,3690037⟩,
  ⟨3398306,3689979⟩,
  ⟨3398242,3689920⟩,
  ⟨3398178,3689862⟩,
  ⟨3398114,3689803⟩,
  ⟨3398050,3689745⟩,
  ⟨3397986,3689686⟩,
  ⟨3397922,3689628⟩,
  ⟨3397858,3689569⟩,
  ⟨3397794,3689511⟩
]

theorem screenA121100Block08672_08704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08672 screenA121100Boundary08704 screenA121100Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 8672 screenA121100Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows08192_08256 : List CellEndpoint := screenA121100Rows08192_08224++screenA121100Rows08224_08256
theorem screenA121100Block08192_08256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary08256 screenA121100Rows08192_08256 :=
  screenA121100Block08192_08224.append screenA121100Block08224_08256

def screenA121100Rows08256_08320 : List CellEndpoint := screenA121100Rows08256_08288++screenA121100Rows08288_08320
theorem screenA121100Block08256_08320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08256 screenA121100Boundary08320 screenA121100Rows08256_08320 :=
  screenA121100Block08256_08288.append screenA121100Block08288_08320

def screenA121100Rows08192_08320 : List CellEndpoint := screenA121100Rows08192_08256++screenA121100Rows08256_08320
theorem screenA121100Block08192_08320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary08320 screenA121100Rows08192_08320 :=
  screenA121100Block08192_08256.append screenA121100Block08256_08320

def screenA121100Rows08320_08384 : List CellEndpoint := screenA121100Rows08320_08352++screenA121100Rows08352_08384
theorem screenA121100Block08320_08384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08320 screenA121100Boundary08384 screenA121100Rows08320_08384 :=
  screenA121100Block08320_08352.append screenA121100Block08352_08384

def screenA121100Rows08384_08448 : List CellEndpoint := screenA121100Rows08384_08416++screenA121100Rows08416_08448
theorem screenA121100Block08384_08448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08384 screenA121100Boundary08448 screenA121100Rows08384_08448 :=
  screenA121100Block08384_08416.append screenA121100Block08416_08448

def screenA121100Rows08320_08448 : List CellEndpoint := screenA121100Rows08320_08384++screenA121100Rows08384_08448
theorem screenA121100Block08320_08448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08320 screenA121100Boundary08448 screenA121100Rows08320_08448 :=
  screenA121100Block08320_08384.append screenA121100Block08384_08448

def screenA121100Rows08192_08448 : List CellEndpoint := screenA121100Rows08192_08320++screenA121100Rows08320_08448
theorem screenA121100Block08192_08448 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary08448 screenA121100Rows08192_08448 :=
  screenA121100Block08192_08320.append screenA121100Block08320_08448

def screenA121100Rows08448_08512 : List CellEndpoint := screenA121100Rows08448_08480++screenA121100Rows08480_08512
theorem screenA121100Block08448_08512 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08448 screenA121100Boundary08512 screenA121100Rows08448_08512 :=
  screenA121100Block08448_08480.append screenA121100Block08480_08512

def screenA121100Rows08512_08576 : List CellEndpoint := screenA121100Rows08512_08544++screenA121100Rows08544_08576
theorem screenA121100Block08512_08576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08512 screenA121100Boundary08576 screenA121100Rows08512_08576 :=
  screenA121100Block08512_08544.append screenA121100Block08544_08576

def screenA121100Rows08448_08576 : List CellEndpoint := screenA121100Rows08448_08512++screenA121100Rows08512_08576
theorem screenA121100Block08448_08576 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08448 screenA121100Boundary08576 screenA121100Rows08448_08576 :=
  screenA121100Block08448_08512.append screenA121100Block08512_08576

def screenA121100Rows08576_08640 : List CellEndpoint := screenA121100Rows08576_08608++screenA121100Rows08608_08640
theorem screenA121100Block08576_08640 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08576 screenA121100Boundary08640 screenA121100Rows08576_08640 :=
  screenA121100Block08576_08608.append screenA121100Block08608_08640

def screenA121100Rows08640_08704 : List CellEndpoint := screenA121100Rows08640_08672++screenA121100Rows08672_08704
theorem screenA121100Block08640_08704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08640 screenA121100Boundary08704 screenA121100Rows08640_08704 :=
  screenA121100Block08640_08672.append screenA121100Block08672_08704

def screenA121100Rows08576_08704 : List CellEndpoint := screenA121100Rows08576_08640++screenA121100Rows08640_08704
theorem screenA121100Block08576_08704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08576 screenA121100Boundary08704 screenA121100Rows08576_08704 :=
  screenA121100Block08576_08640.append screenA121100Block08640_08704

def screenA121100Rows08448_08704 : List CellEndpoint := screenA121100Rows08448_08576++screenA121100Rows08576_08704
theorem screenA121100Block08448_08704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08448 screenA121100Boundary08704 screenA121100Rows08448_08704 :=
  screenA121100Block08448_08576.append screenA121100Block08576_08704

def screenA121100Rows08192_08704 : List CellEndpoint := screenA121100Rows08192_08448++screenA121100Rows08448_08704
theorem screenA121100Block08192_08704 : GridCertificateBlock screenA121100Parameters screenA121100Boundary08192 screenA121100Boundary08704 screenA121100Rows08192_08704 :=
  screenA121100Block08192_08448.append screenA121100Block08448_08704

end V8.RealModel.ScreenGrid
