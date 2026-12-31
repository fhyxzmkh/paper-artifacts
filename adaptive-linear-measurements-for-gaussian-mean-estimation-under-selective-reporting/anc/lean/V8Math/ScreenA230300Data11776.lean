import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows11776_11808 : List CellEndpoint := [
  ⟨3414288,3706302⟩,
  ⟨3414241,3706259⟩,
  ⟨3414193,3706216⟩,
  ⟨3414146,3706173⟩,
  ⟨3414098,3706130⟩,
  ⟨3414051,3706087⟩,
  ⟨3414003,3706044⟩,
  ⟨3413956,3706001⟩,
  ⟨3413908,3705958⟩,
  ⟨3413861,3705915⟩,
  ⟨3413813,3705872⟩,
  ⟨3413766,3705829⟩,
  ⟨3413718,3705786⟩,
  ⟨3413671,3705743⟩,
  ⟨3413624,3705700⟩,
  ⟨3413576,3705657⟩,
  ⟨3413529,3705614⟩,
  ⟨3413481,3705571⟩,
  ⟨3413434,3705528⟩,
  ⟨3413386,3705485⟩,
  ⟨3413339,3705442⟩,
  ⟨3413291,3705399⟩,
  ⟨3413244,3705356⟩,
  ⟨3413196,3705313⟩,
  ⟨3413149,3705270⟩,
  ⟨3413102,3705228⟩,
  ⟨3413054,3705185⟩,
  ⟨3413007,3705142⟩,
  ⟨3412959,3705099⟩,
  ⟨3412912,3705056⟩,
  ⟨3412864,3705013⟩,
  ⟨3412817,3704970⟩
]

theorem screenA230300Block11776_11808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11776 screenA230300Boundary11808 screenA230300Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11776 screenA230300Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11808_11840 : List CellEndpoint := [
  ⟨3412770,3704927⟩,
  ⟨3412722,3704884⟩,
  ⟨3412675,3704841⟩,
  ⟨3412627,3704798⟩,
  ⟨3412580,3704755⟩,
  ⟨3412533,3704712⟩,
  ⟨3412485,3704669⟩,
  ⟨3412438,3704626⟩,
  ⟨3412390,3704584⟩,
  ⟨3412343,3704541⟩,
  ⟨3412296,3704498⟩,
  ⟨3412248,3704455⟩,
  ⟨3412201,3704412⟩,
  ⟨3412154,3704369⟩,
  ⟨3412106,3704326⟩,
  ⟨3412059,3704283⟩,
  ⟨3412011,3704240⟩,
  ⟨3411964,3704198⟩,
  ⟨3411917,3704155⟩,
  ⟨3411869,3704112⟩,
  ⟨3411822,3704069⟩,
  ⟨3411775,3704026⟩,
  ⟨3411727,3703983⟩,
  ⟨3411680,3703940⟩,
  ⟨3411633,3703897⟩,
  ⟨3411585,3703855⟩,
  ⟨3411538,3703812⟩,
  ⟨3411491,3703769⟩,
  ⟨3411443,3703726⟩,
  ⟨3411396,3703683⟩,
  ⟨3411349,3703640⟩,
  ⟨3411301,3703598⟩
]

theorem screenA230300Block11808_11840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11808 screenA230300Boundary11840 screenA230300Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11808 screenA230300Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11840_11872 : List CellEndpoint := [
  ⟨3411254,3703555⟩,
  ⟨3411207,3703512⟩,
  ⟨3411160,3703469⟩,
  ⟨3411112,3703426⟩,
  ⟨3411065,3703383⟩,
  ⟨3411018,3703341⟩,
  ⟨3410970,3703298⟩,
  ⟨3410923,3703255⟩,
  ⟨3410876,3703212⟩,
  ⟨3410829,3703169⟩,
  ⟨3410781,3703127⟩,
  ⟨3410734,3703084⟩,
  ⟨3410687,3703041⟩,
  ⟨3410639,3702998⟩,
  ⟨3410592,3702955⟩,
  ⟨3410545,3702913⟩,
  ⟨3410498,3702870⟩,
  ⟨3410450,3702827⟩,
  ⟨3410403,3702784⟩,
  ⟨3410356,3702741⟩,
  ⟨3410309,3702699⟩,
  ⟨3410261,3702656⟩,
  ⟨3410214,3702613⟩,
  ⟨3410167,3702570⟩,
  ⟨3410120,3702528⟩,
  ⟨3410072,3702485⟩,
  ⟨3410025,3702442⟩,
  ⟨3409978,3702399⟩,
  ⟨3409931,3702357⟩,
  ⟨3409883,3702314⟩,
  ⟨3409836,3702271⟩,
  ⟨3409789,3702228⟩
]

theorem screenA230300Block11840_11872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11840 screenA230300Boundary11872 screenA230300Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11840 screenA230300Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11872_11904 : List CellEndpoint := [
  ⟨3409742,3702186⟩,
  ⟨3409695,3702143⟩,
  ⟨3409647,3702100⟩,
  ⟨3409600,3702058⟩,
  ⟨3409553,3702015⟩,
  ⟨3409506,3701972⟩,
  ⟨3409459,3701929⟩,
  ⟨3409411,3701887⟩,
  ⟨3409364,3701844⟩,
  ⟨3409317,3701801⟩,
  ⟨3409270,3701759⟩,
  ⟨3409223,3701716⟩,
  ⟨3409175,3701673⟩,
  ⟨3409128,3701630⟩,
  ⟨3409081,3701588⟩,
  ⟨3409034,3701545⟩,
  ⟨3408987,3701502⟩,
  ⟨3408940,3701460⟩,
  ⟨3408892,3701417⟩,
  ⟨3408845,3701374⟩,
  ⟨3408798,3701332⟩,
  ⟨3408751,3701289⟩,
  ⟨3408704,3701246⟩,
  ⟨3408657,3701204⟩,
  ⟨3408609,3701161⟩,
  ⟨3408562,3701118⟩,
  ⟨3408515,3701076⟩,
  ⟨3408468,3701033⟩,
  ⟨3408421,3700991⟩,
  ⟨3408374,3700948⟩,
  ⟨3408327,3700905⟩,
  ⟨3408280,3700863⟩
]

theorem screenA230300Block11872_11904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11872 screenA230300Boundary11904 screenA230300Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11872 screenA230300Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11904_11936 : List CellEndpoint := [
  ⟨3408232,3700820⟩,
  ⟨3408185,3700777⟩,
  ⟨3408138,3700735⟩,
  ⟨3408091,3700692⟩,
  ⟨3408044,3700649⟩,
  ⟨3407997,3700607⟩,
  ⟨3407950,3700564⟩,
  ⟨3407903,3700522⟩,
  ⟨3407856,3700479⟩,
  ⟨3407809,3700436⟩,
  ⟨3407761,3700394⟩,
  ⟨3407714,3700351⟩,
  ⟨3407667,3700309⟩,
  ⟨3407620,3700266⟩,
  ⟨3407573,3700223⟩,
  ⟨3407526,3700181⟩,
  ⟨3407479,3700138⟩,
  ⟨3407432,3700096⟩,
  ⟨3407385,3700053⟩,
  ⟨3407338,3700011⟩,
  ⟨3407291,3699968⟩,
  ⟨3407244,3699925⟩,
  ⟨3407197,3699883⟩,
  ⟨3407150,3699840⟩,
  ⟨3407103,3699798⟩,
  ⟨3407055,3699755⟩,
  ⟨3407008,3699713⟩,
  ⟨3406961,3699670⟩,
  ⟨3406914,3699628⟩,
  ⟨3406867,3699585⟩,
  ⟨3406820,3699543⟩,
  ⟨3406773,3699500⟩
]

theorem screenA230300Block11904_11936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11904 screenA230300Boundary11936 screenA230300Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11904 screenA230300Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11936_11968 : List CellEndpoint := [
  ⟨3406726,3699457⟩,
  ⟨3406679,3699415⟩,
  ⟨3406632,3699372⟩,
  ⟨3406585,3699330⟩,
  ⟨3406538,3699287⟩,
  ⟨3406491,3699245⟩,
  ⟨3406444,3699202⟩,
  ⟨3406397,3699160⟩,
  ⟨3406350,3699117⟩,
  ⟨3406303,3699075⟩,
  ⟨3406256,3699032⟩,
  ⟨3406209,3698990⟩,
  ⟨3406162,3698947⟩,
  ⟨3406115,3698905⟩,
  ⟨3406068,3698862⟩,
  ⟨3406021,3698820⟩,
  ⟨3405974,3698777⟩,
  ⟨3405928,3698735⟩,
  ⟨3405881,3698692⟩,
  ⟨3405834,3698650⟩,
  ⟨3405787,3698608⟩,
  ⟨3405740,3698565⟩,
  ⟨3405693,3698523⟩,
  ⟨3405646,3698480⟩,
  ⟨3405599,3698438⟩,
  ⟨3405552,3698395⟩,
  ⟨3405505,3698353⟩,
  ⟨3405458,3698310⟩,
  ⟨3405411,3698268⟩,
  ⟨3405364,3698225⟩,
  ⟨3405317,3698183⟩,
  ⟨3405270,3698141⟩
]

theorem screenA230300Block11936_11968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11936 screenA230300Boundary11968 screenA230300Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11936 screenA230300Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11968_12000 : List CellEndpoint := [
  ⟨3405223,3698098⟩,
  ⟨3405177,3698056⟩,
  ⟨3405130,3698013⟩,
  ⟨3405083,3697971⟩,
  ⟨3405036,3697928⟩,
  ⟨3404989,3697886⟩,
  ⟨3404942,3697844⟩,
  ⟨3404895,3697801⟩,
  ⟨3404848,3697759⟩,
  ⟨3404801,3697716⟩,
  ⟨3404754,3697674⟩,
  ⟨3404708,3697632⟩,
  ⟨3404661,3697589⟩,
  ⟨3404614,3697547⟩,
  ⟨3404567,3697504⟩,
  ⟨3404520,3697462⟩,
  ⟨3404473,3697420⟩,
  ⟨3404426,3697377⟩,
  ⟨3404379,3697335⟩,
  ⟨3404333,3697293⟩,
  ⟨3404286,3697250⟩,
  ⟨3404239,3697208⟩,
  ⟨3404192,3697165⟩,
  ⟨3404145,3697123⟩,
  ⟨3404098,3697081⟩,
  ⟨3404052,3697038⟩,
  ⟨3404005,3696996⟩,
  ⟨3403958,3696954⟩,
  ⟨3403911,3696911⟩,
  ⟨3403864,3696869⟩,
  ⟨3403817,3696827⟩,
  ⟨3403771,3696784⟩
]

theorem screenA230300Block11968_12000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11968 screenA230300Boundary12000 screenA230300Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 11968 screenA230300Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12000_12032 : List CellEndpoint := [
  ⟨3403724,3696742⟩,
  ⟨3403677,3696700⟩,
  ⟨3403630,3696657⟩,
  ⟨3403583,3696615⟩,
  ⟨3403537,3696573⟩,
  ⟨3403490,3696530⟩,
  ⟨3403443,3696488⟩,
  ⟨3403396,3696446⟩,
  ⟨3403349,3696403⟩,
  ⟨3403303,3696361⟩,
  ⟨3403256,3696319⟩,
  ⟨3403209,3696277⟩,
  ⟨3403162,3696234⟩,
  ⟨3403115,3696192⟩,
  ⟨3403069,3696150⟩,
  ⟨3403022,3696107⟩,
  ⟨3402975,3696065⟩,
  ⟨3402928,3696023⟩,
  ⟨3402881,3695981⟩,
  ⟨3402835,3695938⟩,
  ⟨3402788,3695896⟩,
  ⟨3402741,3695854⟩,
  ⟨3402694,3695812⟩,
  ⟨3402648,3695769⟩,
  ⟨3402601,3695727⟩,
  ⟨3402554,3695685⟩,
  ⟨3402507,3695642⟩,
  ⟨3402461,3695600⟩,
  ⟨3402414,3695558⟩,
  ⟨3402367,3695516⟩,
  ⟨3402320,3695474⟩,
  ⟨3402274,3695431⟩
]

theorem screenA230300Block12000_12032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12000 screenA230300Boundary12032 screenA230300Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12000 screenA230300Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12032_12064 : List CellEndpoint := [
  ⟨3402227,3695389⟩,
  ⟨3402180,3695347⟩,
  ⟨3402133,3695305⟩,
  ⟨3402087,3695262⟩,
  ⟨3402040,3695220⟩,
  ⟨3401993,3695178⟩,
  ⟨3401947,3695136⟩,
  ⟨3401900,3695094⟩,
  ⟨3401853,3695051⟩,
  ⟨3401807,3695009⟩,
  ⟨3401760,3694967⟩,
  ⟨3401713,3694925⟩,
  ⟨3401666,3694883⟩,
  ⟨3401620,3694840⟩,
  ⟨3401573,3694798⟩,
  ⟨3401526,3694756⟩,
  ⟨3401480,3694714⟩,
  ⟨3401433,3694672⟩,
  ⟨3401386,3694629⟩,
  ⟨3401340,3694587⟩,
  ⟨3401293,3694545⟩,
  ⟨3401246,3694503⟩,
  ⟨3401200,3694461⟩,
  ⟨3401153,3694419⟩,
  ⟨3401106,3694376⟩,
  ⟨3401060,3694334⟩,
  ⟨3401013,3694292⟩,
  ⟨3400966,3694250⟩,
  ⟨3400920,3694208⟩,
  ⟨3400873,3694166⟩,
  ⟨3400827,3694124⟩,
  ⟨3400780,3694081⟩
]

theorem screenA230300Block12032_12064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12032 screenA230300Boundary12064 screenA230300Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12032 screenA230300Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12064_12096 : List CellEndpoint := [
  ⟨3400733,3694039⟩,
  ⟨3400687,3693997⟩,
  ⟨3400640,3693955⟩,
  ⟨3400593,3693913⟩,
  ⟨3400547,3693871⟩,
  ⟨3400500,3693829⟩,
  ⟨3400453,3693787⟩,
  ⟨3400407,3693744⟩,
  ⟨3400360,3693702⟩,
  ⟨3400314,3693660⟩,
  ⟨3400267,3693618⟩,
  ⟨3400220,3693576⟩,
  ⟨3400174,3693534⟩,
  ⟨3400127,3693492⟩,
  ⟨3400081,3693450⟩,
  ⟨3400034,3693408⟩,
  ⟨3399988,3693366⟩,
  ⟨3399941,3693323⟩,
  ⟨3399894,3693281⟩,
  ⟨3399848,3693239⟩,
  ⟨3399801,3693197⟩,
  ⟨3399755,3693155⟩,
  ⟨3399708,3693113⟩,
  ⟨3399662,3693071⟩,
  ⟨3399615,3693029⟩,
  ⟨3399568,3692987⟩,
  ⟨3399522,3692945⟩,
  ⟨3399475,3692903⟩,
  ⟨3399429,3692861⟩,
  ⟨3399382,3692819⟩,
  ⟨3399336,3692777⟩,
  ⟨3399289,3692735⟩
]

theorem screenA230300Block12064_12096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12064 screenA230300Boundary12096 screenA230300Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12064 screenA230300Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12096_12128 : List CellEndpoint := [
  ⟨3399243,3692693⟩,
  ⟨3399196,3692651⟩,
  ⟨3399150,3692609⟩,
  ⟨3399103,3692566⟩,
  ⟨3399057,3692524⟩,
  ⟨3399010,3692482⟩,
  ⟨3398963,3692440⟩,
  ⟨3398917,3692398⟩,
  ⟨3398870,3692356⟩,
  ⟨3398824,3692314⟩,
  ⟨3398777,3692272⟩,
  ⟨3398731,3692230⟩,
  ⟨3398684,3692188⟩,
  ⟨3398638,3692146⟩,
  ⟨3398591,3692104⟩,
  ⟨3398545,3692062⟩,
  ⟨3398499,3692020⟩,
  ⟨3398452,3691978⟩,
  ⟨3398406,3691936⟩,
  ⟨3398359,3691894⟩,
  ⟨3398313,3691852⟩,
  ⟨3398266,3691811⟩,
  ⟨3398220,3691769⟩,
  ⟨3398173,3691727⟩,
  ⟨3398127,3691685⟩,
  ⟨3398080,3691643⟩,
  ⟨3398034,3691601⟩,
  ⟨3397987,3691559⟩,
  ⟨3397941,3691517⟩,
  ⟨3397895,3691475⟩,
  ⟨3397848,3691433⟩,
  ⟨3397802,3691391⟩
]

theorem screenA230300Block12096_12128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12096 screenA230300Boundary12128 screenA230300Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12096 screenA230300Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12128_12160 : List CellEndpoint := [
  ⟨3397755,3691349⟩,
  ⟨3397709,3691307⟩,
  ⟨3397662,3691265⟩,
  ⟨3397616,3691223⟩,
  ⟨3397569,3691181⟩,
  ⟨3397523,3691139⟩,
  ⟨3397477,3691097⟩,
  ⟨3397430,3691056⟩,
  ⟨3397384,3691014⟩,
  ⟨3397337,3690972⟩,
  ⟨3397291,3690930⟩,
  ⟨3397245,3690888⟩,
  ⟨3397198,3690846⟩,
  ⟨3397152,3690804⟩,
  ⟨3397105,3690762⟩,
  ⟨3397059,3690720⟩,
  ⟨3397013,3690678⟩,
  ⟨3396966,3690637⟩,
  ⟨3396920,3690595⟩,
  ⟨3396873,3690553⟩,
  ⟨3396827,3690511⟩,
  ⟨3396781,3690469⟩,
  ⟨3396734,3690427⟩,
  ⟨3396688,3690385⟩,
  ⟨3396642,3690343⟩,
  ⟨3396595,3690302⟩,
  ⟨3396549,3690260⟩,
  ⟨3396502,3690218⟩,
  ⟨3396456,3690176⟩,
  ⟨3396410,3690134⟩,
  ⟨3396363,3690092⟩,
  ⟨3396317,3690050⟩
]

theorem screenA230300Block12128_12160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12128 screenA230300Boundary12160 screenA230300Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12128 screenA230300Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12160_12192 : List CellEndpoint := [
  ⟨3396271,3690009⟩,
  ⟨3396224,3689967⟩,
  ⟨3396178,3689925⟩,
  ⟨3396132,3689883⟩,
  ⟨3396085,3689841⟩,
  ⟨3396039,3689799⟩,
  ⟨3395993,3689758⟩,
  ⟨3395946,3689716⟩,
  ⟨3395900,3689674⟩,
  ⟨3395854,3689632⟩,
  ⟨3395807,3689590⟩,
  ⟨3395761,3689549⟩,
  ⟨3395715,3689507⟩,
  ⟨3395668,3689465⟩,
  ⟨3395622,3689423⟩,
  ⟨3395576,3689381⟩,
  ⟨3395530,3689340⟩,
  ⟨3395483,3689298⟩,
  ⟨3395437,3689256⟩,
  ⟨3395391,3689214⟩,
  ⟨3395344,3689172⟩,
  ⟨3395298,3689131⟩,
  ⟨3395252,3689089⟩,
  ⟨3395206,3689047⟩,
  ⟨3395159,3689005⟩,
  ⟨3395113,3688964⟩,
  ⟨3395067,3688922⟩,
  ⟨3395020,3688880⟩,
  ⟨3394974,3688838⟩,
  ⟨3394928,3688796⟩,
  ⟨3394882,3688755⟩,
  ⟨3394835,3688713⟩
]

theorem screenA230300Block12160_12192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12160 screenA230300Boundary12192 screenA230300Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12160 screenA230300Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12192_12224 : List CellEndpoint := [
  ⟨3394789,3688671⟩,
  ⟨3394743,3688630⟩,
  ⟨3394697,3688588⟩,
  ⟨3394650,3688546⟩,
  ⟨3394604,3688504⟩,
  ⟨3394558,3688463⟩,
  ⟨3394512,3688421⟩,
  ⟨3394465,3688379⟩,
  ⟨3394419,3688337⟩,
  ⟨3394373,3688296⟩,
  ⟨3394327,3688254⟩,
  ⟨3394281,3688212⟩,
  ⟨3394234,3688171⟩,
  ⟨3394188,3688129⟩,
  ⟨3394142,3688087⟩,
  ⟨3394096,3688045⟩,
  ⟨3394049,3688004⟩,
  ⟨3394003,3687962⟩,
  ⟨3393957,3687920⟩,
  ⟨3393911,3687879⟩,
  ⟨3393865,3687837⟩,
  ⟨3393819,3687795⟩,
  ⟨3393772,3687754⟩,
  ⟨3393726,3687712⟩,
  ⟨3393680,3687670⟩,
  ⟨3393634,3687629⟩,
  ⟨3393588,3687587⟩,
  ⟨3393541,3687545⟩,
  ⟨3393495,3687504⟩,
  ⟨3393449,3687462⟩,
  ⟨3393403,3687420⟩,
  ⟨3393357,3687379⟩
]

theorem screenA230300Block12192_12224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12192 screenA230300Boundary12224 screenA230300Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12192 screenA230300Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12224_12256 : List CellEndpoint := [
  ⟨3393311,3687337⟩,
  ⟨3393265,3687295⟩,
  ⟨3393218,3687254⟩,
  ⟨3393172,3687212⟩,
  ⟨3393126,3687170⟩,
  ⟨3393080,3687129⟩,
  ⟨3393034,3687087⟩,
  ⟨3392988,3687046⟩,
  ⟨3392942,3687004⟩,
  ⟨3392895,3686962⟩,
  ⟨3392849,3686921⟩,
  ⟨3392803,3686879⟩,
  ⟨3392757,3686837⟩,
  ⟨3392711,3686796⟩,
  ⟨3392665,3686754⟩,
  ⟨3392619,3686713⟩,
  ⟨3392573,3686671⟩,
  ⟨3392526,3686629⟩,
  ⟨3392480,3686588⟩,
  ⟨3392434,3686546⟩,
  ⟨3392388,3686505⟩,
  ⟨3392342,3686463⟩,
  ⟨3392296,3686421⟩,
  ⟨3392250,3686380⟩,
  ⟨3392204,3686338⟩,
  ⟨3392158,3686297⟩,
  ⟨3392112,3686255⟩,
  ⟨3392066,3686214⟩,
  ⟨3392020,3686172⟩,
  ⟨3391973,3686130⟩,
  ⟨3391927,3686089⟩,
  ⟨3391881,3686047⟩
]

theorem screenA230300Block12224_12256 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12224 screenA230300Boundary12256 screenA230300Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12224 screenA230300Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows12256_12288 : List CellEndpoint := [
  ⟨3391835,3686006⟩,
  ⟨3391789,3685964⟩,
  ⟨3391743,3685923⟩,
  ⟨3391697,3685881⟩,
  ⟨3391651,3685840⟩,
  ⟨3391605,3685798⟩,
  ⟨3391559,3685757⟩,
  ⟨3391513,3685715⟩,
  ⟨3391467,3685673⟩,
  ⟨3391421,3685632⟩,
  ⟨3391375,3685590⟩,
  ⟨3391329,3685549⟩,
  ⟨3391283,3685507⟩,
  ⟨3391237,3685466⟩,
  ⟨3391191,3685424⟩,
  ⟨3391145,3685383⟩,
  ⟨3391099,3685341⟩,
  ⟨3391053,3685300⟩,
  ⟨3391007,3685258⟩,
  ⟨3390961,3685217⟩,
  ⟨3390915,3685175⟩,
  ⟨3390869,3685134⟩,
  ⟨3390823,3685092⟩,
  ⟨3390777,3685051⟩,
  ⟨3390731,3685009⟩,
  ⟨3390685,3684968⟩,
  ⟨3390639,3684926⟩,
  ⟨3390593,3684885⟩,
  ⟨3390547,3684843⟩,
  ⟨3390501,3684802⟩,
  ⟨3390455,3684761⟩,
  ⟨3390409,3684719⟩
]

theorem screenA230300Block12256_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12256 screenA230300Boundary12288 screenA230300Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 12256 screenA230300Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows11776_11840 : List CellEndpoint := screenA230300Rows11776_11808++screenA230300Rows11808_11840
theorem screenA230300Block11776_11840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11776 screenA230300Boundary11840 screenA230300Rows11776_11840 :=
  screenA230300Block11776_11808.append screenA230300Block11808_11840

def screenA230300Rows11840_11904 : List CellEndpoint := screenA230300Rows11840_11872++screenA230300Rows11872_11904
theorem screenA230300Block11840_11904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11840 screenA230300Boundary11904 screenA230300Rows11840_11904 :=
  screenA230300Block11840_11872.append screenA230300Block11872_11904

def screenA230300Rows11776_11904 : List CellEndpoint := screenA230300Rows11776_11840++screenA230300Rows11840_11904
theorem screenA230300Block11776_11904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11776 screenA230300Boundary11904 screenA230300Rows11776_11904 :=
  screenA230300Block11776_11840.append screenA230300Block11840_11904

def screenA230300Rows11904_11968 : List CellEndpoint := screenA230300Rows11904_11936++screenA230300Rows11936_11968
theorem screenA230300Block11904_11968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11904 screenA230300Boundary11968 screenA230300Rows11904_11968 :=
  screenA230300Block11904_11936.append screenA230300Block11936_11968

def screenA230300Rows11968_12032 : List CellEndpoint := screenA230300Rows11968_12000++screenA230300Rows12000_12032
theorem screenA230300Block11968_12032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11968 screenA230300Boundary12032 screenA230300Rows11968_12032 :=
  screenA230300Block11968_12000.append screenA230300Block12000_12032

def screenA230300Rows11904_12032 : List CellEndpoint := screenA230300Rows11904_11968++screenA230300Rows11968_12032
theorem screenA230300Block11904_12032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11904 screenA230300Boundary12032 screenA230300Rows11904_12032 :=
  screenA230300Block11904_11968.append screenA230300Block11968_12032

def screenA230300Rows11776_12032 : List CellEndpoint := screenA230300Rows11776_11904++screenA230300Rows11904_12032
theorem screenA230300Block11776_12032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11776 screenA230300Boundary12032 screenA230300Rows11776_12032 :=
  screenA230300Block11776_11904.append screenA230300Block11904_12032

def screenA230300Rows12032_12096 : List CellEndpoint := screenA230300Rows12032_12064++screenA230300Rows12064_12096
theorem screenA230300Block12032_12096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12032 screenA230300Boundary12096 screenA230300Rows12032_12096 :=
  screenA230300Block12032_12064.append screenA230300Block12064_12096

def screenA230300Rows12096_12160 : List CellEndpoint := screenA230300Rows12096_12128++screenA230300Rows12128_12160
theorem screenA230300Block12096_12160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12096 screenA230300Boundary12160 screenA230300Rows12096_12160 :=
  screenA230300Block12096_12128.append screenA230300Block12128_12160

def screenA230300Rows12032_12160 : List CellEndpoint := screenA230300Rows12032_12096++screenA230300Rows12096_12160
theorem screenA230300Block12032_12160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12032 screenA230300Boundary12160 screenA230300Rows12032_12160 :=
  screenA230300Block12032_12096.append screenA230300Block12096_12160

def screenA230300Rows12160_12224 : List CellEndpoint := screenA230300Rows12160_12192++screenA230300Rows12192_12224
theorem screenA230300Block12160_12224 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12160 screenA230300Boundary12224 screenA230300Rows12160_12224 :=
  screenA230300Block12160_12192.append screenA230300Block12192_12224

def screenA230300Rows12224_12288 : List CellEndpoint := screenA230300Rows12224_12256++screenA230300Rows12256_12288
theorem screenA230300Block12224_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12224 screenA230300Boundary12288 screenA230300Rows12224_12288 :=
  screenA230300Block12224_12256.append screenA230300Block12256_12288

def screenA230300Rows12160_12288 : List CellEndpoint := screenA230300Rows12160_12224++screenA230300Rows12224_12288
theorem screenA230300Block12160_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12160 screenA230300Boundary12288 screenA230300Rows12160_12288 :=
  screenA230300Block12160_12224.append screenA230300Block12224_12288

def screenA230300Rows12032_12288 : List CellEndpoint := screenA230300Rows12032_12160++screenA230300Rows12160_12288
theorem screenA230300Block12032_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary12032 screenA230300Boundary12288 screenA230300Rows12032_12288 :=
  screenA230300Block12032_12160.append screenA230300Block12160_12288

def screenA230300Rows11776_12288 : List CellEndpoint := screenA230300Rows11776_12032++screenA230300Rows12032_12288
theorem screenA230300Block11776_12288 : GridCertificateBlock screenA230300Parameters screenA230300Boundary11776 screenA230300Boundary12288 screenA230300Rows11776_12288 :=
  screenA230300Block11776_12032.append screenA230300Block12032_12288

end V8.RealModel.ScreenGrid
