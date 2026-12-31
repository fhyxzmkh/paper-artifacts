import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows07168_07200 : List CellEndpoint := [
  ⟨3534248,3815369⟩,
  ⟨3534174,3815300⟩,
  ⟨3534100,3815231⟩,
  ⟨3534026,3815162⟩,
  ⟨3533951,3815093⟩,
  ⟨3533877,3815024⟩,
  ⟨3533803,3814955⟩,
  ⟨3533729,3814887⟩,
  ⟨3533655,3814818⟩,
  ⟨3533581,3814749⟩,
  ⟨3533507,3814680⟩,
  ⟨3533433,3814611⟩,
  ⟨3533359,3814543⟩,
  ⟨3533285,3814474⟩,
  ⟨3533211,3814405⟩,
  ⟨3533136,3814336⟩,
  ⟨3533062,3814267⟩,
  ⟨3532988,3814199⟩,
  ⟨3532914,3814130⟩,
  ⟨3532840,3814061⟩,
  ⟨3532766,3813993⟩,
  ⟨3532692,3813924⟩,
  ⟨3532618,3813855⟩,
  ⟨3532544,3813786⟩,
  ⟨3532470,3813718⟩,
  ⟨3532396,3813649⟩,
  ⟨3532323,3813580⟩,
  ⟨3532249,3813512⟩,
  ⟨3532175,3813443⟩,
  ⟨3532101,3813374⟩,
  ⟨3532027,3813306⟩,
  ⟨3531953,3813237⟩
]

theorem screenA135500Block07168_07200 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary07200 screenA135500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7168 screenA135500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07200_07232 : List CellEndpoint := [
  ⟨3531879,3813168⟩,
  ⟨3531805,3813100⟩,
  ⟨3531731,3813031⟩,
  ⟨3531657,3812963⟩,
  ⟨3531584,3812894⟩,
  ⟨3531510,3812825⟩,
  ⟨3531436,3812757⟩,
  ⟨3531362,3812688⟩,
  ⟨3531288,3812620⟩,
  ⟨3531214,3812551⟩,
  ⟨3531141,3812483⟩,
  ⟨3531067,3812414⟩,
  ⟨3530993,3812346⟩,
  ⟨3530919,3812277⟩,
  ⟨3530845,3812208⟩,
  ⟨3530772,3812140⟩,
  ⟨3530698,3812071⟩,
  ⟨3530624,3812003⟩,
  ⟨3530550,3811935⟩,
  ⟨3530477,3811866⟩,
  ⟨3530403,3811798⟩,
  ⟨3530329,3811729⟩,
  ⟨3530255,3811661⟩,
  ⟨3530182,3811592⟩,
  ⟨3530108,3811524⟩,
  ⟨3530034,3811455⟩,
  ⟨3529961,3811387⟩,
  ⟨3529887,3811319⟩,
  ⟨3529813,3811250⟩,
  ⟨3529740,3811182⟩,
  ⟨3529666,3811113⟩,
  ⟨3529592,3811045⟩
]

theorem screenA135500Block07200_07232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07200 screenA135500Boundary07232 screenA135500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7200 screenA135500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07232_07264 : List CellEndpoint := [
  ⟨3529519,3810977⟩,
  ⟨3529445,3810908⟩,
  ⟨3529372,3810840⟩,
  ⟨3529298,3810772⟩,
  ⟨3529224,3810703⟩,
  ⟨3529151,3810635⟩,
  ⟨3529077,3810567⟩,
  ⟨3529004,3810498⟩,
  ⟨3528930,3810430⟩,
  ⟨3528857,3810362⟩,
  ⟨3528783,3810294⟩,
  ⟨3528710,3810225⟩,
  ⟨3528636,3810157⟩,
  ⟨3528563,3810089⟩,
  ⟨3528489,3810021⟩,
  ⟨3528416,3809952⟩,
  ⟨3528342,3809884⟩,
  ⟨3528269,3809816⟩,
  ⟨3528195,3809748⟩,
  ⟨3528122,3809679⟩,
  ⟨3528048,3809611⟩,
  ⟨3527975,3809543⟩,
  ⟨3527901,3809475⟩,
  ⟨3527828,3809407⟩,
  ⟨3527754,3809339⟩,
  ⟨3527681,3809270⟩,
  ⟨3527608,3809202⟩,
  ⟨3527534,3809134⟩,
  ⟨3527461,3809066⟩,
  ⟨3527388,3808998⟩,
  ⟨3527314,3808930⟩,
  ⟨3527241,3808862⟩
]

theorem screenA135500Block07232_07264 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07232 screenA135500Boundary07264 screenA135500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7232 screenA135500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07264_07296 : List CellEndpoint := [
  ⟨3527167,3808794⟩,
  ⟨3527094,3808726⟩,
  ⟨3527021,3808657⟩,
  ⟨3526947,3808589⟩,
  ⟨3526874,3808521⟩,
  ⟨3526801,3808453⟩,
  ⟨3526728,3808385⟩,
  ⟨3526654,3808317⟩,
  ⟨3526581,3808249⟩,
  ⟨3526508,3808181⟩,
  ⟨3526434,3808113⟩,
  ⟨3526361,3808045⟩,
  ⟨3526288,3807977⟩,
  ⟨3526215,3807909⟩,
  ⟨3526141,3807841⟩,
  ⟨3526068,3807773⟩,
  ⟨3525995,3807705⟩,
  ⟨3525922,3807637⟩,
  ⟨3525849,3807569⟩,
  ⟨3525775,3807501⟩,
  ⟨3525702,3807433⟩,
  ⟨3525629,3807366⟩,
  ⟨3525556,3807298⟩,
  ⟨3525483,3807230⟩,
  ⟨3525410,3807162⟩,
  ⟨3525336,3807094⟩,
  ⟨3525263,3807026⟩,
  ⟨3525190,3806958⟩,
  ⟨3525117,3806890⟩,
  ⟨3525044,3806823⟩,
  ⟨3524971,3806755⟩,
  ⟨3524898,3806687⟩
]

theorem screenA135500Block07264_07296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07264 screenA135500Boundary07296 screenA135500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7264 screenA135500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07296_07328 : List CellEndpoint := [
  ⟨3524825,3806619⟩,
  ⟨3524752,3806551⟩,
  ⟨3524679,3806483⟩,
  ⟨3524606,3806416⟩,
  ⟨3524532,3806348⟩,
  ⟨3524459,3806280⟩,
  ⟨3524386,3806212⟩,
  ⟨3524313,3806144⟩,
  ⟨3524240,3806077⟩,
  ⟨3524167,3806009⟩,
  ⟨3524094,3805941⟩,
  ⟨3524021,3805873⟩,
  ⟨3523948,3805806⟩,
  ⟨3523875,3805738⟩,
  ⟨3523802,3805670⟩,
  ⟨3523730,3805603⟩,
  ⟨3523657,3805535⟩,
  ⟨3523584,3805467⟩,
  ⟨3523511,3805399⟩,
  ⟨3523438,3805332⟩,
  ⟨3523365,3805264⟩,
  ⟨3523292,3805196⟩,
  ⟨3523219,3805129⟩,
  ⟨3523146,3805061⟩,
  ⟨3523073,3804994⟩,
  ⟨3523000,3804926⟩,
  ⟨3522928,3804858⟩,
  ⟨3522855,3804791⟩,
  ⟨3522782,3804723⟩,
  ⟨3522709,3804656⟩,
  ⟨3522636,3804588⟩,
  ⟨3522563,3804520⟩
]

theorem screenA135500Block07296_07328 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07296 screenA135500Boundary07328 screenA135500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7296 screenA135500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07328_07360 : List CellEndpoint := [
  ⟨3522491,3804453⟩,
  ⟨3522418,3804385⟩,
  ⟨3522345,3804318⟩,
  ⟨3522272,3804250⟩,
  ⟨3522199,3804183⟩,
  ⟨3522127,3804115⟩,
  ⟨3522054,3804048⟩,
  ⟨3521981,3803980⟩,
  ⟨3521908,3803913⟩,
  ⟨3521836,3803845⟩,
  ⟨3521763,3803778⟩,
  ⟨3521690,3803710⟩,
  ⟨3521617,3803643⟩,
  ⟨3521545,3803575⟩,
  ⟨3521472,3803508⟩,
  ⟨3521399,3803440⟩,
  ⟨3521327,3803373⟩,
  ⟨3521254,3803305⟩,
  ⟨3521181,3803238⟩,
  ⟨3521109,3803171⟩,
  ⟨3521036,3803103⟩,
  ⟨3520963,3803036⟩,
  ⟨3520891,3802968⟩,
  ⟨3520818,3802901⟩,
  ⟨3520745,3802834⟩,
  ⟨3520673,3802766⟩,
  ⟨3520600,3802699⟩,
  ⟨3520528,3802632⟩,
  ⟨3520455,3802564⟩,
  ⟨3520383,3802497⟩,
  ⟨3520310,3802430⟩,
  ⟨3520237,3802362⟩
]

theorem screenA135500Block07328_07360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07328 screenA135500Boundary07360 screenA135500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7328 screenA135500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07360_07392 : List CellEndpoint := [
  ⟨3520165,3802295⟩,
  ⟨3520092,3802228⟩,
  ⟨3520020,3802160⟩,
  ⟨3519947,3802093⟩,
  ⟨3519875,3802026⟩,
  ⟨3519802,3801958⟩,
  ⟨3519730,3801891⟩,
  ⟨3519657,3801824⟩,
  ⟨3519585,3801757⟩,
  ⟨3519512,3801689⟩,
  ⟨3519440,3801622⟩,
  ⟨3519367,3801555⟩,
  ⟨3519295,3801488⟩,
  ⟨3519222,3801421⟩,
  ⟨3519150,3801353⟩,
  ⟨3519078,3801286⟩,
  ⟨3519005,3801219⟩,
  ⟨3518933,3801152⟩,
  ⟨3518860,3801085⟩,
  ⟨3518788,3801018⟩,
  ⟨3518716,3800950⟩,
  ⟨3518643,3800883⟩,
  ⟨3518571,3800816⟩,
  ⟨3518498,3800749⟩,
  ⟨3518426,3800682⟩,
  ⟨3518354,3800615⟩,
  ⟨3518281,3800548⟩,
  ⟨3518209,3800481⟩,
  ⟨3518137,3800414⟩,
  ⟨3518064,3800346⟩,
  ⟨3517992,3800279⟩,
  ⟨3517920,3800212⟩
]

theorem screenA135500Block07360_07392 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07360 screenA135500Boundary07392 screenA135500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7360 screenA135500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07392_07424 : List CellEndpoint := [
  ⟨3517848,3800145⟩,
  ⟨3517775,3800078⟩,
  ⟨3517703,3800011⟩,
  ⟨3517631,3799944⟩,
  ⟨3517559,3799877⟩,
  ⟨3517486,3799810⟩,
  ⟨3517414,3799743⟩,
  ⟨3517342,3799676⟩,
  ⟨3517270,3799609⟩,
  ⟨3517197,3799542⟩,
  ⟨3517125,3799475⟩,
  ⟨3517053,3799408⟩,
  ⟨3516981,3799341⟩,
  ⟨3516909,3799274⟩,
  ⟨3516836,3799207⟩,
  ⟨3516764,3799140⟩,
  ⟨3516692,3799074⟩,
  ⟨3516620,3799007⟩,
  ⟨3516548,3798940⟩,
  ⟨3516476,3798873⟩,
  ⟨3516404,3798806⟩,
  ⟨3516331,3798739⟩,
  ⟨3516259,3798672⟩,
  ⟨3516187,3798605⟩,
  ⟨3516115,3798538⟩,
  ⟨3516043,3798472⟩,
  ⟨3515971,3798405⟩,
  ⟨3515899,3798338⟩,
  ⟨3515827,3798271⟩,
  ⟨3515755,3798204⟩,
  ⟨3515683,3798137⟩,
  ⟨3515611,3798071⟩
]

theorem screenA135500Block07392_07424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07392 screenA135500Boundary07424 screenA135500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7392 screenA135500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07424_07456 : List CellEndpoint := [
  ⟨3515539,3798004⟩,
  ⟨3515467,3797937⟩,
  ⟨3515395,3797870⟩,
  ⟨3515323,3797804⟩,
  ⟨3515251,3797737⟩,
  ⟨3515179,3797670⟩,
  ⟨3515107,3797603⟩,
  ⟨3515035,3797537⟩,
  ⟨3514963,3797470⟩,
  ⟨3514891,3797403⟩,
  ⟨3514819,3797336⟩,
  ⟨3514747,3797270⟩,
  ⟨3514675,3797203⟩,
  ⟨3514603,3797136⟩,
  ⟨3514531,3797070⟩,
  ⟨3514459,3797003⟩,
  ⟨3514387,3796936⟩,
  ⟨3514316,3796870⟩,
  ⟨3514244,3796803⟩,
  ⟨3514172,3796736⟩,
  ⟨3514100,3796670⟩,
  ⟨3514028,3796603⟩,
  ⟨3513956,3796536⟩,
  ⟨3513884,3796470⟩,
  ⟨3513813,3796403⟩,
  ⟨3513741,3796337⟩,
  ⟨3513669,3796270⟩,
  ⟨3513597,3796203⟩,
  ⟨3513525,3796137⟩,
  ⟨3513453,3796070⟩,
  ⟨3513382,3796004⟩,
  ⟨3513310,3795937⟩
]

theorem screenA135500Block07424_07456 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07424 screenA135500Boundary07456 screenA135500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7424 screenA135500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07456_07488 : List CellEndpoint := [
  ⟨3513238,3795871⟩,
  ⟨3513166,3795804⟩,
  ⟨3513095,3795738⟩,
  ⟨3513023,3795671⟩,
  ⟨3512951,3795605⟩,
  ⟨3512879,3795538⟩,
  ⟨3512808,3795472⟩,
  ⟨3512736,3795405⟩,
  ⟨3512664,3795339⟩,
  ⟨3512593,3795272⟩,
  ⟨3512521,3795206⟩,
  ⟨3512449,3795139⟩,
  ⟨3512377,3795073⟩,
  ⟨3512306,3795006⟩,
  ⟨3512234,3794940⟩,
  ⟨3512163,3794873⟩,
  ⟨3512091,3794807⟩,
  ⟨3512019,3794741⟩,
  ⟨3511948,3794674⟩,
  ⟨3511876,3794608⟩,
  ⟨3511804,3794541⟩,
  ⟨3511733,3794475⟩,
  ⟨3511661,3794409⟩,
  ⟨3511590,3794342⟩,
  ⟨3511518,3794276⟩,
  ⟨3511447,3794210⟩,
  ⟨3511375,3794143⟩,
  ⟨3511303,3794077⟩,
  ⟨3511232,3794011⟩,
  ⟨3511160,3793944⟩,
  ⟨3511089,3793878⟩,
  ⟨3511017,3793812⟩
]

theorem screenA135500Block07456_07488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07456 screenA135500Boundary07488 screenA135500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7456 screenA135500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07488_07520 : List CellEndpoint := [
  ⟨3510946,3793745⟩,
  ⟨3510874,3793679⟩,
  ⟨3510803,3793613⟩,
  ⟨3510731,3793547⟩,
  ⟨3510660,3793480⟩,
  ⟨3510588,3793414⟩,
  ⟨3510517,3793348⟩,
  ⟨3510445,3793282⟩,
  ⟨3510374,3793215⟩,
  ⟨3510303,3793149⟩,
  ⟨3510231,3793083⟩,
  ⟨3510160,3793017⟩,
  ⟨3510088,3792951⟩,
  ⟨3510017,3792884⟩,
  ⟨3509945,3792818⟩,
  ⟨3509874,3792752⟩,
  ⟨3509803,3792686⟩,
  ⟨3509731,3792620⟩,
  ⟨3509660,3792554⟩,
  ⟨3509589,3792487⟩,
  ⟨3509517,3792421⟩,
  ⟨3509446,3792355⟩,
  ⟨3509375,3792289⟩,
  ⟨3509303,3792223⟩,
  ⟨3509232,3792157⟩,
  ⟨3509161,3792091⟩,
  ⟨3509089,3792025⟩,
  ⟨3509018,3791959⟩,
  ⟨3508947,3791892⟩,
  ⟨3508875,3791826⟩,
  ⟨3508804,3791760⟩,
  ⟨3508733,3791694⟩
]

theorem screenA135500Block07488_07520 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07488 screenA135500Boundary07520 screenA135500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7488 screenA135500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07520_07552 : List CellEndpoint := [
  ⟨3508662,3791628⟩,
  ⟨3508590,3791562⟩,
  ⟨3508519,3791496⟩,
  ⟨3508448,3791430⟩,
  ⟨3508377,3791364⟩,
  ⟨3508305,3791298⟩,
  ⟨3508234,3791232⟩,
  ⟨3508163,3791166⟩,
  ⟨3508092,3791100⟩,
  ⟨3508021,3791034⟩,
  ⟨3507949,3790968⟩,
  ⟨3507878,3790902⟩,
  ⟨3507807,3790836⟩,
  ⟨3507736,3790770⟩,
  ⟨3507665,3790704⟩,
  ⟨3507594,3790639⟩,
  ⟨3507522,3790573⟩,
  ⟨3507451,3790507⟩,
  ⟨3507380,3790441⟩,
  ⟨3507309,3790375⟩,
  ⟨3507238,3790309⟩,
  ⟨3507167,3790243⟩,
  ⟨3507096,3790177⟩,
  ⟨3507025,3790111⟩,
  ⟨3506954,3790046⟩,
  ⟨3506883,3789980⟩,
  ⟨3506812,3789914⟩,
  ⟨3506740,3789848⟩,
  ⟨3506669,3789782⟩,
  ⟨3506598,3789716⟩,
  ⟨3506527,3789651⟩,
  ⟨3506456,3789585⟩
]

theorem screenA135500Block07520_07552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07520 screenA135500Boundary07552 screenA135500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7520 screenA135500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07552_07584 : List CellEndpoint := [
  ⟨3506385,3789519⟩,
  ⟨3506314,3789453⟩,
  ⟨3506243,3789387⟩,
  ⟨3506172,3789322⟩,
  ⟨3506101,3789256⟩,
  ⟨3506030,3789190⟩,
  ⟨3505959,3789124⟩,
  ⟨3505888,3789059⟩,
  ⟨3505818,3788993⟩,
  ⟨3505747,3788927⟩,
  ⟨3505676,3788861⟩,
  ⟨3505605,3788796⟩,
  ⟨3505534,3788730⟩,
  ⟨3505463,3788664⟩,
  ⟨3505392,3788599⟩,
  ⟨3505321,3788533⟩,
  ⟨3505250,3788467⟩,
  ⟨3505179,3788402⟩,
  ⟨3505108,3788336⟩,
  ⟨3505038,3788270⟩,
  ⟨3504967,3788205⟩,
  ⟨3504896,3788139⟩,
  ⟨3504825,3788073⟩,
  ⟨3504754,3788008⟩,
  ⟨3504683,3787942⟩,
  ⟨3504613,3787877⟩,
  ⟨3504542,3787811⟩,
  ⟨3504471,3787745⟩,
  ⟨3504400,3787680⟩,
  ⟨3504329,3787614⟩,
  ⟨3504259,3787549⟩,
  ⟨3504188,3787483⟩
]

theorem screenA135500Block07552_07584 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07552 screenA135500Boundary07584 screenA135500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7552 screenA135500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07584_07616 : List CellEndpoint := [
  ⟨3504117,3787418⟩,
  ⟨3504046,3787352⟩,
  ⟨3503976,3787287⟩,
  ⟨3503905,3787221⟩,
  ⟨3503834,3787156⟩,
  ⟨3503764,3787090⟩,
  ⟨3503693,3787025⟩,
  ⟨3503622,3786959⟩,
  ⟨3503551,3786894⟩,
  ⟨3503481,3786828⟩,
  ⟨3503410,3786763⟩,
  ⟨3503339,3786697⟩,
  ⟨3503269,3786632⟩,
  ⟨3503198,3786566⟩,
  ⟨3503127,3786501⟩,
  ⟨3503057,3786435⟩,
  ⟨3502986,3786370⟩,
  ⟨3502916,3786304⟩,
  ⟨3502845,3786239⟩,
  ⟨3502774,3786174⟩,
  ⟨3502704,3786108⟩,
  ⟨3502633,3786043⟩,
  ⟨3502563,3785977⟩,
  ⟨3502492,3785912⟩,
  ⟨3502421,3785847⟩,
  ⟨3502351,3785781⟩,
  ⟨3502280,3785716⟩,
  ⟨3502210,3785651⟩,
  ⟨3502139,3785585⟩,
  ⟨3502069,3785520⟩,
  ⟨3501998,3785455⟩,
  ⟨3501928,3785389⟩
]

theorem screenA135500Block07584_07616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07584 screenA135500Boundary07616 screenA135500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7584 screenA135500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07616_07648 : List CellEndpoint := [
  ⟨3501857,3785324⟩,
  ⟨3501787,3785259⟩,
  ⟨3501716,3785194⟩,
  ⟨3501646,3785128⟩,
  ⟨3501575,3785063⟩,
  ⟨3501505,3784998⟩,
  ⟨3501434,3784932⟩,
  ⟨3501364,3784867⟩,
  ⟨3501293,3784802⟩,
  ⟨3501223,3784737⟩,
  ⟨3501152,3784671⟩,
  ⟨3501082,3784606⟩,
  ⟨3501011,3784541⟩,
  ⟨3500941,3784476⟩,
  ⟨3500871,3784411⟩,
  ⟨3500800,3784345⟩,
  ⟨3500730,3784280⟩,
  ⟨3500659,3784215⟩,
  ⟨3500589,3784150⟩,
  ⟨3500519,3784085⟩,
  ⟨3500448,3784020⟩,
  ⟨3500378,3783954⟩,
  ⟨3500308,3783889⟩,
  ⟨3500237,3783824⟩,
  ⟨3500167,3783759⟩,
  ⟨3500097,3783694⟩,
  ⟨3500026,3783629⟩,
  ⟨3499956,3783564⟩,
  ⟨3499886,3783499⟩,
  ⟨3499815,3783434⟩,
  ⟨3499745,3783368⟩,
  ⟨3499675,3783303⟩
]

theorem screenA135500Block07616_07648 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07616 screenA135500Boundary07648 screenA135500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7616 screenA135500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07648_07680 : List CellEndpoint := [
  ⟨3499605,3783238⟩,
  ⟨3499534,3783173⟩,
  ⟨3499464,3783108⟩,
  ⟨3499394,3783043⟩,
  ⟨3499324,3782978⟩,
  ⟨3499253,3782913⟩,
  ⟨3499183,3782848⟩,
  ⟨3499113,3782783⟩,
  ⟨3499043,3782718⟩,
  ⟨3498973,3782653⟩,
  ⟨3498902,3782588⟩,
  ⟨3498832,3782523⟩,
  ⟨3498762,3782458⟩,
  ⟨3498692,3782393⟩,
  ⟨3498622,3782328⟩,
  ⟨3498551,3782263⟩,
  ⟨3498481,3782198⟩,
  ⟨3498411,3782133⟩,
  ⟨3498341,3782068⟩,
  ⟨3498271,3782003⟩,
  ⟨3498201,3781939⟩,
  ⟨3498131,3781874⟩,
  ⟨3498061,3781809⟩,
  ⟨3497991,3781744⟩,
  ⟨3497920,3781679⟩,
  ⟨3497850,3781614⟩,
  ⟨3497780,3781549⟩,
  ⟨3497710,3781484⟩,
  ⟨3497640,3781420⟩,
  ⟨3497570,3781355⟩,
  ⟨3497500,3781290⟩,
  ⟨3497430,3781225⟩
]

theorem screenA135500Block07648_07680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07648 screenA135500Boundary07680 screenA135500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 7648 screenA135500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows07168_07232 : List CellEndpoint := screenA135500Rows07168_07200++screenA135500Rows07200_07232
theorem screenA135500Block07168_07232 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary07232 screenA135500Rows07168_07232 :=
  screenA135500Block07168_07200.append screenA135500Block07200_07232

def screenA135500Rows07232_07296 : List CellEndpoint := screenA135500Rows07232_07264++screenA135500Rows07264_07296
theorem screenA135500Block07232_07296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07232 screenA135500Boundary07296 screenA135500Rows07232_07296 :=
  screenA135500Block07232_07264.append screenA135500Block07264_07296

def screenA135500Rows07168_07296 : List CellEndpoint := screenA135500Rows07168_07232++screenA135500Rows07232_07296
theorem screenA135500Block07168_07296 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary07296 screenA135500Rows07168_07296 :=
  screenA135500Block07168_07232.append screenA135500Block07232_07296

def screenA135500Rows07296_07360 : List CellEndpoint := screenA135500Rows07296_07328++screenA135500Rows07328_07360
theorem screenA135500Block07296_07360 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07296 screenA135500Boundary07360 screenA135500Rows07296_07360 :=
  screenA135500Block07296_07328.append screenA135500Block07328_07360

def screenA135500Rows07360_07424 : List CellEndpoint := screenA135500Rows07360_07392++screenA135500Rows07392_07424
theorem screenA135500Block07360_07424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07360 screenA135500Boundary07424 screenA135500Rows07360_07424 :=
  screenA135500Block07360_07392.append screenA135500Block07392_07424

def screenA135500Rows07296_07424 : List CellEndpoint := screenA135500Rows07296_07360++screenA135500Rows07360_07424
theorem screenA135500Block07296_07424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07296 screenA135500Boundary07424 screenA135500Rows07296_07424 :=
  screenA135500Block07296_07360.append screenA135500Block07360_07424

def screenA135500Rows07168_07424 : List CellEndpoint := screenA135500Rows07168_07296++screenA135500Rows07296_07424
theorem screenA135500Block07168_07424 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary07424 screenA135500Rows07168_07424 :=
  screenA135500Block07168_07296.append screenA135500Block07296_07424

def screenA135500Rows07424_07488 : List CellEndpoint := screenA135500Rows07424_07456++screenA135500Rows07456_07488
theorem screenA135500Block07424_07488 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07424 screenA135500Boundary07488 screenA135500Rows07424_07488 :=
  screenA135500Block07424_07456.append screenA135500Block07456_07488

def screenA135500Rows07488_07552 : List CellEndpoint := screenA135500Rows07488_07520++screenA135500Rows07520_07552
theorem screenA135500Block07488_07552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07488 screenA135500Boundary07552 screenA135500Rows07488_07552 :=
  screenA135500Block07488_07520.append screenA135500Block07520_07552

def screenA135500Rows07424_07552 : List CellEndpoint := screenA135500Rows07424_07488++screenA135500Rows07488_07552
theorem screenA135500Block07424_07552 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07424 screenA135500Boundary07552 screenA135500Rows07424_07552 :=
  screenA135500Block07424_07488.append screenA135500Block07488_07552

def screenA135500Rows07552_07616 : List CellEndpoint := screenA135500Rows07552_07584++screenA135500Rows07584_07616
theorem screenA135500Block07552_07616 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07552 screenA135500Boundary07616 screenA135500Rows07552_07616 :=
  screenA135500Block07552_07584.append screenA135500Block07584_07616

def screenA135500Rows07616_07680 : List CellEndpoint := screenA135500Rows07616_07648++screenA135500Rows07648_07680
theorem screenA135500Block07616_07680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07616 screenA135500Boundary07680 screenA135500Rows07616_07680 :=
  screenA135500Block07616_07648.append screenA135500Block07648_07680

def screenA135500Rows07552_07680 : List CellEndpoint := screenA135500Rows07552_07616++screenA135500Rows07616_07680
theorem screenA135500Block07552_07680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07552 screenA135500Boundary07680 screenA135500Rows07552_07680 :=
  screenA135500Block07552_07616.append screenA135500Block07616_07680

def screenA135500Rows07424_07680 : List CellEndpoint := screenA135500Rows07424_07552++screenA135500Rows07552_07680
theorem screenA135500Block07424_07680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07424 screenA135500Boundary07680 screenA135500Rows07424_07680 :=
  screenA135500Block07424_07552.append screenA135500Block07552_07680

def screenA135500Rows07168_07680 : List CellEndpoint := screenA135500Rows07168_07424++screenA135500Rows07424_07680
theorem screenA135500Block07168_07680 : GridCertificateBlock screenA135500Parameters screenA135500Boundary07168 screenA135500Boundary07680 screenA135500Rows07168_07680 :=
  screenA135500Block07168_07424.append screenA135500Block07424_07680

end V8.RealModel.ScreenGrid
