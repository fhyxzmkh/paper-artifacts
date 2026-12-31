import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows10240_10272 : List CellEndpoint := [
  ⟨3449893,3738656⟩,
  ⟨3449839,3738607⟩,
  ⟨3449785,3738558⟩,
  ⟨3449731,3738509⟩,
  ⟨3449678,3738460⟩,
  ⟨3449624,3738411⟩,
  ⟨3449570,3738362⟩,
  ⟨3449516,3738313⟩,
  ⟨3449462,3738264⟩,
  ⟨3449408,3738214⟩,
  ⟨3449354,3738165⟩,
  ⟨3449301,3738116⟩,
  ⟨3449247,3738067⟩,
  ⟨3449193,3738018⟩,
  ⟨3449139,3737969⟩,
  ⟨3449085,3737920⟩,
  ⟨3449032,3737871⟩,
  ⟨3448978,3737822⟩,
  ⟨3448924,3737773⟩,
  ⟨3448870,3737724⟩,
  ⟨3448816,3737675⟩,
  ⟨3448762,3737626⟩,
  ⟨3448709,3737577⟩,
  ⟨3448655,3737528⟩,
  ⟨3448601,3737479⟩,
  ⟨3448547,3737430⟩,
  ⟨3448494,3737381⟩,
  ⟨3448440,3737332⟩,
  ⟨3448386,3737283⟩,
  ⟨3448332,3737234⟩,
  ⟨3448278,3737185⟩,
  ⟨3448225,3737136⟩
]

theorem screenA198400Block10240_10272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary10272 screenA198400Rows10240_10272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10240 screenA198400Rows10240_10272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10272_10304 : List CellEndpoint := [
  ⟨3448171,3737087⟩,
  ⟨3448117,3737038⟩,
  ⟨3448063,3736989⟩,
  ⟨3448010,3736940⟩,
  ⟨3447956,3736891⟩,
  ⟨3447902,3736842⟩,
  ⟨3447848,3736793⟩,
  ⟨3447795,3736744⟩,
  ⟨3447741,3736695⟩,
  ⟨3447687,3736646⟩,
  ⟨3447634,3736597⟩,
  ⟨3447580,3736548⟩,
  ⟨3447526,3736500⟩,
  ⟨3447472,3736451⟩,
  ⟨3447419,3736402⟩,
  ⟨3447365,3736353⟩,
  ⟨3447311,3736304⟩,
  ⟨3447258,3736255⟩,
  ⟨3447204,3736206⟩,
  ⟨3447150,3736157⟩,
  ⟨3447097,3736108⟩,
  ⟨3447043,3736059⟩,
  ⟨3446989,3736011⟩,
  ⟨3446936,3735962⟩,
  ⟨3446882,3735913⟩,
  ⟨3446828,3735864⟩,
  ⟨3446775,3735815⟩,
  ⟨3446721,3735766⟩,
  ⟨3446667,3735717⟩,
  ⟨3446614,3735668⟩,
  ⟨3446560,3735620⟩,
  ⟨3446506,3735571⟩
]

theorem screenA198400Block10272_10304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10272 screenA198400Boundary10304 screenA198400Rows10272_10304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10272 screenA198400Rows10272_10304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10304_10336 : List CellEndpoint := [
  ⟨3446453,3735522⟩,
  ⟨3446399,3735473⟩,
  ⟨3446346,3735424⟩,
  ⟨3446292,3735375⟩,
  ⟨3446238,3735327⟩,
  ⟨3446185,3735278⟩,
  ⟨3446131,3735229⟩,
  ⟨3446077,3735180⟩,
  ⟨3446024,3735131⟩,
  ⟨3445970,3735082⟩,
  ⟨3445917,3735034⟩,
  ⟨3445863,3734985⟩,
  ⟨3445810,3734936⟩,
  ⟨3445756,3734887⟩,
  ⟨3445702,3734839⟩,
  ⟨3445649,3734790⟩,
  ⟨3445595,3734741⟩,
  ⟨3445542,3734692⟩,
  ⟨3445488,3734643⟩,
  ⟨3445435,3734595⟩,
  ⟨3445381,3734546⟩,
  ⟨3445328,3734497⟩,
  ⟨3445274,3734448⟩,
  ⟨3445220,3734400⟩,
  ⟨3445167,3734351⟩,
  ⟨3445113,3734302⟩,
  ⟨3445060,3734253⟩,
  ⟨3445006,3734205⟩,
  ⟨3444953,3734156⟩,
  ⟨3444899,3734107⟩,
  ⟨3444846,3734059⟩,
  ⟨3444792,3734010⟩
]

theorem screenA198400Block10304_10336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10304 screenA198400Boundary10336 screenA198400Rows10304_10336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10304 screenA198400Rows10304_10336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10336_10368 : List CellEndpoint := [
  ⟨3444739,3733961⟩,
  ⟨3444685,3733912⟩,
  ⟨3444632,3733864⟩,
  ⟨3444578,3733815⟩,
  ⟨3444525,3733766⟩,
  ⟨3444472,3733718⟩,
  ⟨3444418,3733669⟩,
  ⟨3444365,3733620⟩,
  ⟨3444311,3733572⟩,
  ⟨3444258,3733523⟩,
  ⟨3444204,3733474⟩,
  ⟨3444151,3733426⟩,
  ⟨3444097,3733377⟩,
  ⟨3444044,3733328⟩,
  ⟨3443990,3733280⟩,
  ⟨3443937,3733231⟩,
  ⟨3443884,3733182⟩,
  ⟨3443830,3733134⟩,
  ⟨3443777,3733085⟩,
  ⟨3443723,3733036⟩,
  ⟨3443670,3732988⟩,
  ⟨3443617,3732939⟩,
  ⟨3443563,3732891⟩,
  ⟨3443510,3732842⟩,
  ⟨3443456,3732793⟩,
  ⟨3443403,3732745⟩,
  ⟨3443350,3732696⟩,
  ⟨3443296,3732648⟩,
  ⟨3443243,3732599⟩,
  ⟨3443189,3732550⟩,
  ⟨3443136,3732502⟩,
  ⟨3443083,3732453⟩
]

theorem screenA198400Block10336_10368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10336 screenA198400Boundary10368 screenA198400Rows10336_10368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10336 screenA198400Rows10336_10368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10368_10400 : List CellEndpoint := [
  ⟨3443029,3732405⟩,
  ⟨3442976,3732356⟩,
  ⟨3442923,3732307⟩,
  ⟨3442869,3732259⟩,
  ⟨3442816,3732210⟩,
  ⟨3442763,3732162⟩,
  ⟨3442709,3732113⟩,
  ⟨3442656,3732065⟩,
  ⟨3442603,3732016⟩,
  ⟨3442549,3731968⟩,
  ⟨3442496,3731919⟩,
  ⟨3442443,3731871⟩,
  ⟨3442389,3731822⟩,
  ⟨3442336,3731773⟩,
  ⟨3442283,3731725⟩,
  ⟨3442229,3731676⟩,
  ⟨3442176,3731628⟩,
  ⟨3442123,3731579⟩,
  ⟨3442070,3731531⟩,
  ⟨3442016,3731482⟩,
  ⟨3441963,3731434⟩,
  ⟨3441910,3731385⟩,
  ⟨3441856,3731337⟩,
  ⟨3441803,3731288⟩,
  ⟨3441750,3731240⟩,
  ⟨3441697,3731191⟩,
  ⟨3441643,3731143⟩,
  ⟨3441590,3731095⟩,
  ⟨3441537,3731046⟩,
  ⟨3441484,3730998⟩,
  ⟨3441430,3730949⟩,
  ⟨3441377,3730901⟩
]

theorem screenA198400Block10368_10400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10368 screenA198400Boundary10400 screenA198400Rows10368_10400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10368 screenA198400Rows10368_10400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10400_10432 : List CellEndpoint := [
  ⟨3441324,3730852⟩,
  ⟨3441271,3730804⟩,
  ⟨3441218,3730755⟩,
  ⟨3441164,3730707⟩,
  ⟨3441111,3730659⟩,
  ⟨3441058,3730610⟩,
  ⟨3441005,3730562⟩,
  ⟨3440951,3730513⟩,
  ⟨3440898,3730465⟩,
  ⟨3440845,3730416⟩,
  ⟨3440792,3730368⟩,
  ⟨3440739,3730320⟩,
  ⟨3440685,3730271⟩,
  ⟨3440632,3730223⟩,
  ⟨3440579,3730174⟩,
  ⟨3440526,3730126⟩,
  ⟨3440473,3730078⟩,
  ⟨3440420,3730029⟩,
  ⟨3440366,3729981⟩,
  ⟨3440313,3729933⟩,
  ⟨3440260,3729884⟩,
  ⟨3440207,3729836⟩,
  ⟨3440154,3729788⟩,
  ⟨3440101,3729739⟩,
  ⟨3440047,3729691⟩,
  ⟨3439994,3729642⟩,
  ⟨3439941,3729594⟩,
  ⟨3439888,3729546⟩,
  ⟨3439835,3729497⟩,
  ⟨3439782,3729449⟩,
  ⟨3439729,3729401⟩,
  ⟨3439676,3729352⟩
]

theorem screenA198400Block10400_10432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10400 screenA198400Boundary10432 screenA198400Rows10400_10432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10400 screenA198400Rows10400_10432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10432_10464 : List CellEndpoint := [
  ⟨3439622,3729304⟩,
  ⟨3439569,3729256⟩,
  ⟨3439516,3729208⟩,
  ⟨3439463,3729159⟩,
  ⟨3439410,3729111⟩,
  ⟨3439357,3729063⟩,
  ⟨3439304,3729014⟩,
  ⟨3439251,3728966⟩,
  ⟨3439198,3728918⟩,
  ⟨3439145,3728870⟩,
  ⟨3439092,3728821⟩,
  ⟨3439039,3728773⟩,
  ⟨3438985,3728725⟩,
  ⟨3438932,3728676⟩,
  ⟨3438879,3728628⟩,
  ⟨3438826,3728580⟩,
  ⟨3438773,3728532⟩,
  ⟨3438720,3728483⟩,
  ⟨3438667,3728435⟩,
  ⟨3438614,3728387⟩,
  ⟨3438561,3728339⟩,
  ⟨3438508,3728290⟩,
  ⟨3438455,3728242⟩,
  ⟨3438402,3728194⟩,
  ⟨3438349,3728146⟩,
  ⟨3438296,3728098⟩,
  ⟨3438243,3728049⟩,
  ⟨3438190,3728001⟩,
  ⟨3438137,3727953⟩,
  ⟨3438084,3727905⟩,
  ⟨3438031,3727857⟩,
  ⟨3437978,3727808⟩
]

theorem screenA198400Block10432_10464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10432 screenA198400Boundary10464 screenA198400Rows10432_10464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10432 screenA198400Rows10432_10464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10464_10496 : List CellEndpoint := [
  ⟨3437925,3727760⟩,
  ⟨3437872,3727712⟩,
  ⟨3437819,3727664⟩,
  ⟨3437766,3727616⟩,
  ⟨3437713,3727568⟩,
  ⟨3437660,3727519⟩,
  ⟨3437607,3727471⟩,
  ⟨3437554,3727423⟩,
  ⟨3437502,3727375⟩,
  ⟨3437449,3727327⟩,
  ⟨3437396,3727279⟩,
  ⟨3437343,3727230⟩,
  ⟨3437290,3727182⟩,
  ⟨3437237,3727134⟩,
  ⟨3437184,3727086⟩,
  ⟨3437131,3727038⟩,
  ⟨3437078,3726990⟩,
  ⟨3437025,3726942⟩,
  ⟨3436972,3726894⟩,
  ⟨3436919,3726845⟩,
  ⟨3436866,3726797⟩,
  ⟨3436814,3726749⟩,
  ⟨3436761,3726701⟩,
  ⟨3436708,3726653⟩,
  ⟨3436655,3726605⟩,
  ⟨3436602,3726557⟩,
  ⟨3436549,3726509⟩,
  ⟨3436496,3726461⟩,
  ⟨3436443,3726413⟩,
  ⟨3436391,3726365⟩,
  ⟨3436338,3726317⟩,
  ⟨3436285,3726268⟩
]

theorem screenA198400Block10464_10496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10464 screenA198400Boundary10496 screenA198400Rows10464_10496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10464 screenA198400Rows10464_10496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10496_10528 : List CellEndpoint := [
  ⟨3436232,3726220⟩,
  ⟨3436179,3726172⟩,
  ⟨3436126,3726124⟩,
  ⟨3436073,3726076⟩,
  ⟨3436021,3726028⟩,
  ⟨3435968,3725980⟩,
  ⟨3435915,3725932⟩,
  ⟨3435862,3725884⟩,
  ⟨3435809,3725836⟩,
  ⟨3435757,3725788⟩,
  ⟨3435704,3725740⟩,
  ⟨3435651,3725692⟩,
  ⟨3435598,3725644⟩,
  ⟨3435545,3725596⟩,
  ⟨3435492,3725548⟩,
  ⟨3435440,3725500⟩,
  ⟨3435387,3725452⟩,
  ⟨3435334,3725404⟩,
  ⟨3435281,3725356⟩,
  ⟨3435229,3725308⟩,
  ⟨3435176,3725260⟩,
  ⟨3435123,3725212⟩,
  ⟨3435070,3725164⟩,
  ⟨3435018,3725116⟩,
  ⟨3434965,3725068⟩,
  ⟨3434912,3725020⟩,
  ⟨3434859,3724972⟩,
  ⟨3434807,3724924⟩,
  ⟨3434754,3724877⟩,
  ⟨3434701,3724829⟩,
  ⟨3434648,3724781⟩,
  ⟨3434596,3724733⟩
]

theorem screenA198400Block10496_10528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10496 screenA198400Boundary10528 screenA198400Rows10496_10528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10496 screenA198400Rows10496_10528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10528_10560 : List CellEndpoint := [
  ⟨3434543,3724685⟩,
  ⟨3434490,3724637⟩,
  ⟨3434437,3724589⟩,
  ⟨3434385,3724541⟩,
  ⟨3434332,3724493⟩,
  ⟨3434279,3724445⟩,
  ⟨3434227,3724397⟩,
  ⟨3434174,3724349⟩,
  ⟨3434121,3724301⟩,
  ⟨3434068,3724254⟩,
  ⟨3434016,3724206⟩,
  ⟨3433963,3724158⟩,
  ⟨3433910,3724110⟩,
  ⟨3433858,3724062⟩,
  ⟨3433805,3724014⟩,
  ⟨3433752,3723966⟩,
  ⟨3433700,3723918⟩,
  ⟨3433647,3723871⟩,
  ⟨3433594,3723823⟩,
  ⟨3433542,3723775⟩,
  ⟨3433489,3723727⟩,
  ⟨3433437,3723679⟩,
  ⟨3433384,3723631⟩,
  ⟨3433331,3723584⟩,
  ⟨3433279,3723536⟩,
  ⟨3433226,3723488⟩,
  ⟨3433173,3723440⟩,
  ⟨3433121,3723392⟩,
  ⟨3433068,3723344⟩,
  ⟨3433016,3723297⟩,
  ⟨3432963,3723249⟩,
  ⟨3432910,3723201⟩
]

theorem screenA198400Block10528_10560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10528 screenA198400Boundary10560 screenA198400Rows10528_10560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10528 screenA198400Rows10528_10560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10560_10592 : List CellEndpoint := [
  ⟨3432858,3723153⟩,
  ⟨3432805,3723105⟩,
  ⟨3432753,3723058⟩,
  ⟨3432700,3723010⟩,
  ⟨3432647,3722962⟩,
  ⟨3432595,3722914⟩,
  ⟨3432542,3722866⟩,
  ⟨3432490,3722819⟩,
  ⟨3432437,3722771⟩,
  ⟨3432385,3722723⟩,
  ⟨3432332,3722675⟩,
  ⟨3432279,3722628⟩,
  ⟨3432227,3722580⟩,
  ⟨3432174,3722532⟩,
  ⟨3432122,3722484⟩,
  ⟨3432069,3722437⟩,
  ⟨3432017,3722389⟩,
  ⟨3431964,3722341⟩,
  ⟨3431912,3722293⟩,
  ⟨3431859,3722246⟩,
  ⟨3431807,3722198⟩,
  ⟨3431754,3722150⟩,
  ⟨3431702,3722103⟩,
  ⟨3431649,3722055⟩,
  ⟨3431597,3722007⟩,
  ⟨3431544,3721959⟩,
  ⟨3431492,3721912⟩,
  ⟨3431439,3721864⟩,
  ⟨3431387,3721816⟩,
  ⟨3431334,3721769⟩,
  ⟨3431282,3721721⟩,
  ⟨3431229,3721673⟩
]

theorem screenA198400Block10560_10592 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10560 screenA198400Boundary10592 screenA198400Rows10560_10592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10560 screenA198400Rows10560_10592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10592_10624 : List CellEndpoint := [
  ⟨3431177,3721626⟩,
  ⟨3431124,3721578⟩,
  ⟨3431072,3721530⟩,
  ⟨3431019,3721483⟩,
  ⟨3430967,3721435⟩,
  ⟨3430914,3721387⟩,
  ⟨3430862,3721340⟩,
  ⟨3430809,3721292⟩,
  ⟨3430757,3721244⟩,
  ⟨3430704,3721197⟩,
  ⟨3430652,3721149⟩,
  ⟨3430600,3721102⟩,
  ⟨3430547,3721054⟩,
  ⟨3430495,3721006⟩,
  ⟨3430442,3720959⟩,
  ⟨3430390,3720911⟩,
  ⟨3430337,3720863⟩,
  ⟨3430285,3720816⟩,
  ⟨3430233,3720768⟩,
  ⟨3430180,3720721⟩,
  ⟨3430128,3720673⟩,
  ⟨3430075,3720625⟩,
  ⟨3430023,3720578⟩,
  ⟨3429971,3720530⟩,
  ⟨3429918,3720483⟩,
  ⟨3429866,3720435⟩,
  ⟨3429814,3720388⟩,
  ⟨3429761,3720340⟩,
  ⟨3429709,3720292⟩,
  ⟨3429656,3720245⟩,
  ⟨3429604,3720197⟩,
  ⟨3429552,3720150⟩
]

theorem screenA198400Block10592_10624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10592 screenA198400Boundary10624 screenA198400Rows10592_10624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10592 screenA198400Rows10592_10624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10624_10656 : List CellEndpoint := [
  ⟨3429499,3720102⟩,
  ⟨3429447,3720055⟩,
  ⟨3429395,3720007⟩,
  ⟨3429342,3719960⟩,
  ⟨3429290,3719912⟩,
  ⟨3429238,3719865⟩,
  ⟨3429185,3719817⟩,
  ⟨3429133,3719770⟩,
  ⟨3429081,3719722⟩,
  ⟨3429028,3719675⟩,
  ⟨3428976,3719627⟩,
  ⟨3428924,3719580⟩,
  ⟨3428871,3719532⟩,
  ⟨3428819,3719485⟩,
  ⟨3428767,3719437⟩,
  ⟨3428715,3719390⟩,
  ⟨3428662,3719342⟩,
  ⟨3428610,3719295⟩,
  ⟨3428558,3719247⟩,
  ⟨3428505,3719200⟩,
  ⟨3428453,3719152⟩,
  ⟨3428401,3719105⟩,
  ⟨3428349,3719057⟩,
  ⟨3428296,3719010⟩,
  ⟨3428244,3718962⟩,
  ⟨3428192,3718915⟩,
  ⟨3428140,3718867⟩,
  ⟨3428087,3718820⟩,
  ⟨3428035,3718773⟩,
  ⟨3427983,3718725⟩,
  ⟨3427931,3718678⟩,
  ⟨3427878,3718630⟩
]

theorem screenA198400Block10624_10656 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10624 screenA198400Boundary10656 screenA198400Rows10624_10656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10624 screenA198400Rows10624_10656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10656_10688 : List CellEndpoint := [
  ⟨3427826,3718583⟩,
  ⟨3427774,3718535⟩,
  ⟨3427722,3718488⟩,
  ⟨3427670,3718441⟩,
  ⟨3427617,3718393⟩,
  ⟨3427565,3718346⟩,
  ⟨3427513,3718298⟩,
  ⟨3427461,3718251⟩,
  ⟨3427408,3718204⟩,
  ⟨3427356,3718156⟩,
  ⟨3427304,3718109⟩,
  ⟨3427252,3718061⟩,
  ⟨3427200,3718014⟩,
  ⟨3427148,3717967⟩,
  ⟨3427095,3717919⟩,
  ⟨3427043,3717872⟩,
  ⟨3426991,3717825⟩,
  ⟨3426939,3717777⟩,
  ⟨3426887,3717730⟩,
  ⟨3426835,3717683⟩,
  ⟨3426782,3717635⟩,
  ⟨3426730,3717588⟩,
  ⟨3426678,3717541⟩,
  ⟨3426626,3717493⟩,
  ⟨3426574,3717446⟩,
  ⟨3426522,3717399⟩,
  ⟨3426470,3717351⟩,
  ⟨3426418,3717304⟩,
  ⟨3426365,3717257⟩,
  ⟨3426313,3717209⟩,
  ⟨3426261,3717162⟩,
  ⟨3426209,3717115⟩
]

theorem screenA198400Block10656_10688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10656 screenA198400Boundary10688 screenA198400Rows10656_10688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10656 screenA198400Rows10656_10688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10688_10720 : List CellEndpoint := [
  ⟨3426157,3717067⟩,
  ⟨3426105,3717020⟩,
  ⟨3426053,3716973⟩,
  ⟨3426001,3716926⟩,
  ⟨3425949,3716878⟩,
  ⟨3425897,3716831⟩,
  ⟨3425844,3716784⟩,
  ⟨3425792,3716736⟩,
  ⟨3425740,3716689⟩,
  ⟨3425688,3716642⟩,
  ⟨3425636,3716595⟩,
  ⟨3425584,3716547⟩,
  ⟨3425532,3716500⟩,
  ⟨3425480,3716453⟩,
  ⟨3425428,3716406⟩,
  ⟨3425376,3716358⟩,
  ⟨3425324,3716311⟩,
  ⟨3425272,3716264⟩,
  ⟨3425220,3716217⟩,
  ⟨3425168,3716170⟩,
  ⟨3425116,3716122⟩,
  ⟨3425064,3716075⟩,
  ⟨3425012,3716028⟩,
  ⟨3424960,3715981⟩,
  ⟨3424907,3715933⟩,
  ⟨3424855,3715886⟩,
  ⟨3424803,3715839⟩,
  ⟨3424751,3715792⟩,
  ⟨3424699,3715745⟩,
  ⟨3424647,3715698⟩,
  ⟨3424595,3715650⟩,
  ⟨3424543,3715603⟩
]

theorem screenA198400Block10688_10720 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10688 screenA198400Boundary10720 screenA198400Rows10688_10720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10688 screenA198400Rows10688_10720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10720_10752 : List CellEndpoint := [
  ⟨3424491,3715556⟩,
  ⟨3424439,3715509⟩,
  ⟨3424388,3715462⟩,
  ⟨3424336,3715415⟩,
  ⟨3424284,3715367⟩,
  ⟨3424232,3715320⟩,
  ⟨3424180,3715273⟩,
  ⟨3424128,3715226⟩,
  ⟨3424076,3715179⟩,
  ⟨3424024,3715132⟩,
  ⟨3423972,3715084⟩,
  ⟨3423920,3715037⟩,
  ⟨3423868,3714990⟩,
  ⟨3423816,3714943⟩,
  ⟨3423764,3714896⟩,
  ⟨3423712,3714849⟩,
  ⟨3423660,3714802⟩,
  ⟨3423608,3714755⟩,
  ⟨3423556,3714708⟩,
  ⟨3423504,3714660⟩,
  ⟨3423453,3714613⟩,
  ⟨3423401,3714566⟩,
  ⟨3423349,3714519⟩,
  ⟨3423297,3714472⟩,
  ⟨3423245,3714425⟩,
  ⟨3423193,3714378⟩,
  ⟨3423141,3714331⟩,
  ⟨3423089,3714284⟩,
  ⟨3423037,3714237⟩,
  ⟨3422986,3714190⟩,
  ⟨3422934,3714143⟩,
  ⟨3422882,3714096⟩
]

theorem screenA198400Block10720_10752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10720 screenA198400Boundary10752 screenA198400Rows10720_10752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10720 screenA198400Rows10720_10752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10240_10304 : List CellEndpoint := screenA198400Rows10240_10272++screenA198400Rows10272_10304
theorem screenA198400Block10240_10304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary10304 screenA198400Rows10240_10304 :=
  screenA198400Block10240_10272.append screenA198400Block10272_10304

def screenA198400Rows10304_10368 : List CellEndpoint := screenA198400Rows10304_10336++screenA198400Rows10336_10368
theorem screenA198400Block10304_10368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10304 screenA198400Boundary10368 screenA198400Rows10304_10368 :=
  screenA198400Block10304_10336.append screenA198400Block10336_10368

def screenA198400Rows10240_10368 : List CellEndpoint := screenA198400Rows10240_10304++screenA198400Rows10304_10368
theorem screenA198400Block10240_10368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary10368 screenA198400Rows10240_10368 :=
  screenA198400Block10240_10304.append screenA198400Block10304_10368

def screenA198400Rows10368_10432 : List CellEndpoint := screenA198400Rows10368_10400++screenA198400Rows10400_10432
theorem screenA198400Block10368_10432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10368 screenA198400Boundary10432 screenA198400Rows10368_10432 :=
  screenA198400Block10368_10400.append screenA198400Block10400_10432

def screenA198400Rows10432_10496 : List CellEndpoint := screenA198400Rows10432_10464++screenA198400Rows10464_10496
theorem screenA198400Block10432_10496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10432 screenA198400Boundary10496 screenA198400Rows10432_10496 :=
  screenA198400Block10432_10464.append screenA198400Block10464_10496

def screenA198400Rows10368_10496 : List CellEndpoint := screenA198400Rows10368_10432++screenA198400Rows10432_10496
theorem screenA198400Block10368_10496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10368 screenA198400Boundary10496 screenA198400Rows10368_10496 :=
  screenA198400Block10368_10432.append screenA198400Block10432_10496

def screenA198400Rows10240_10496 : List CellEndpoint := screenA198400Rows10240_10368++screenA198400Rows10368_10496
theorem screenA198400Block10240_10496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary10496 screenA198400Rows10240_10496 :=
  screenA198400Block10240_10368.append screenA198400Block10368_10496

def screenA198400Rows10496_10560 : List CellEndpoint := screenA198400Rows10496_10528++screenA198400Rows10528_10560
theorem screenA198400Block10496_10560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10496 screenA198400Boundary10560 screenA198400Rows10496_10560 :=
  screenA198400Block10496_10528.append screenA198400Block10528_10560

def screenA198400Rows10560_10624 : List CellEndpoint := screenA198400Rows10560_10592++screenA198400Rows10592_10624
theorem screenA198400Block10560_10624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10560 screenA198400Boundary10624 screenA198400Rows10560_10624 :=
  screenA198400Block10560_10592.append screenA198400Block10592_10624

def screenA198400Rows10496_10624 : List CellEndpoint := screenA198400Rows10496_10560++screenA198400Rows10560_10624
theorem screenA198400Block10496_10624 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10496 screenA198400Boundary10624 screenA198400Rows10496_10624 :=
  screenA198400Block10496_10560.append screenA198400Block10560_10624

def screenA198400Rows10624_10688 : List CellEndpoint := screenA198400Rows10624_10656++screenA198400Rows10656_10688
theorem screenA198400Block10624_10688 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10624 screenA198400Boundary10688 screenA198400Rows10624_10688 :=
  screenA198400Block10624_10656.append screenA198400Block10656_10688

def screenA198400Rows10688_10752 : List CellEndpoint := screenA198400Rows10688_10720++screenA198400Rows10720_10752
theorem screenA198400Block10688_10752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10688 screenA198400Boundary10752 screenA198400Rows10688_10752 :=
  screenA198400Block10688_10720.append screenA198400Block10720_10752

def screenA198400Rows10624_10752 : List CellEndpoint := screenA198400Rows10624_10688++screenA198400Rows10688_10752
theorem screenA198400Block10624_10752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10624 screenA198400Boundary10752 screenA198400Rows10624_10752 :=
  screenA198400Block10624_10688.append screenA198400Block10688_10752

def screenA198400Rows10496_10752 : List CellEndpoint := screenA198400Rows10496_10624++screenA198400Rows10624_10752
theorem screenA198400Block10496_10752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10496 screenA198400Boundary10752 screenA198400Rows10496_10752 :=
  screenA198400Block10496_10624.append screenA198400Block10624_10752

def screenA198400Rows10240_10752 : List CellEndpoint := screenA198400Rows10240_10496++screenA198400Rows10496_10752
theorem screenA198400Block10240_10752 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10240 screenA198400Boundary10752 screenA198400Rows10240_10752 :=
  screenA198400Block10240_10496.append screenA198400Block10496_10752

end V8.RealModel.ScreenGrid
