import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows10752_10784 : List CellEndpoint := [
  ⟨3642371,3918332⟩,
  ⟨3642322,3918287⟩,
  ⟨3642273,3918242⟩,
  ⟨3642224,3918197⟩,
  ⟨3642176,3918153⟩,
  ⟨3642127,3918108⟩,
  ⟨3642078,3918063⟩,
  ⟨3642029,3918018⟩,
  ⟨3641980,3917973⟩,
  ⟨3641931,3917929⟩,
  ⟨3641882,3917884⟩,
  ⟨3641833,3917839⟩,
  ⟨3641784,3917794⟩,
  ⟨3641735,3917749⟩,
  ⟨3641686,3917705⟩,
  ⟨3641638,3917660⟩,
  ⟨3641589,3917615⟩,
  ⟨3641540,3917570⟩,
  ⟨3641491,3917525⟩,
  ⟨3641442,3917481⟩,
  ⟨3641393,3917436⟩,
  ⟨3641344,3917391⟩,
  ⟨3641295,3917346⟩,
  ⟨3641247,3917302⟩,
  ⟨3641198,3917257⟩,
  ⟨3641149,3917212⟩,
  ⟨3641100,3917167⟩,
  ⟨3641051,3917122⟩,
  ⟨3641002,3917078⟩,
  ⟨3640953,3917033⟩,
  ⟨3640905,3916988⟩,
  ⟨3640856,3916944⟩
]

theorem screenA433200Block10752_10784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10752 screenA433200Boundary10784 screenA433200Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10752 screenA433200Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10784_10816 : List CellEndpoint := [
  ⟨3640807,3916899⟩,
  ⟨3640758,3916854⟩,
  ⟨3640709,3916809⟩,
  ⟨3640660,3916765⟩,
  ⟨3640612,3916720⟩,
  ⟨3640563,3916675⟩,
  ⟨3640514,3916631⟩,
  ⟨3640465,3916586⟩,
  ⟨3640416,3916541⟩,
  ⟨3640367,3916496⟩,
  ⟨3640319,3916452⟩,
  ⟨3640270,3916407⟩,
  ⟨3640221,3916362⟩,
  ⟨3640172,3916318⟩,
  ⟨3640124,3916273⟩,
  ⟨3640075,3916228⟩,
  ⟨3640026,3916184⟩,
  ⟨3639977,3916139⟩,
  ⟨3639928,3916094⟩,
  ⟨3639880,3916050⟩,
  ⟨3639831,3916005⟩,
  ⟨3639782,3915960⟩,
  ⟨3639733,3915916⟩,
  ⟨3639685,3915871⟩,
  ⟨3639636,3915826⟩,
  ⟨3639587,3915782⟩,
  ⟨3639538,3915737⟩,
  ⟨3639490,3915693⟩,
  ⟨3639441,3915648⟩,
  ⟨3639392,3915603⟩,
  ⟨3639343,3915559⟩,
  ⟨3639295,3915514⟩
]

theorem screenA433200Block10784_10816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10784 screenA433200Boundary10816 screenA433200Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10784 screenA433200Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10816_10848 : List CellEndpoint := [
  ⟨3639246,3915469⟩,
  ⟨3639197,3915425⟩,
  ⟨3639149,3915380⟩,
  ⟨3639100,3915336⟩,
  ⟨3639051,3915291⟩,
  ⟨3639002,3915246⟩,
  ⟨3638954,3915202⟩,
  ⟨3638905,3915157⟩,
  ⟨3638856,3915113⟩,
  ⟨3638808,3915068⟩,
  ⟨3638759,3915024⟩,
  ⟨3638710,3914979⟩,
  ⟨3638662,3914934⟩,
  ⟨3638613,3914890⟩,
  ⟨3638564,3914845⟩,
  ⟨3638516,3914801⟩,
  ⟨3638467,3914756⟩,
  ⟨3638418,3914712⟩,
  ⟨3638370,3914667⟩,
  ⟨3638321,3914622⟩,
  ⟨3638272,3914578⟩,
  ⟨3638224,3914533⟩,
  ⟨3638175,3914489⟩,
  ⟨3638127,3914444⟩,
  ⟨3638078,3914400⟩,
  ⟨3638029,3914355⟩,
  ⟨3637981,3914311⟩,
  ⟨3637932,3914266⟩,
  ⟨3637883,3914222⟩,
  ⟨3637835,3914177⟩,
  ⟨3637786,3914133⟩,
  ⟨3637738,3914088⟩
]

theorem screenA433200Block10816_10848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10816 screenA433200Boundary10848 screenA433200Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10816 screenA433200Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10848_10880 : List CellEndpoint := [
  ⟨3637689,3914044⟩,
  ⟨3637640,3913999⟩,
  ⟨3637592,3913955⟩,
  ⟨3637543,3913910⟩,
  ⟨3637495,3913866⟩,
  ⟨3637446,3913821⟩,
  ⟨3637398,3913777⟩,
  ⟨3637349,3913732⟩,
  ⟨3637300,3913688⟩,
  ⟨3637252,3913643⟩,
  ⟨3637203,3913599⟩,
  ⟨3637155,3913555⟩,
  ⟨3637106,3913510⟩,
  ⟨3637058,3913466⟩,
  ⟨3637009,3913421⟩,
  ⟨3636960,3913377⟩,
  ⟨3636912,3913332⟩,
  ⟨3636863,3913288⟩,
  ⟨3636815,3913244⟩,
  ⟨3636766,3913199⟩,
  ⟨3636718,3913155⟩,
  ⟨3636669,3913110⟩,
  ⟨3636621,3913066⟩,
  ⟨3636572,3913021⟩,
  ⟨3636524,3912977⟩,
  ⟨3636475,3912933⟩,
  ⟨3636427,3912888⟩,
  ⟨3636378,3912844⟩,
  ⟨3636330,3912799⟩,
  ⟨3636281,3912755⟩,
  ⟨3636233,3912711⟩,
  ⟨3636184,3912666⟩
]

theorem screenA433200Block10848_10880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10848 screenA433200Boundary10880 screenA433200Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10848 screenA433200Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10880_10912 : List CellEndpoint := [
  ⟨3636136,3912622⟩,
  ⟨3636087,3912578⟩,
  ⟨3636039,3912533⟩,
  ⟨3635990,3912489⟩,
  ⟨3635942,3912444⟩,
  ⟨3635893,3912400⟩,
  ⟨3635845,3912356⟩,
  ⟨3635796,3912311⟩,
  ⟨3635748,3912267⟩,
  ⟨3635699,3912223⟩,
  ⟨3635651,3912178⟩,
  ⟨3635603,3912134⟩,
  ⟨3635554,3912090⟩,
  ⟨3635506,3912045⟩,
  ⟨3635457,3912001⟩,
  ⟨3635409,3911957⟩,
  ⟨3635360,3911912⟩,
  ⟨3635312,3911868⟩,
  ⟨3635264,3911824⟩,
  ⟨3635215,3911779⟩,
  ⟨3635167,3911735⟩,
  ⟨3635118,3911691⟩,
  ⟨3635070,3911646⟩,
  ⟨3635021,3911602⟩,
  ⟨3634973,3911558⟩,
  ⟨3634925,3911514⟩,
  ⟨3634876,3911469⟩,
  ⟨3634828,3911425⟩,
  ⟨3634779,3911381⟩,
  ⟨3634731,3911336⟩,
  ⟨3634683,3911292⟩,
  ⟨3634634,3911248⟩
]

theorem screenA433200Block10880_10912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10880 screenA433200Boundary10912 screenA433200Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10880 screenA433200Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10912_10944 : List CellEndpoint := [
  ⟨3634586,3911204⟩,
  ⟨3634538,3911159⟩,
  ⟨3634489,3911115⟩,
  ⟨3634441,3911071⟩,
  ⟨3634392,3911027⟩,
  ⟨3634344,3910982⟩,
  ⟨3634296,3910938⟩,
  ⟨3634247,3910894⟩,
  ⟨3634199,3910850⟩,
  ⟨3634151,3910805⟩,
  ⟨3634102,3910761⟩,
  ⟨3634054,3910717⟩,
  ⟨3634006,3910673⟩,
  ⟨3633957,3910629⟩,
  ⟨3633909,3910584⟩,
  ⟨3633861,3910540⟩,
  ⟨3633812,3910496⟩,
  ⟨3633764,3910452⟩,
  ⟨3633716,3910408⟩,
  ⟨3633667,3910363⟩,
  ⟨3633619,3910319⟩,
  ⟨3633571,3910275⟩,
  ⟨3633523,3910231⟩,
  ⟨3633474,3910187⟩,
  ⟨3633426,3910142⟩,
  ⟨3633378,3910098⟩,
  ⟨3633329,3910054⟩,
  ⟨3633281,3910010⟩,
  ⟨3633233,3909966⟩,
  ⟨3633185,3909922⟩,
  ⟨3633136,3909877⟩,
  ⟨3633088,3909833⟩
]

theorem screenA433200Block10912_10944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10912 screenA433200Boundary10944 screenA433200Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10912 screenA433200Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10944_10976 : List CellEndpoint := [
  ⟨3633040,3909789⟩,
  ⟨3632992,3909745⟩,
  ⟨3632943,3909701⟩,
  ⟨3632895,3909657⟩,
  ⟨3632847,3909613⟩,
  ⟨3632799,3909569⟩,
  ⟨3632750,3909524⟩,
  ⟨3632702,3909480⟩,
  ⟨3632654,3909436⟩,
  ⟨3632606,3909392⟩,
  ⟨3632557,3909348⟩,
  ⟨3632509,3909304⟩,
  ⟨3632461,3909260⟩,
  ⟨3632413,3909216⟩,
  ⟨3632365,3909172⟩,
  ⟨3632316,3909127⟩,
  ⟨3632268,3909083⟩,
  ⟨3632220,3909039⟩,
  ⟨3632172,3908995⟩,
  ⟨3632124,3908951⟩,
  ⟨3632075,3908907⟩,
  ⟨3632027,3908863⟩,
  ⟨3631979,3908819⟩,
  ⟨3631931,3908775⟩,
  ⟨3631883,3908731⟩,
  ⟨3631834,3908687⟩,
  ⟨3631786,3908643⟩,
  ⟨3631738,3908599⟩,
  ⟨3631690,3908555⟩,
  ⟨3631642,3908510⟩,
  ⟨3631594,3908466⟩,
  ⟨3631545,3908422⟩
]

theorem screenA433200Block10944_10976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10944 screenA433200Boundary10976 screenA433200Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10944 screenA433200Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10976_11008 : List CellEndpoint := [
  ⟨3631497,3908378⟩,
  ⟨3631449,3908334⟩,
  ⟨3631401,3908290⟩,
  ⟨3631353,3908246⟩,
  ⟨3631305,3908202⟩,
  ⟨3631257,3908158⟩,
  ⟨3631208,3908114⟩,
  ⟨3631160,3908070⟩,
  ⟨3631112,3908026⟩,
  ⟨3631064,3907982⟩,
  ⟨3631016,3907938⟩,
  ⟨3630968,3907894⟩,
  ⟨3630920,3907850⟩,
  ⟨3630872,3907806⟩,
  ⟨3630824,3907762⟩,
  ⟨3630775,3907718⟩,
  ⟨3630727,3907674⟩,
  ⟨3630679,3907630⟩,
  ⟨3630631,3907586⟩,
  ⟨3630583,3907542⟩,
  ⟨3630535,3907498⟩,
  ⟨3630487,3907454⟩,
  ⟨3630439,3907411⟩,
  ⟨3630391,3907367⟩,
  ⟨3630343,3907323⟩,
  ⟨3630295,3907279⟩,
  ⟨3630247,3907235⟩,
  ⟨3630199,3907191⟩,
  ⟨3630150,3907147⟩,
  ⟨3630102,3907103⟩,
  ⟨3630054,3907059⟩,
  ⟨3630006,3907015⟩
]

theorem screenA433200Block10976_11008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10976 screenA433200Boundary11008 screenA433200Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 10976 screenA433200Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11008_11040 : List CellEndpoint := [
  ⟨3629958,3906971⟩,
  ⟨3629910,3906927⟩,
  ⟨3629862,3906883⟩,
  ⟨3629814,3906839⟩,
  ⟨3629766,3906796⟩,
  ⟨3629718,3906752⟩,
  ⟨3629670,3906708⟩,
  ⟨3629622,3906664⟩,
  ⟨3629574,3906620⟩,
  ⟨3629526,3906576⟩,
  ⟨3629478,3906532⟩,
  ⟨3629430,3906488⟩,
  ⟨3629382,3906444⟩,
  ⟨3629334,3906401⟩,
  ⟨3629286,3906357⟩,
  ⟨3629238,3906313⟩,
  ⟨3629190,3906269⟩,
  ⟨3629142,3906225⟩,
  ⟨3629094,3906181⟩,
  ⟨3629046,3906137⟩,
  ⟨3628998,3906094⟩,
  ⟨3628950,3906050⟩,
  ⟨3628902,3906006⟩,
  ⟨3628854,3905962⟩,
  ⟨3628806,3905918⟩,
  ⟨3628758,3905874⟩,
  ⟨3628711,3905831⟩,
  ⟨3628663,3905787⟩,
  ⟨3628615,3905743⟩,
  ⟨3628567,3905699⟩,
  ⟨3628519,3905655⟩,
  ⟨3628471,3905611⟩
]

theorem screenA433200Block11008_11040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11008 screenA433200Boundary11040 screenA433200Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11008 screenA433200Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11040_11072 : List CellEndpoint := [
  ⟨3628423,3905568⟩,
  ⟨3628375,3905524⟩,
  ⟨3628327,3905480⟩,
  ⟨3628279,3905436⟩,
  ⟨3628231,3905392⟩,
  ⟨3628183,3905349⟩,
  ⟨3628135,3905305⟩,
  ⟨3628088,3905261⟩,
  ⟨3628040,3905217⟩,
  ⟨3627992,3905174⟩,
  ⟨3627944,3905130⟩,
  ⟨3627896,3905086⟩,
  ⟨3627848,3905042⟩,
  ⟨3627800,3904998⟩,
  ⟨3627752,3904955⟩,
  ⟨3627704,3904911⟩,
  ⟨3627657,3904867⟩,
  ⟨3627609,3904823⟩,
  ⟨3627561,3904780⟩,
  ⟨3627513,3904736⟩,
  ⟨3627465,3904692⟩,
  ⟨3627417,3904649⟩,
  ⟨3627369,3904605⟩,
  ⟨3627322,3904561⟩,
  ⟨3627274,3904517⟩,
  ⟨3627226,3904474⟩,
  ⟨3627178,3904430⟩,
  ⟨3627130,3904386⟩,
  ⟨3627082,3904343⟩,
  ⟨3627035,3904299⟩,
  ⟨3626987,3904255⟩,
  ⟨3626939,3904211⟩
]

theorem screenA433200Block11040_11072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11040 screenA433200Boundary11072 screenA433200Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11040 screenA433200Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11072_11104 : List CellEndpoint := [
  ⟨3626891,3904168⟩,
  ⟨3626843,3904124⟩,
  ⟨3626796,3904080⟩,
  ⟨3626748,3904037⟩,
  ⟨3626700,3903993⟩,
  ⟨3626652,3903949⟩,
  ⟨3626604,3903906⟩,
  ⟨3626557,3903862⟩,
  ⟨3626509,3903818⟩,
  ⟨3626461,3903775⟩,
  ⟨3626413,3903731⟩,
  ⟨3626365,3903687⟩,
  ⟨3626318,3903644⟩,
  ⟨3626270,3903600⟩,
  ⟨3626222,3903556⟩,
  ⟨3626174,3903513⟩,
  ⟨3626127,3903469⟩,
  ⟨3626079,3903425⟩,
  ⟨3626031,3903382⟩,
  ⟨3625983,3903338⟩,
  ⟨3625936,3903295⟩,
  ⟨3625888,3903251⟩,
  ⟨3625840,3903207⟩,
  ⟨3625792,3903164⟩,
  ⟨3625745,3903120⟩,
  ⟨3625697,3903077⟩,
  ⟨3625649,3903033⟩,
  ⟨3625601,3902989⟩,
  ⟨3625554,3902946⟩,
  ⟨3625506,3902902⟩,
  ⟨3625458,3902859⟩,
  ⟨3625411,3902815⟩
]

theorem screenA433200Block11072_11104 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11072 screenA433200Boundary11104 screenA433200Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11072 screenA433200Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11104_11136 : List CellEndpoint := [
  ⟨3625363,3902771⟩,
  ⟨3625315,3902728⟩,
  ⟨3625267,3902684⟩,
  ⟨3625220,3902641⟩,
  ⟨3625172,3902597⟩,
  ⟨3625124,3902554⟩,
  ⟨3625077,3902510⟩,
  ⟨3625029,3902466⟩,
  ⟨3624981,3902423⟩,
  ⟨3624934,3902379⟩,
  ⟨3624886,3902336⟩,
  ⟨3624838,3902292⟩,
  ⟨3624790,3902249⟩,
  ⟨3624743,3902205⟩,
  ⟨3624695,3902162⟩,
  ⟨3624648,3902118⟩,
  ⟨3624600,3902075⟩,
  ⟨3624552,3902031⟩,
  ⟨3624505,3901987⟩,
  ⟨3624457,3901944⟩,
  ⟨3624409,3901900⟩,
  ⟨3624362,3901857⟩,
  ⟨3624314,3901813⟩,
  ⟨3624266,3901770⟩,
  ⟨3624219,3901726⟩,
  ⟨3624171,3901683⟩,
  ⟨3624123,3901639⟩,
  ⟨3624076,3901596⟩,
  ⟨3624028,3901553⟩,
  ⟨3623981,3901509⟩,
  ⟨3623933,3901466⟩,
  ⟨3623885,3901422⟩
]

theorem screenA433200Block11104_11136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11104 screenA433200Boundary11136 screenA433200Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11104 screenA433200Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11136_11168 : List CellEndpoint := [
  ⟨3623838,3901379⟩,
  ⟨3623790,3901335⟩,
  ⟨3623743,3901292⟩,
  ⟨3623695,3901248⟩,
  ⟨3623647,3901205⟩,
  ⟨3623600,3901161⟩,
  ⟨3623552,3901118⟩,
  ⟨3623505,3901074⟩,
  ⟨3623457,3901031⟩,
  ⟨3623410,3900988⟩,
  ⟨3623362,3900944⟩,
  ⟨3623314,3900901⟩,
  ⟨3623267,3900857⟩,
  ⟨3623219,3900814⟩,
  ⟨3623172,3900770⟩,
  ⟨3623124,3900727⟩,
  ⟨3623077,3900684⟩,
  ⟨3623029,3900640⟩,
  ⟨3622982,3900597⟩,
  ⟨3622934,3900553⟩,
  ⟨3622887,3900510⟩,
  ⟨3622839,3900467⟩,
  ⟨3622792,3900423⟩,
  ⟨3622744,3900380⟩,
  ⟨3622697,3900336⟩,
  ⟨3622649,3900293⟩,
  ⟨3622602,3900250⟩,
  ⟨3622554,3900206⟩,
  ⟨3622507,3900163⟩,
  ⟨3622459,3900119⟩,
  ⟨3622412,3900076⟩,
  ⟨3622364,3900033⟩
]

theorem screenA433200Block11136_11168 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11136 screenA433200Boundary11168 screenA433200Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11136 screenA433200Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11168_11200 : List CellEndpoint := [
  ⟨3622317,3899989⟩,
  ⟨3622269,3899946⟩,
  ⟨3622222,3899903⟩,
  ⟨3622174,3899859⟩,
  ⟨3622127,3899816⟩,
  ⟨3622079,3899773⟩,
  ⟨3622032,3899729⟩,
  ⟨3621984,3899686⟩,
  ⟨3621937,3899643⟩,
  ⟨3621889,3899599⟩,
  ⟨3621842,3899556⟩,
  ⟨3621794,3899513⟩,
  ⟨3621747,3899469⟩,
  ⟨3621700,3899426⟩,
  ⟨3621652,3899383⟩,
  ⟨3621605,3899339⟩,
  ⟨3621557,3899296⟩,
  ⟨3621510,3899253⟩,
  ⟨3621462,3899209⟩,
  ⟨3621415,3899166⟩,
  ⟨3621367,3899123⟩,
  ⟨3621320,3899080⟩,
  ⟨3621273,3899036⟩,
  ⟨3621225,3898993⟩,
  ⟨3621178,3898950⟩,
  ⟨3621130,3898907⟩,
  ⟨3621083,3898863⟩,
  ⟨3621036,3898820⟩,
  ⟨3620988,3898777⟩,
  ⟨3620941,3898733⟩,
  ⟨3620893,3898690⟩,
  ⟨3620846,3898647⟩
]

theorem screenA433200Block11168_11200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11168 screenA433200Boundary11200 screenA433200Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11168 screenA433200Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11200_11232 : List CellEndpoint := [
  ⟨3620799,3898604⟩,
  ⟨3620751,3898560⟩,
  ⟨3620704,3898517⟩,
  ⟨3620657,3898474⟩,
  ⟨3620609,3898431⟩,
  ⟨3620562,3898387⟩,
  ⟨3620514,3898344⟩,
  ⟨3620467,3898301⟩,
  ⟨3620420,3898258⟩,
  ⟨3620372,3898215⟩,
  ⟨3620325,3898171⟩,
  ⟨3620278,3898128⟩,
  ⟨3620230,3898085⟩,
  ⟨3620183,3898042⟩,
  ⟨3620136,3897999⟩,
  ⟨3620088,3897955⟩,
  ⟨3620041,3897912⟩,
  ⟨3619994,3897869⟩,
  ⟨3619946,3897826⟩,
  ⟨3619899,3897783⟩,
  ⟨3619852,3897739⟩,
  ⟨3619804,3897696⟩,
  ⟨3619757,3897653⟩,
  ⟨3619710,3897610⟩,
  ⟨3619662,3897567⟩,
  ⟨3619615,3897524⟩,
  ⟨3619568,3897480⟩,
  ⟨3619521,3897437⟩,
  ⟨3619473,3897394⟩,
  ⟨3619426,3897351⟩,
  ⟨3619379,3897308⟩,
  ⟨3619331,3897265⟩
]

theorem screenA433200Block11200_11232 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11200 screenA433200Boundary11232 screenA433200Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11200 screenA433200Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows11232_11264 : List CellEndpoint := [
  ⟨3619284,3897222⟩,
  ⟨3619237,3897178⟩,
  ⟨3619190,3897135⟩,
  ⟨3619142,3897092⟩,
  ⟨3619095,3897049⟩,
  ⟨3619048,3897006⟩,
  ⟨3619000,3896963⟩,
  ⟨3618953,3896920⟩,
  ⟨3618906,3896877⟩,
  ⟨3618859,3896833⟩,
  ⟨3618812,3896790⟩,
  ⟨3618764,3896747⟩,
  ⟨3618717,3896704⟩,
  ⟨3618670,3896661⟩,
  ⟨3618623,3896618⟩,
  ⟨3618575,3896575⟩,
  ⟨3618528,3896532⟩,
  ⟨3618481,3896489⟩,
  ⟨3618434,3896446⟩,
  ⟨3618386,3896403⟩,
  ⟨3618339,3896359⟩,
  ⟨3618292,3896316⟩,
  ⟨3618245,3896273⟩,
  ⟨3618198,3896230⟩,
  ⟨3618150,3896187⟩,
  ⟨3618103,3896144⟩,
  ⟨3618056,3896101⟩,
  ⟨3618009,3896058⟩,
  ⟨3617962,3896015⟩,
  ⟨3617915,3895972⟩,
  ⟨3617867,3895929⟩,
  ⟨3617820,3895886⟩
]

theorem screenA433200Block11232_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11232 screenA433200Boundary11264 screenA433200Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 11232 screenA433200Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows10752_10816 : List CellEndpoint := screenA433200Rows10752_10784++screenA433200Rows10784_10816
theorem screenA433200Block10752_10816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10752 screenA433200Boundary10816 screenA433200Rows10752_10816 :=
  screenA433200Block10752_10784.append screenA433200Block10784_10816

def screenA433200Rows10816_10880 : List CellEndpoint := screenA433200Rows10816_10848++screenA433200Rows10848_10880
theorem screenA433200Block10816_10880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10816 screenA433200Boundary10880 screenA433200Rows10816_10880 :=
  screenA433200Block10816_10848.append screenA433200Block10848_10880

def screenA433200Rows10752_10880 : List CellEndpoint := screenA433200Rows10752_10816++screenA433200Rows10816_10880
theorem screenA433200Block10752_10880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10752 screenA433200Boundary10880 screenA433200Rows10752_10880 :=
  screenA433200Block10752_10816.append screenA433200Block10816_10880

def screenA433200Rows10880_10944 : List CellEndpoint := screenA433200Rows10880_10912++screenA433200Rows10912_10944
theorem screenA433200Block10880_10944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10880 screenA433200Boundary10944 screenA433200Rows10880_10944 :=
  screenA433200Block10880_10912.append screenA433200Block10912_10944

def screenA433200Rows10944_11008 : List CellEndpoint := screenA433200Rows10944_10976++screenA433200Rows10976_11008
theorem screenA433200Block10944_11008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10944 screenA433200Boundary11008 screenA433200Rows10944_11008 :=
  screenA433200Block10944_10976.append screenA433200Block10976_11008

def screenA433200Rows10880_11008 : List CellEndpoint := screenA433200Rows10880_10944++screenA433200Rows10944_11008
theorem screenA433200Block10880_11008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10880 screenA433200Boundary11008 screenA433200Rows10880_11008 :=
  screenA433200Block10880_10944.append screenA433200Block10944_11008

def screenA433200Rows10752_11008 : List CellEndpoint := screenA433200Rows10752_10880++screenA433200Rows10880_11008
theorem screenA433200Block10752_11008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10752 screenA433200Boundary11008 screenA433200Rows10752_11008 :=
  screenA433200Block10752_10880.append screenA433200Block10880_11008

def screenA433200Rows11008_11072 : List CellEndpoint := screenA433200Rows11008_11040++screenA433200Rows11040_11072
theorem screenA433200Block11008_11072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11008 screenA433200Boundary11072 screenA433200Rows11008_11072 :=
  screenA433200Block11008_11040.append screenA433200Block11040_11072

def screenA433200Rows11072_11136 : List CellEndpoint := screenA433200Rows11072_11104++screenA433200Rows11104_11136
theorem screenA433200Block11072_11136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11072 screenA433200Boundary11136 screenA433200Rows11072_11136 :=
  screenA433200Block11072_11104.append screenA433200Block11104_11136

def screenA433200Rows11008_11136 : List CellEndpoint := screenA433200Rows11008_11072++screenA433200Rows11072_11136
theorem screenA433200Block11008_11136 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11008 screenA433200Boundary11136 screenA433200Rows11008_11136 :=
  screenA433200Block11008_11072.append screenA433200Block11072_11136

def screenA433200Rows11136_11200 : List CellEndpoint := screenA433200Rows11136_11168++screenA433200Rows11168_11200
theorem screenA433200Block11136_11200 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11136 screenA433200Boundary11200 screenA433200Rows11136_11200 :=
  screenA433200Block11136_11168.append screenA433200Block11168_11200

def screenA433200Rows11200_11264 : List CellEndpoint := screenA433200Rows11200_11232++screenA433200Rows11232_11264
theorem screenA433200Block11200_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11200 screenA433200Boundary11264 screenA433200Rows11200_11264 :=
  screenA433200Block11200_11232.append screenA433200Block11232_11264

def screenA433200Rows11136_11264 : List CellEndpoint := screenA433200Rows11136_11200++screenA433200Rows11200_11264
theorem screenA433200Block11136_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11136 screenA433200Boundary11264 screenA433200Rows11136_11264 :=
  screenA433200Block11136_11200.append screenA433200Block11200_11264

def screenA433200Rows11008_11264 : List CellEndpoint := screenA433200Rows11008_11136++screenA433200Rows11136_11264
theorem screenA433200Block11008_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary11008 screenA433200Boundary11264 screenA433200Rows11008_11264 :=
  screenA433200Block11008_11136.append screenA433200Block11136_11264

def screenA433200Rows10752_11264 : List CellEndpoint := screenA433200Rows10752_11008++screenA433200Rows11008_11264
theorem screenA433200Block10752_11264 : GridCertificateBlock screenA433200Parameters screenA433200Boundary10752 screenA433200Boundary11264 screenA433200Rows10752_11264 :=
  screenA433200Block10752_11008.append screenA433200Block11008_11264

end V8.RealModel.ScreenGrid
