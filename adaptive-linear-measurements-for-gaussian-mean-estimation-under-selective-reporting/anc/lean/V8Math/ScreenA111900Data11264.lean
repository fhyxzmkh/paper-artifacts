import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows11264_11296 : List CellEndpoint := [
  ⟨3224806,3531856⟩,
  ⟨3224753,3531809⟩,
  ⟨3224701,3531762⟩,
  ⟨3224648,3531715⟩,
  ⟨3224596,3531668⟩,
  ⟨3224543,3531621⟩,
  ⟨3224491,3531575⟩,
  ⟨3224438,3531528⟩,
  ⟨3224386,3531481⟩,
  ⟨3224333,3531434⟩,
  ⟨3224281,3531387⟩,
  ⟨3224228,3531340⟩,
  ⟨3224176,3531293⟩,
  ⟨3224123,3531246⟩,
  ⟨3224071,3531199⟩,
  ⟨3224018,3531152⟩,
  ⟨3223966,3531105⟩,
  ⟨3223913,3531058⟩,
  ⟨3223861,3531012⟩,
  ⟨3223808,3530965⟩,
  ⟨3223756,3530918⟩,
  ⟨3223704,3530871⟩,
  ⟨3223651,3530824⟩,
  ⟨3223599,3530777⟩,
  ⟨3223546,3530730⟩,
  ⟨3223494,3530683⟩,
  ⟨3223441,3530637⟩,
  ⟨3223389,3530590⟩,
  ⟨3223337,3530543⟩,
  ⟨3223284,3530496⟩,
  ⟨3223232,3530449⟩,
  ⟨3223179,3530402⟩
]

theorem screenA111900Block11264_11296 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11264 screenA111900Boundary11296 screenA111900Rows11264_11296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11264 screenA111900Rows11264_11296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11296_11328 : List CellEndpoint := [
  ⟨3223127,3530355⟩,
  ⟨3223074,3530309⟩,
  ⟨3223022,3530262⟩,
  ⟨3222970,3530215⟩,
  ⟨3222917,3530168⟩,
  ⟨3222865,3530121⟩,
  ⟨3222813,3530075⟩,
  ⟨3222760,3530028⟩,
  ⟨3222708,3529981⟩,
  ⟨3222655,3529934⟩,
  ⟨3222603,3529887⟩,
  ⟨3222551,3529840⟩,
  ⟨3222498,3529794⟩,
  ⟨3222446,3529747⟩,
  ⟨3222394,3529700⟩,
  ⟨3222341,3529653⟩,
  ⟨3222289,3529607⟩,
  ⟨3222236,3529560⟩,
  ⟨3222184,3529513⟩,
  ⟨3222132,3529466⟩,
  ⟨3222079,3529419⟩,
  ⟨3222027,3529373⟩,
  ⟨3221975,3529326⟩,
  ⟨3221922,3529279⟩,
  ⟨3221870,3529232⟩,
  ⟨3221818,3529186⟩,
  ⟨3221766,3529139⟩,
  ⟨3221713,3529092⟩,
  ⟨3221661,3529045⟩,
  ⟨3221609,3528999⟩,
  ⟨3221556,3528952⟩,
  ⟨3221504,3528905⟩
]

theorem screenA111900Block11296_11328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11296 screenA111900Boundary11328 screenA111900Rows11296_11328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11296 screenA111900Rows11296_11328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11328_11360 : List CellEndpoint := [
  ⟨3221452,3528858⟩,
  ⟨3221399,3528812⟩,
  ⟨3221347,3528765⟩,
  ⟨3221295,3528718⟩,
  ⟨3221243,3528672⟩,
  ⟨3221190,3528625⟩,
  ⟨3221138,3528578⟩,
  ⟨3221086,3528531⟩,
  ⟨3221033,3528485⟩,
  ⟨3220981,3528438⟩,
  ⟨3220929,3528391⟩,
  ⟨3220877,3528345⟩,
  ⟨3220824,3528298⟩,
  ⟨3220772,3528251⟩,
  ⟨3220720,3528205⟩,
  ⟨3220668,3528158⟩,
  ⟨3220615,3528111⟩,
  ⟨3220563,3528065⟩,
  ⟨3220511,3528018⟩,
  ⟨3220459,3527971⟩,
  ⟨3220406,3527925⟩,
  ⟨3220354,3527878⟩,
  ⟨3220302,3527831⟩,
  ⟨3220250,3527785⟩,
  ⟨3220198,3527738⟩,
  ⟨3220145,3527691⟩,
  ⟨3220093,3527645⟩,
  ⟨3220041,3527598⟩,
  ⟨3219989,3527552⟩,
  ⟨3219937,3527505⟩,
  ⟨3219884,3527458⟩,
  ⟨3219832,3527412⟩
]

theorem screenA111900Block11328_11360 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11328 screenA111900Boundary11360 screenA111900Rows11328_11360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11328 screenA111900Rows11328_11360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11360_11392 : List CellEndpoint := [
  ⟨3219780,3527365⟩,
  ⟨3219728,3527318⟩,
  ⟨3219676,3527272⟩,
  ⟨3219624,3527225⟩,
  ⟨3219571,3527179⟩,
  ⟨3219519,3527132⟩,
  ⟨3219467,3527086⟩,
  ⟨3219415,3527039⟩,
  ⟨3219363,3526992⟩,
  ⟨3219311,3526946⟩,
  ⟨3219258,3526899⟩,
  ⟨3219206,3526853⟩,
  ⟨3219154,3526806⟩,
  ⟨3219102,3526759⟩,
  ⟨3219050,3526713⟩,
  ⟨3218998,3526666⟩,
  ⟨3218946,3526620⟩,
  ⟨3218893,3526573⟩,
  ⟨3218841,3526527⟩,
  ⟨3218789,3526480⟩,
  ⟨3218737,3526434⟩,
  ⟨3218685,3526387⟩,
  ⟨3218633,3526341⟩,
  ⟨3218581,3526294⟩,
  ⟨3218529,3526247⟩,
  ⟨3218477,3526201⟩,
  ⟨3218425,3526154⟩,
  ⟨3218372,3526108⟩,
  ⟨3218320,3526061⟩,
  ⟨3218268,3526015⟩,
  ⟨3218216,3525968⟩,
  ⟨3218164,3525922⟩
]

theorem screenA111900Block11360_11392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11360 screenA111900Boundary11392 screenA111900Rows11360_11392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11360 screenA111900Rows11360_11392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11392_11424 : List CellEndpoint := [
  ⟨3218112,3525875⟩,
  ⟨3218060,3525829⟩,
  ⟨3218008,3525782⟩,
  ⟨3217956,3525736⟩,
  ⟨3217904,3525689⟩,
  ⟨3217852,3525643⟩,
  ⟨3217800,3525596⟩,
  ⟨3217748,3525550⟩,
  ⟨3217696,3525504⟩,
  ⟨3217644,3525457⟩,
  ⟨3217592,3525411⟩,
  ⟨3217540,3525364⟩,
  ⟨3217487,3525318⟩,
  ⟨3217435,3525271⟩,
  ⟨3217383,3525225⟩,
  ⟨3217331,3525178⟩,
  ⟨3217279,3525132⟩,
  ⟨3217227,3525085⟩,
  ⟨3217175,3525039⟩,
  ⟨3217123,3524993⟩,
  ⟨3217071,3524946⟩,
  ⟨3217019,3524900⟩,
  ⟨3216967,3524853⟩,
  ⟨3216915,3524807⟩,
  ⟨3216863,3524761⟩,
  ⟨3216811,3524714⟩,
  ⟨3216759,3524668⟩,
  ⟨3216707,3524621⟩,
  ⟨3216655,3524575⟩,
  ⟨3216603,3524528⟩,
  ⟨3216551,3524482⟩,
  ⟨3216499,3524436⟩
]

theorem screenA111900Block11392_11424 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11392 screenA111900Boundary11424 screenA111900Rows11392_11424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11392 screenA111900Rows11392_11424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11424_11456 : List CellEndpoint := [
  ⟨3216447,3524389⟩,
  ⟨3216396,3524343⟩,
  ⟨3216344,3524297⟩,
  ⟨3216292,3524250⟩,
  ⟨3216240,3524204⟩,
  ⟨3216188,3524157⟩,
  ⟨3216136,3524111⟩,
  ⟨3216084,3524065⟩,
  ⟨3216032,3524018⟩,
  ⟨3215980,3523972⟩,
  ⟨3215928,3523926⟩,
  ⟨3215876,3523879⟩,
  ⟨3215824,3523833⟩,
  ⟨3215772,3523787⟩,
  ⟨3215720,3523740⟩,
  ⟨3215668,3523694⟩,
  ⟨3215616,3523648⟩,
  ⟨3215565,3523601⟩,
  ⟨3215513,3523555⟩,
  ⟨3215461,3523509⟩,
  ⟨3215409,3523462⟩,
  ⟨3215357,3523416⟩,
  ⟨3215305,3523370⟩,
  ⟨3215253,3523323⟩,
  ⟨3215201,3523277⟩,
  ⟨3215149,3523231⟩,
  ⟨3215098,3523185⟩,
  ⟨3215046,3523138⟩,
  ⟨3214994,3523092⟩,
  ⟨3214942,3523046⟩,
  ⟨3214890,3522999⟩,
  ⟨3214838,3522953⟩
]

theorem screenA111900Block11424_11456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11424 screenA111900Boundary11456 screenA111900Rows11424_11456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11424 screenA111900Rows11424_11456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11456_11488 : List CellEndpoint := [
  ⟨3214786,3522907⟩,
  ⟨3214734,3522861⟩,
  ⟨3214683,3522814⟩,
  ⟨3214631,3522768⟩,
  ⟨3214579,3522722⟩,
  ⟨3214527,3522676⟩,
  ⟨3214475,3522629⟩,
  ⟨3214423,3522583⟩,
  ⟨3214372,3522537⟩,
  ⟨3214320,3522491⟩,
  ⟨3214268,3522444⟩,
  ⟨3214216,3522398⟩,
  ⟨3214164,3522352⟩,
  ⟨3214113,3522306⟩,
  ⟨3214061,3522259⟩,
  ⟨3214009,3522213⟩,
  ⟨3213957,3522167⟩,
  ⟨3213905,3522121⟩,
  ⟨3213854,3522075⟩,
  ⟨3213802,3522028⟩,
  ⟨3213750,3521982⟩,
  ⟨3213698,3521936⟩,
  ⟨3213646,3521890⟩,
  ⟨3213595,3521844⟩,
  ⟨3213543,3521797⟩,
  ⟨3213491,3521751⟩,
  ⟨3213439,3521705⟩,
  ⟨3213388,3521659⟩,
  ⟨3213336,3521613⟩,
  ⟨3213284,3521566⟩,
  ⟨3213232,3521520⟩,
  ⟨3213181,3521474⟩
]

theorem screenA111900Block11456_11488 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11456 screenA111900Boundary11488 screenA111900Rows11456_11488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11456 screenA111900Rows11456_11488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11488_11520 : List CellEndpoint := [
  ⟨3213129,3521428⟩,
  ⟨3213077,3521382⟩,
  ⟨3213025,3521336⟩,
  ⟨3212974,3521289⟩,
  ⟨3212922,3521243⟩,
  ⟨3212870,3521197⟩,
  ⟨3212818,3521151⟩,
  ⟨3212767,3521105⟩,
  ⟨3212715,3521059⟩,
  ⟨3212663,3521013⟩,
  ⟨3212612,3520967⟩,
  ⟨3212560,3520920⟩,
  ⟨3212508,3520874⟩,
  ⟨3212457,3520828⟩,
  ⟨3212405,3520782⟩,
  ⟨3212353,3520736⟩,
  ⟨3212301,3520690⟩,
  ⟨3212250,3520644⟩,
  ⟨3212198,3520598⟩,
  ⟨3212146,3520552⟩,
  ⟨3212095,3520505⟩,
  ⟨3212043,3520459⟩,
  ⟨3211991,3520413⟩,
  ⟨3211940,3520367⟩,
  ⟨3211888,3520321⟩,
  ⟨3211836,3520275⟩,
  ⟨3211785,3520229⟩,
  ⟨3211733,3520183⟩,
  ⟨3211682,3520137⟩,
  ⟨3211630,3520091⟩,
  ⟨3211578,3520045⟩,
  ⟨3211527,3519999⟩
]

theorem screenA111900Block11488_11520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11488 screenA111900Boundary11520 screenA111900Rows11488_11520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11488 screenA111900Rows11488_11520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11520_11552 : List CellEndpoint := [
  ⟨3211475,3519953⟩,
  ⟨3211423,3519907⟩,
  ⟨3211372,3519861⟩,
  ⟨3211320,3519815⟩,
  ⟨3211268,3519768⟩,
  ⟨3211217,3519722⟩,
  ⟨3211165,3519676⟩,
  ⟨3211114,3519630⟩,
  ⟨3211062,3519584⟩,
  ⟨3211010,3519538⟩,
  ⟨3210959,3519492⟩,
  ⟨3210907,3519446⟩,
  ⟨3210855,3519400⟩,
  ⟨3210804,3519354⟩,
  ⟨3210752,3519308⟩,
  ⟨3210701,3519262⟩,
  ⟨3210649,3519216⟩,
  ⟨3210597,3519170⟩,
  ⟨3210546,3519124⟩,
  ⟨3210494,3519078⟩,
  ⟨3210443,3519032⟩,
  ⟨3210391,3518986⟩,
  ⟨3210340,3518940⟩,
  ⟨3210288,3518894⟩,
  ⟨3210236,3518848⟩,
  ⟨3210185,3518803⟩,
  ⟨3210133,3518757⟩,
  ⟨3210082,3518711⟩,
  ⟨3210030,3518665⟩,
  ⟨3209979,3518619⟩,
  ⟨3209927,3518573⟩,
  ⟨3209876,3518527⟩
]

theorem screenA111900Block11520_11552 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11520 screenA111900Boundary11552 screenA111900Rows11520_11552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11520 screenA111900Rows11520_11552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11552_11584 : List CellEndpoint := [
  ⟨3209824,3518481⟩,
  ⟨3209773,3518435⟩,
  ⟨3209721,3518389⟩,
  ⟨3209669,3518343⟩,
  ⟨3209618,3518297⟩,
  ⟨3209566,3518251⟩,
  ⟨3209515,3518205⟩,
  ⟨3209463,3518159⟩,
  ⟨3209412,3518113⟩,
  ⟨3209360,3518068⟩,
  ⟨3209309,3518022⟩,
  ⟨3209257,3517976⟩,
  ⟨3209206,3517930⟩,
  ⟨3209154,3517884⟩,
  ⟨3209103,3517838⟩,
  ⟨3209051,3517792⟩,
  ⟨3209000,3517746⟩,
  ⟨3208948,3517700⟩,
  ⟨3208897,3517655⟩,
  ⟨3208846,3517609⟩,
  ⟨3208794,3517563⟩,
  ⟨3208743,3517517⟩,
  ⟨3208691,3517471⟩,
  ⟨3208640,3517425⟩,
  ⟨3208588,3517379⟩,
  ⟨3208537,3517334⟩,
  ⟨3208485,3517288⟩,
  ⟨3208434,3517242⟩,
  ⟨3208382,3517196⟩,
  ⟨3208331,3517150⟩,
  ⟨3208280,3517104⟩,
  ⟨3208228,3517058⟩
]

theorem screenA111900Block11552_11584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11552 screenA111900Boundary11584 screenA111900Rows11552_11584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11552 screenA111900Rows11552_11584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11584_11616 : List CellEndpoint := [
  ⟨3208177,3517013⟩,
  ⟨3208125,3516967⟩,
  ⟨3208074,3516921⟩,
  ⟨3208022,3516875⟩,
  ⟨3207971,3516829⟩,
  ⟨3207920,3516784⟩,
  ⟨3207868,3516738⟩,
  ⟨3207817,3516692⟩,
  ⟨3207765,3516646⟩,
  ⟨3207714,3516600⟩,
  ⟨3207663,3516555⟩,
  ⟨3207611,3516509⟩,
  ⟨3207560,3516463⟩,
  ⟨3207509,3516417⟩,
  ⟨3207457,3516371⟩,
  ⟨3207406,3516326⟩,
  ⟨3207354,3516280⟩,
  ⟨3207303,3516234⟩,
  ⟨3207252,3516188⟩,
  ⟨3207200,3516143⟩,
  ⟨3207149,3516097⟩,
  ⟨3207098,3516051⟩,
  ⟨3207046,3516005⟩,
  ⟨3206995,3515960⟩,
  ⟨3206944,3515914⟩,
  ⟨3206892,3515868⟩,
  ⟨3206841,3515822⟩,
  ⟨3206790,3515777⟩,
  ⟨3206738,3515731⟩,
  ⟨3206687,3515685⟩,
  ⟨3206636,3515639⟩,
  ⟨3206584,3515594⟩
]

theorem screenA111900Block11584_11616 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11584 screenA111900Boundary11616 screenA111900Rows11584_11616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11584 screenA111900Rows11584_11616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11616_11648 : List CellEndpoint := [
  ⟨3206533,3515548⟩,
  ⟨3206482,3515502⟩,
  ⟨3206430,3515456⟩,
  ⟨3206379,3515411⟩,
  ⟨3206328,3515365⟩,
  ⟨3206277,3515319⟩,
  ⟨3206225,3515274⟩,
  ⟨3206174,3515228⟩,
  ⟨3206123,3515182⟩,
  ⟨3206071,3515137⟩,
  ⟨3206020,3515091⟩,
  ⟨3205969,3515045⟩,
  ⟨3205918,3515000⟩,
  ⟨3205866,3514954⟩,
  ⟨3205815,3514908⟩,
  ⟨3205764,3514863⟩,
  ⟨3205712,3514817⟩,
  ⟨3205661,3514771⟩,
  ⟨3205610,3514726⟩,
  ⟨3205559,3514680⟩,
  ⟨3205507,3514634⟩,
  ⟨3205456,3514589⟩,
  ⟨3205405,3514543⟩,
  ⟨3205354,3514497⟩,
  ⟨3205302,3514452⟩,
  ⟨3205251,3514406⟩,
  ⟨3205200,3514360⟩,
  ⟨3205149,3514315⟩,
  ⟨3205098,3514269⟩,
  ⟨3205046,3514224⟩,
  ⟨3204995,3514178⟩,
  ⟨3204944,3514132⟩
]

theorem screenA111900Block11616_11648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11616 screenA111900Boundary11648 screenA111900Rows11616_11648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11616 screenA111900Rows11616_11648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11648_11680 : List CellEndpoint := [
  ⟨3204893,3514087⟩,
  ⟨3204841,3514041⟩,
  ⟨3204790,3513995⟩,
  ⟨3204739,3513950⟩,
  ⟨3204688,3513904⟩,
  ⟨3204637,3513859⟩,
  ⟨3204585,3513813⟩,
  ⟨3204534,3513768⟩,
  ⟨3204483,3513722⟩,
  ⟨3204432,3513676⟩,
  ⟨3204381,3513631⟩,
  ⟨3204330,3513585⟩,
  ⟨3204278,3513540⟩,
  ⟨3204227,3513494⟩,
  ⟨3204176,3513448⟩,
  ⟨3204125,3513403⟩,
  ⟨3204074,3513357⟩,
  ⟨3204022,3513312⟩,
  ⟨3203971,3513266⟩,
  ⟨3203920,3513221⟩,
  ⟨3203869,3513175⟩,
  ⟨3203818,3513130⟩,
  ⟨3203767,3513084⟩,
  ⟨3203716,3513039⟩,
  ⟨3203664,3512993⟩,
  ⟨3203613,3512948⟩,
  ⟨3203562,3512902⟩,
  ⟨3203511,3512856⟩,
  ⟨3203460,3512811⟩,
  ⟨3203409,3512765⟩,
  ⟨3203358,3512720⟩,
  ⟨3203307,3512674⟩
]

theorem screenA111900Block11648_11680 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11648 screenA111900Boundary11680 screenA111900Rows11648_11680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11648 screenA111900Rows11648_11680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11680_11712 : List CellEndpoint := [
  ⟨3203255,3512629⟩,
  ⟨3203204,3512583⟩,
  ⟨3203153,3512538⟩,
  ⟨3203102,3512492⟩,
  ⟨3203051,3512447⟩,
  ⟨3203000,3512401⟩,
  ⟨3202949,3512356⟩,
  ⟨3202898,3512311⟩,
  ⟨3202847,3512265⟩,
  ⟨3202796,3512220⟩,
  ⟨3202745,3512174⟩,
  ⟨3202694,3512129⟩,
  ⟨3202642,3512083⟩,
  ⟨3202591,3512038⟩,
  ⟨3202540,3511992⟩,
  ⟨3202489,3511947⟩,
  ⟨3202438,3511901⟩,
  ⟨3202387,3511856⟩,
  ⟨3202336,3511810⟩,
  ⟨3202285,3511765⟩,
  ⟨3202234,3511720⟩,
  ⟨3202183,3511674⟩,
  ⟨3202132,3511629⟩,
  ⟨3202081,3511583⟩,
  ⟨3202030,3511538⟩,
  ⟨3201979,3511492⟩,
  ⟨3201928,3511447⟩,
  ⟨3201877,3511402⟩,
  ⟨3201826,3511356⟩,
  ⟨3201775,3511311⟩,
  ⟨3201724,3511265⟩,
  ⟨3201673,3511220⟩
]

theorem screenA111900Block11680_11712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11680 screenA111900Boundary11712 screenA111900Rows11680_11712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11680 screenA111900Rows11680_11712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11712_11744 : List CellEndpoint := [
  ⟨3201622,3511175⟩,
  ⟨3201571,3511129⟩,
  ⟨3201520,3511084⟩,
  ⟨3201469,3511038⟩,
  ⟨3201418,3510993⟩,
  ⟨3201367,3510948⟩,
  ⟨3201316,3510902⟩,
  ⟨3201265,3510857⟩,
  ⟨3201214,3510812⟩,
  ⟨3201163,3510766⟩,
  ⟨3201112,3510721⟩,
  ⟨3201061,3510676⟩,
  ⟨3201010,3510630⟩,
  ⟨3200959,3510585⟩,
  ⟨3200908,3510539⟩,
  ⟨3200857,3510494⟩,
  ⟨3200806,3510449⟩,
  ⟨3200755,3510403⟩,
  ⟨3200704,3510358⟩,
  ⟨3200653,3510313⟩,
  ⟨3200602,3510267⟩,
  ⟨3200551,3510222⟩,
  ⟨3200501,3510177⟩,
  ⟨3200450,3510131⟩,
  ⟨3200399,3510086⟩,
  ⟨3200348,3510041⟩,
  ⟨3200297,3509996⟩,
  ⟨3200246,3509950⟩,
  ⟨3200195,3509905⟩,
  ⟨3200144,3509860⟩,
  ⟨3200093,3509814⟩,
  ⟨3200042,3509769⟩
]

theorem screenA111900Block11712_11744 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11712 screenA111900Boundary11744 screenA111900Rows11712_11744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11712 screenA111900Rows11712_11744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11744_11776 : List CellEndpoint := [
  ⟨3199991,3509724⟩,
  ⟨3199940,3509678⟩,
  ⟨3199890,3509633⟩,
  ⟨3199839,3509588⟩,
  ⟨3199788,3509543⟩,
  ⟨3199737,3509497⟩,
  ⟨3199686,3509452⟩,
  ⟨3199635,3509407⟩,
  ⟨3199584,3509362⟩,
  ⟨3199533,3509316⟩,
  ⟨3199483,3509271⟩,
  ⟨3199432,3509226⟩,
  ⟨3199381,3509181⟩,
  ⟨3199330,3509135⟩,
  ⟨3199279,3509090⟩,
  ⟨3199228,3509045⟩,
  ⟨3199177,3509000⟩,
  ⟨3199127,3508954⟩,
  ⟨3199076,3508909⟩,
  ⟨3199025,3508864⟩,
  ⟨3198974,3508819⟩,
  ⟨3198923,3508774⟩,
  ⟨3198872,3508728⟩,
  ⟨3198822,3508683⟩,
  ⟨3198771,3508638⟩,
  ⟨3198720,3508593⟩,
  ⟨3198669,3508547⟩,
  ⟨3198618,3508502⟩,
  ⟨3198567,3508457⟩,
  ⟨3198517,3508412⟩,
  ⟨3198466,3508367⟩,
  ⟨3198415,3508322⟩
]

theorem screenA111900Block11744_11776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11744 screenA111900Boundary11776 screenA111900Rows11744_11776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 11744 screenA111900Rows11744_11776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows11264_11328 : List CellEndpoint := screenA111900Rows11264_11296++screenA111900Rows11296_11328
theorem screenA111900Block11264_11328 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11264 screenA111900Boundary11328 screenA111900Rows11264_11328 :=
  screenA111900Block11264_11296.append screenA111900Block11296_11328

def screenA111900Rows11328_11392 : List CellEndpoint := screenA111900Rows11328_11360++screenA111900Rows11360_11392
theorem screenA111900Block11328_11392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11328 screenA111900Boundary11392 screenA111900Rows11328_11392 :=
  screenA111900Block11328_11360.append screenA111900Block11360_11392

def screenA111900Rows11264_11392 : List CellEndpoint := screenA111900Rows11264_11328++screenA111900Rows11328_11392
theorem screenA111900Block11264_11392 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11264 screenA111900Boundary11392 screenA111900Rows11264_11392 :=
  screenA111900Block11264_11328.append screenA111900Block11328_11392

def screenA111900Rows11392_11456 : List CellEndpoint := screenA111900Rows11392_11424++screenA111900Rows11424_11456
theorem screenA111900Block11392_11456 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11392 screenA111900Boundary11456 screenA111900Rows11392_11456 :=
  screenA111900Block11392_11424.append screenA111900Block11424_11456

def screenA111900Rows11456_11520 : List CellEndpoint := screenA111900Rows11456_11488++screenA111900Rows11488_11520
theorem screenA111900Block11456_11520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11456 screenA111900Boundary11520 screenA111900Rows11456_11520 :=
  screenA111900Block11456_11488.append screenA111900Block11488_11520

def screenA111900Rows11392_11520 : List CellEndpoint := screenA111900Rows11392_11456++screenA111900Rows11456_11520
theorem screenA111900Block11392_11520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11392 screenA111900Boundary11520 screenA111900Rows11392_11520 :=
  screenA111900Block11392_11456.append screenA111900Block11456_11520

def screenA111900Rows11264_11520 : List CellEndpoint := screenA111900Rows11264_11392++screenA111900Rows11392_11520
theorem screenA111900Block11264_11520 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11264 screenA111900Boundary11520 screenA111900Rows11264_11520 :=
  screenA111900Block11264_11392.append screenA111900Block11392_11520

def screenA111900Rows11520_11584 : List CellEndpoint := screenA111900Rows11520_11552++screenA111900Rows11552_11584
theorem screenA111900Block11520_11584 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11520 screenA111900Boundary11584 screenA111900Rows11520_11584 :=
  screenA111900Block11520_11552.append screenA111900Block11552_11584

def screenA111900Rows11584_11648 : List CellEndpoint := screenA111900Rows11584_11616++screenA111900Rows11616_11648
theorem screenA111900Block11584_11648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11584 screenA111900Boundary11648 screenA111900Rows11584_11648 :=
  screenA111900Block11584_11616.append screenA111900Block11616_11648

def screenA111900Rows11520_11648 : List CellEndpoint := screenA111900Rows11520_11584++screenA111900Rows11584_11648
theorem screenA111900Block11520_11648 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11520 screenA111900Boundary11648 screenA111900Rows11520_11648 :=
  screenA111900Block11520_11584.append screenA111900Block11584_11648

def screenA111900Rows11648_11712 : List CellEndpoint := screenA111900Rows11648_11680++screenA111900Rows11680_11712
theorem screenA111900Block11648_11712 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11648 screenA111900Boundary11712 screenA111900Rows11648_11712 :=
  screenA111900Block11648_11680.append screenA111900Block11680_11712

def screenA111900Rows11712_11776 : List CellEndpoint := screenA111900Rows11712_11744++screenA111900Rows11744_11776
theorem screenA111900Block11712_11776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11712 screenA111900Boundary11776 screenA111900Rows11712_11776 :=
  screenA111900Block11712_11744.append screenA111900Block11744_11776

def screenA111900Rows11648_11776 : List CellEndpoint := screenA111900Rows11648_11712++screenA111900Rows11712_11776
theorem screenA111900Block11648_11776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11648 screenA111900Boundary11776 screenA111900Rows11648_11776 :=
  screenA111900Block11648_11712.append screenA111900Block11712_11776

def screenA111900Rows11520_11776 : List CellEndpoint := screenA111900Rows11520_11648++screenA111900Rows11648_11776
theorem screenA111900Block11520_11776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11520 screenA111900Boundary11776 screenA111900Rows11520_11776 :=
  screenA111900Block11520_11648.append screenA111900Block11648_11776

def screenA111900Rows11264_11776 : List CellEndpoint := screenA111900Rows11264_11520++screenA111900Rows11520_11776
theorem screenA111900Block11264_11776 : GridCertificateBlock screenA111900Parameters screenA111900Boundary11264 screenA111900Boundary11776 screenA111900Rows11264_11776 :=
  screenA111900Block11264_11520.append screenA111900Block11520_11776

end V8.RealModel.ScreenGrid
