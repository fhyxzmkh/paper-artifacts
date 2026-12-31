import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows10752_10784 : List CellEndpoint := [
  ⟨3286896,3588965⟩,
  ⟨3286842,3588917⟩,
  ⟨3286788,3588868⟩,
  ⟨3286734,3588820⟩,
  ⟨3286680,3588771⟩,
  ⟨3286626,3588723⟩,
  ⟨3286572,3588674⟩,
  ⟨3286518,3588626⟩,
  ⟨3286464,3588577⟩,
  ⟨3286410,3588529⟩,
  ⟨3286356,3588480⟩,
  ⟨3286302,3588432⟩,
  ⟨3286248,3588383⟩,
  ⟨3286194,3588335⟩,
  ⟨3286140,3588287⟩,
  ⟨3286086,3588238⟩,
  ⟨3286032,3588190⟩,
  ⟨3285978,3588141⟩,
  ⟨3285924,3588093⟩,
  ⟨3285870,3588044⟩,
  ⟨3285816,3587996⟩,
  ⟨3285762,3587948⟩,
  ⟨3285708,3587899⟩,
  ⟨3285654,3587851⟩,
  ⟨3285600,3587802⟩,
  ⟨3285546,3587754⟩,
  ⟨3285493,3587706⟩,
  ⟨3285439,3587657⟩,
  ⟨3285385,3587609⟩,
  ⟨3285331,3587560⟩,
  ⟨3285277,3587512⟩,
  ⟨3285223,3587464⟩
]

theorem screenA125000Block10752_10784 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10752 screenA125000Boundary10784 screenA125000Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10752 screenA125000Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10784_10816 : List CellEndpoint := [
  ⟨3285169,3587415⟩,
  ⟨3285115,3587367⟩,
  ⟨3285061,3587318⟩,
  ⟨3285008,3587270⟩,
  ⟨3284954,3587222⟩,
  ⟨3284900,3587173⟩,
  ⟨3284846,3587125⟩,
  ⟨3284792,3587077⟩,
  ⟨3284738,3587028⟩,
  ⟨3284684,3586980⟩,
  ⟨3284630,3586932⟩,
  ⟨3284577,3586883⟩,
  ⟨3284523,3586835⟩,
  ⟨3284469,3586787⟩,
  ⟨3284415,3586738⟩,
  ⟨3284361,3586690⟩,
  ⟨3284307,3586642⟩,
  ⟨3284254,3586593⟩,
  ⟨3284200,3586545⟩,
  ⟨3284146,3586497⟩,
  ⟨3284092,3586449⟩,
  ⟨3284038,3586400⟩,
  ⟨3283985,3586352⟩,
  ⟨3283931,3586304⟩,
  ⟨3283877,3586255⟩,
  ⟨3283823,3586207⟩,
  ⟨3283769,3586159⟩,
  ⟨3283716,3586111⟩,
  ⟨3283662,3586062⟩,
  ⟨3283608,3586014⟩,
  ⟨3283554,3585966⟩,
  ⟨3283500,3585917⟩
]

theorem screenA125000Block10784_10816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10784 screenA125000Boundary10816 screenA125000Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10784 screenA125000Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10816_10848 : List CellEndpoint := [
  ⟨3283447,3585869⟩,
  ⟨3283393,3585821⟩,
  ⟨3283339,3585773⟩,
  ⟨3283285,3585725⟩,
  ⟨3283232,3585676⟩,
  ⟨3283178,3585628⟩,
  ⟨3283124,3585580⟩,
  ⟨3283070,3585532⟩,
  ⟨3283017,3585483⟩,
  ⟨3282963,3585435⟩,
  ⟨3282909,3585387⟩,
  ⟨3282856,3585339⟩,
  ⟨3282802,3585291⟩,
  ⟨3282748,3585242⟩,
  ⟨3282694,3585194⟩,
  ⟨3282641,3585146⟩,
  ⟨3282587,3585098⟩,
  ⟨3282533,3585050⟩,
  ⟨3282480,3585001⟩,
  ⟨3282426,3584953⟩,
  ⟨3282372,3584905⟩,
  ⟨3282319,3584857⟩,
  ⟨3282265,3584809⟩,
  ⟨3282211,3584761⟩,
  ⟨3282158,3584712⟩,
  ⟨3282104,3584664⟩,
  ⟨3282050,3584616⟩,
  ⟨3281997,3584568⟩,
  ⟨3281943,3584520⟩,
  ⟨3281889,3584472⟩,
  ⟨3281836,3584424⟩,
  ⟨3281782,3584375⟩
]

theorem screenA125000Block10816_10848 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10816 screenA125000Boundary10848 screenA125000Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10816 screenA125000Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10848_10880 : List CellEndpoint := [
  ⟨3281728,3584327⟩,
  ⟨3281675,3584279⟩,
  ⟨3281621,3584231⟩,
  ⟨3281567,3584183⟩,
  ⟨3281514,3584135⟩,
  ⟨3281460,3584087⟩,
  ⟨3281406,3584039⟩,
  ⟨3281353,3583990⟩,
  ⟨3281299,3583942⟩,
  ⟨3281246,3583894⟩,
  ⟨3281192,3583846⟩,
  ⟨3281138,3583798⟩,
  ⟨3281085,3583750⟩,
  ⟨3281031,3583702⟩,
  ⟨3280978,3583654⟩,
  ⟨3280924,3583606⟩,
  ⟨3280870,3583558⟩,
  ⟨3280817,3583510⟩,
  ⟨3280763,3583462⟩,
  ⟨3280710,3583414⟩,
  ⟨3280656,3583366⟩,
  ⟨3280602,3583318⟩,
  ⟨3280549,3583269⟩,
  ⟨3280495,3583221⟩,
  ⟨3280442,3583173⟩,
  ⟨3280388,3583125⟩,
  ⟨3280335,3583077⟩,
  ⟨3280281,3583029⟩,
  ⟨3280228,3582981⟩,
  ⟨3280174,3582933⟩,
  ⟨3280120,3582885⟩,
  ⟨3280067,3582837⟩
]

theorem screenA125000Block10848_10880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10848 screenA125000Boundary10880 screenA125000Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10848 screenA125000Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10880_10912 : List CellEndpoint := [
  ⟨3280013,3582789⟩,
  ⟨3279960,3582741⟩,
  ⟨3279906,3582693⟩,
  ⟨3279853,3582645⟩,
  ⟨3279799,3582597⟩,
  ⟨3279746,3582549⟩,
  ⟨3279692,3582501⟩,
  ⟨3279639,3582453⟩,
  ⟨3279585,3582405⟩,
  ⟨3279532,3582357⟩,
  ⟨3279478,3582309⟩,
  ⟨3279425,3582261⟩,
  ⟨3279371,3582214⟩,
  ⟨3279318,3582166⟩,
  ⟨3279264,3582118⟩,
  ⟨3279211,3582070⟩,
  ⟨3279157,3582022⟩,
  ⟨3279104,3581974⟩,
  ⟨3279051,3581926⟩,
  ⟨3278997,3581878⟩,
  ⟨3278944,3581830⟩,
  ⟨3278890,3581782⟩,
  ⟨3278837,3581734⟩,
  ⟨3278783,3581686⟩,
  ⟨3278730,3581638⟩,
  ⟨3278676,3581590⟩,
  ⟨3278623,3581543⟩,
  ⟨3278570,3581495⟩,
  ⟨3278516,3581447⟩,
  ⟨3278463,3581399⟩,
  ⟨3278409,3581351⟩,
  ⟨3278356,3581303⟩
]

theorem screenA125000Block10880_10912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10880 screenA125000Boundary10912 screenA125000Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10880 screenA125000Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10912_10944 : List CellEndpoint := [
  ⟨3278302,3581255⟩,
  ⟨3278249,3581207⟩,
  ⟨3278196,3581159⟩,
  ⟨3278142,3581112⟩,
  ⟨3278089,3581064⟩,
  ⟨3278035,3581016⟩,
  ⟨3277982,3580968⟩,
  ⟨3277929,3580920⟩,
  ⟨3277875,3580872⟩,
  ⟨3277822,3580824⟩,
  ⟨3277769,3580777⟩,
  ⟨3277715,3580729⟩,
  ⟨3277662,3580681⟩,
  ⟨3277608,3580633⟩,
  ⟨3277555,3580585⟩,
  ⟨3277502,3580537⟩,
  ⟨3277448,3580490⟩,
  ⟨3277395,3580442⟩,
  ⟨3277342,3580394⟩,
  ⟨3277288,3580346⟩,
  ⟨3277235,3580298⟩,
  ⟨3277182,3580251⟩,
  ⟨3277128,3580203⟩,
  ⟨3277075,3580155⟩,
  ⟨3277022,3580107⟩,
  ⟨3276968,3580059⟩,
  ⟨3276915,3580012⟩,
  ⟨3276862,3579964⟩,
  ⟨3276809,3579916⟩,
  ⟨3276755,3579868⟩,
  ⟨3276702,3579821⟩,
  ⟨3276649,3579773⟩
]

theorem screenA125000Block10912_10944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10912 screenA125000Boundary10944 screenA125000Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10912 screenA125000Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10944_10976 : List CellEndpoint := [
  ⟨3276595,3579725⟩,
  ⟨3276542,3579677⟩,
  ⟨3276489,3579630⟩,
  ⟨3276436,3579582⟩,
  ⟨3276382,3579534⟩,
  ⟨3276329,3579486⟩,
  ⟨3276276,3579439⟩,
  ⟨3276222,3579391⟩,
  ⟨3276169,3579343⟩,
  ⟨3276116,3579295⟩,
  ⟨3276063,3579248⟩,
  ⟨3276009,3579200⟩,
  ⟨3275956,3579152⟩,
  ⟨3275903,3579104⟩,
  ⟨3275850,3579057⟩,
  ⟨3275797,3579009⟩,
  ⟨3275743,3578961⟩,
  ⟨3275690,3578914⟩,
  ⟨3275637,3578866⟩,
  ⟨3275584,3578818⟩,
  ⟨3275530,3578771⟩,
  ⟨3275477,3578723⟩,
  ⟨3275424,3578675⟩,
  ⟨3275371,3578628⟩,
  ⟨3275318,3578580⟩,
  ⟨3275264,3578532⟩,
  ⟨3275211,3578485⟩,
  ⟨3275158,3578437⟩,
  ⟨3275105,3578389⟩,
  ⟨3275052,3578342⟩,
  ⟨3274998,3578294⟩,
  ⟨3274945,3578246⟩
]

theorem screenA125000Block10944_10976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10944 screenA125000Boundary10976 screenA125000Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10944 screenA125000Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10976_11008 : List CellEndpoint := [
  ⟨3274892,3578199⟩,
  ⟨3274839,3578151⟩,
  ⟨3274786,3578103⟩,
  ⟨3274733,3578056⟩,
  ⟨3274679,3578008⟩,
  ⟨3274626,3577961⟩,
  ⟨3274573,3577913⟩,
  ⟨3274520,3577865⟩,
  ⟨3274467,3577818⟩,
  ⟨3274414,3577770⟩,
  ⟨3274361,3577723⟩,
  ⟨3274307,3577675⟩,
  ⟨3274254,3577627⟩,
  ⟨3274201,3577580⟩,
  ⟨3274148,3577532⟩,
  ⟨3274095,3577485⟩,
  ⟨3274042,3577437⟩,
  ⟨3273989,3577389⟩,
  ⟨3273936,3577342⟩,
  ⟨3273883,3577294⟩,
  ⟨3273829,3577247⟩,
  ⟨3273776,3577199⟩,
  ⟨3273723,3577152⟩,
  ⟨3273670,3577104⟩,
  ⟨3273617,3577057⟩,
  ⟨3273564,3577009⟩,
  ⟨3273511,3576961⟩,
  ⟨3273458,3576914⟩,
  ⟨3273405,3576866⟩,
  ⟨3273352,3576819⟩,
  ⟨3273299,3576771⟩,
  ⟨3273246,3576724⟩
]

theorem screenA125000Block10976_11008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10976 screenA125000Boundary11008 screenA125000Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 10976 screenA125000Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11008_11040 : List CellEndpoint := [
  ⟨3273193,3576676⟩,
  ⟨3273140,3576629⟩,
  ⟨3273087,3576581⟩,
  ⟨3273033,3576534⟩,
  ⟨3272980,3576486⟩,
  ⟨3272927,3576439⟩,
  ⟨3272874,3576391⟩,
  ⟨3272821,3576344⟩,
  ⟨3272768,3576296⟩,
  ⟨3272715,3576249⟩,
  ⟨3272662,3576201⟩,
  ⟨3272609,3576154⟩,
  ⟨3272556,3576106⟩,
  ⟨3272503,3576059⟩,
  ⟨3272450,3576011⟩,
  ⟨3272397,3575964⟩,
  ⟨3272344,3575917⟩,
  ⟨3272291,3575869⟩,
  ⟨3272238,3575822⟩,
  ⟨3272185,3575774⟩,
  ⟨3272132,3575727⟩,
  ⟨3272079,3575679⟩,
  ⟨3272026,3575632⟩,
  ⟨3271973,3575584⟩,
  ⟨3271920,3575537⟩,
  ⟨3271867,3575490⟩,
  ⟨3271814,3575442⟩,
  ⟨3271762,3575395⟩,
  ⟨3271709,3575347⟩,
  ⟨3271656,3575300⟩,
  ⟨3271603,3575253⟩,
  ⟨3271550,3575205⟩
]

theorem screenA125000Block11008_11040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11008 screenA125000Boundary11040 screenA125000Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11008 screenA125000Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11040_11072 : List CellEndpoint := [
  ⟨3271497,3575158⟩,
  ⟨3271444,3575110⟩,
  ⟨3271391,3575063⟩,
  ⟨3271338,3575016⟩,
  ⟨3271285,3574968⟩,
  ⟨3271232,3574921⟩,
  ⟨3271179,3574873⟩,
  ⟨3271126,3574826⟩,
  ⟨3271073,3574779⟩,
  ⟨3271021,3574731⟩,
  ⟨3270968,3574684⟩,
  ⟨3270915,3574637⟩,
  ⟨3270862,3574589⟩,
  ⟨3270809,3574542⟩,
  ⟨3270756,3574495⟩,
  ⟨3270703,3574447⟩,
  ⟨3270650,3574400⟩,
  ⟨3270597,3574353⟩,
  ⟨3270545,3574305⟩,
  ⟨3270492,3574258⟩,
  ⟨3270439,3574211⟩,
  ⟨3270386,3574163⟩,
  ⟨3270333,3574116⟩,
  ⟨3270280,3574069⟩,
  ⟨3270227,3574021⟩,
  ⟨3270175,3573974⟩,
  ⟨3270122,3573927⟩,
  ⟨3270069,3573879⟩,
  ⟨3270016,3573832⟩,
  ⟨3269963,3573785⟩,
  ⟨3269910,3573738⟩,
  ⟨3269858,3573690⟩
]

theorem screenA125000Block11040_11072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11040 screenA125000Boundary11072 screenA125000Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11040 screenA125000Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11072_11104 : List CellEndpoint := [
  ⟨3269805,3573643⟩,
  ⟨3269752,3573596⟩,
  ⟨3269699,3573548⟩,
  ⟨3269646,3573501⟩,
  ⟨3269593,3573454⟩,
  ⟨3269541,3573407⟩,
  ⟨3269488,3573359⟩,
  ⟨3269435,3573312⟩,
  ⟨3269382,3573265⟩,
  ⟨3269329,3573218⟩,
  ⟨3269277,3573170⟩,
  ⟨3269224,3573123⟩,
  ⟨3269171,3573076⟩,
  ⟨3269118,3573029⟩,
  ⟨3269066,3572982⟩,
  ⟨3269013,3572934⟩,
  ⟨3268960,3572887⟩,
  ⟨3268907,3572840⟩,
  ⟨3268855,3572793⟩,
  ⟨3268802,3572745⟩,
  ⟨3268749,3572698⟩,
  ⟨3268696,3572651⟩,
  ⟨3268644,3572604⟩,
  ⟨3268591,3572557⟩,
  ⟨3268538,3572509⟩,
  ⟨3268485,3572462⟩,
  ⟨3268433,3572415⟩,
  ⟨3268380,3572368⟩,
  ⟨3268327,3572321⟩,
  ⟨3268275,3572274⟩,
  ⟨3268222,3572226⟩,
  ⟨3268169,3572179⟩
]

theorem screenA125000Block11072_11104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11072 screenA125000Boundary11104 screenA125000Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11072 screenA125000Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11104_11136 : List CellEndpoint := [
  ⟨3268116,3572132⟩,
  ⟨3268064,3572085⟩,
  ⟨3268011,3572038⟩,
  ⟨3267958,3571991⟩,
  ⟨3267906,3571944⟩,
  ⟨3267853,3571896⟩,
  ⟨3267800,3571849⟩,
  ⟨3267748,3571802⟩,
  ⟨3267695,3571755⟩,
  ⟨3267642,3571708⟩,
  ⟨3267590,3571661⟩,
  ⟨3267537,3571614⟩,
  ⟨3267484,3571567⟩,
  ⟨3267432,3571519⟩,
  ⟨3267379,3571472⟩,
  ⟨3267326,3571425⟩,
  ⟨3267274,3571378⟩,
  ⟨3267221,3571331⟩,
  ⟨3267168,3571284⟩,
  ⟨3267116,3571237⟩,
  ⟨3267063,3571190⟩,
  ⟨3267010,3571143⟩,
  ⟨3266958,3571096⟩,
  ⟨3266905,3571048⟩,
  ⟨3266853,3571001⟩,
  ⟨3266800,3570954⟩,
  ⟨3266747,3570907⟩,
  ⟨3266695,3570860⟩,
  ⟨3266642,3570813⟩,
  ⟨3266590,3570766⟩,
  ⟨3266537,3570719⟩,
  ⟨3266484,3570672⟩
]

theorem screenA125000Block11104_11136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11104 screenA125000Boundary11136 screenA125000Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11104 screenA125000Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11136_11168 : List CellEndpoint := [
  ⟨3266432,3570625⟩,
  ⟨3266379,3570578⟩,
  ⟨3266327,3570531⟩,
  ⟨3266274,3570484⟩,
  ⟨3266221,3570437⟩,
  ⟨3266169,3570390⟩,
  ⟨3266116,3570343⟩,
  ⟨3266064,3570296⟩,
  ⟨3266011,3570249⟩,
  ⟨3265959,3570202⟩,
  ⟨3265906,3570155⟩,
  ⟨3265853,3570108⟩,
  ⟨3265801,3570061⟩,
  ⟨3265748,3570014⟩,
  ⟨3265696,3569967⟩,
  ⟨3265643,3569920⟩,
  ⟨3265591,3569873⟩,
  ⟨3265538,3569826⟩,
  ⟨3265486,3569779⟩,
  ⟨3265433,3569732⟩,
  ⟨3265381,3569685⟩,
  ⟨3265328,3569638⟩,
  ⟨3265276,3569591⟩,
  ⟨3265223,3569544⟩,
  ⟨3265171,3569497⟩,
  ⟨3265118,3569450⟩,
  ⟨3265066,3569403⟩,
  ⟨3265013,3569356⟩,
  ⟨3264961,3569309⟩,
  ⟨3264908,3569262⟩,
  ⟨3264856,3569215⟩,
  ⟨3264803,3569169⟩
]

theorem screenA125000Block11136_11168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11136 screenA125000Boundary11168 screenA125000Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11136 screenA125000Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11168_11200 : List CellEndpoint := [
  ⟨3264751,3569122⟩,
  ⟨3264698,3569075⟩,
  ⟨3264646,3569028⟩,
  ⟨3264593,3568981⟩,
  ⟨3264541,3568934⟩,
  ⟨3264488,3568887⟩,
  ⟨3264436,3568840⟩,
  ⟨3264383,3568793⟩,
  ⟨3264331,3568746⟩,
  ⟨3264279,3568699⟩,
  ⟨3264226,3568653⟩,
  ⟨3264174,3568606⟩,
  ⟨3264121,3568559⟩,
  ⟨3264069,3568512⟩,
  ⟨3264016,3568465⟩,
  ⟨3263964,3568418⟩,
  ⟨3263912,3568371⟩,
  ⟨3263859,3568324⟩,
  ⟨3263807,3568278⟩,
  ⟨3263754,3568231⟩,
  ⟨3263702,3568184⟩,
  ⟨3263649,3568137⟩,
  ⟨3263597,3568090⟩,
  ⟨3263545,3568043⟩,
  ⟨3263492,3567997⟩,
  ⟨3263440,3567950⟩,
  ⟨3263388,3567903⟩,
  ⟨3263335,3567856⟩,
  ⟨3263283,3567809⟩,
  ⟨3263230,3567762⟩,
  ⟨3263178,3567716⟩,
  ⟨3263126,3567669⟩
]

theorem screenA125000Block11168_11200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11168 screenA125000Boundary11200 screenA125000Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11168 screenA125000Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11200_11232 : List CellEndpoint := [
  ⟨3263073,3567622⟩,
  ⟨3263021,3567575⟩,
  ⟨3262969,3567528⟩,
  ⟨3262916,3567482⟩,
  ⟨3262864,3567435⟩,
  ⟨3262812,3567388⟩,
  ⟨3262759,3567341⟩,
  ⟨3262707,3567294⟩,
  ⟨3262655,3567248⟩,
  ⟨3262602,3567201⟩,
  ⟨3262550,3567154⟩,
  ⟨3262498,3567107⟩,
  ⟨3262445,3567061⟩,
  ⟨3262393,3567014⟩,
  ⟨3262341,3566967⟩,
  ⟨3262288,3566920⟩,
  ⟨3262236,3566874⟩,
  ⟨3262184,3566827⟩,
  ⟨3262132,3566780⟩,
  ⟨3262079,3566733⟩,
  ⟨3262027,3566687⟩,
  ⟨3261975,3566640⟩,
  ⟨3261922,3566593⟩,
  ⟨3261870,3566546⟩,
  ⟨3261818,3566500⟩,
  ⟨3261766,3566453⟩,
  ⟨3261713,3566406⟩,
  ⟨3261661,3566360⟩,
  ⟨3261609,3566313⟩,
  ⟨3261557,3566266⟩,
  ⟨3261504,3566219⟩,
  ⟨3261452,3566173⟩
]

theorem screenA125000Block11200_11232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11200 screenA125000Boundary11232 screenA125000Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11200 screenA125000Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows11232_11264 : List CellEndpoint := [
  ⟨3261400,3566126⟩,
  ⟨3261348,3566079⟩,
  ⟨3261295,3566033⟩,
  ⟨3261243,3565986⟩,
  ⟨3261191,3565939⟩,
  ⟨3261139,3565893⟩,
  ⟨3261086,3565846⟩,
  ⟨3261034,3565799⟩,
  ⟨3260982,3565753⟩,
  ⟨3260930,3565706⟩,
  ⟨3260877,3565659⟩,
  ⟨3260825,3565613⟩,
  ⟨3260773,3565566⟩,
  ⟨3260721,3565519⟩,
  ⟨3260669,3565473⟩,
  ⟨3260616,3565426⟩,
  ⟨3260564,3565380⟩,
  ⟨3260512,3565333⟩,
  ⟨3260460,3565286⟩,
  ⟨3260408,3565240⟩,
  ⟨3260355,3565193⟩,
  ⟨3260303,3565146⟩,
  ⟨3260251,3565100⟩,
  ⟨3260199,3565053⟩,
  ⟨3260147,3565007⟩,
  ⟨3260095,3564960⟩,
  ⟨3260042,3564913⟩,
  ⟨3259990,3564867⟩,
  ⟨3259938,3564820⟩,
  ⟨3259886,3564774⟩,
  ⟨3259834,3564727⟩,
  ⟨3259782,3564680⟩
]

theorem screenA125000Block11232_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11232 screenA125000Boundary11264 screenA125000Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 11232 screenA125000Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows10752_10816 : List CellEndpoint := screenA125000Rows10752_10784++screenA125000Rows10784_10816
theorem screenA125000Block10752_10816 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10752 screenA125000Boundary10816 screenA125000Rows10752_10816 :=
  screenA125000Block10752_10784.append screenA125000Block10784_10816

def screenA125000Rows10816_10880 : List CellEndpoint := screenA125000Rows10816_10848++screenA125000Rows10848_10880
theorem screenA125000Block10816_10880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10816 screenA125000Boundary10880 screenA125000Rows10816_10880 :=
  screenA125000Block10816_10848.append screenA125000Block10848_10880

def screenA125000Rows10752_10880 : List CellEndpoint := screenA125000Rows10752_10816++screenA125000Rows10816_10880
theorem screenA125000Block10752_10880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10752 screenA125000Boundary10880 screenA125000Rows10752_10880 :=
  screenA125000Block10752_10816.append screenA125000Block10816_10880

def screenA125000Rows10880_10944 : List CellEndpoint := screenA125000Rows10880_10912++screenA125000Rows10912_10944
theorem screenA125000Block10880_10944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10880 screenA125000Boundary10944 screenA125000Rows10880_10944 :=
  screenA125000Block10880_10912.append screenA125000Block10912_10944

def screenA125000Rows10944_11008 : List CellEndpoint := screenA125000Rows10944_10976++screenA125000Rows10976_11008
theorem screenA125000Block10944_11008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10944 screenA125000Boundary11008 screenA125000Rows10944_11008 :=
  screenA125000Block10944_10976.append screenA125000Block10976_11008

def screenA125000Rows10880_11008 : List CellEndpoint := screenA125000Rows10880_10944++screenA125000Rows10944_11008
theorem screenA125000Block10880_11008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10880 screenA125000Boundary11008 screenA125000Rows10880_11008 :=
  screenA125000Block10880_10944.append screenA125000Block10944_11008

def screenA125000Rows10752_11008 : List CellEndpoint := screenA125000Rows10752_10880++screenA125000Rows10880_11008
theorem screenA125000Block10752_11008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10752 screenA125000Boundary11008 screenA125000Rows10752_11008 :=
  screenA125000Block10752_10880.append screenA125000Block10880_11008

def screenA125000Rows11008_11072 : List CellEndpoint := screenA125000Rows11008_11040++screenA125000Rows11040_11072
theorem screenA125000Block11008_11072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11008 screenA125000Boundary11072 screenA125000Rows11008_11072 :=
  screenA125000Block11008_11040.append screenA125000Block11040_11072

def screenA125000Rows11072_11136 : List CellEndpoint := screenA125000Rows11072_11104++screenA125000Rows11104_11136
theorem screenA125000Block11072_11136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11072 screenA125000Boundary11136 screenA125000Rows11072_11136 :=
  screenA125000Block11072_11104.append screenA125000Block11104_11136

def screenA125000Rows11008_11136 : List CellEndpoint := screenA125000Rows11008_11072++screenA125000Rows11072_11136
theorem screenA125000Block11008_11136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11008 screenA125000Boundary11136 screenA125000Rows11008_11136 :=
  screenA125000Block11008_11072.append screenA125000Block11072_11136

def screenA125000Rows11136_11200 : List CellEndpoint := screenA125000Rows11136_11168++screenA125000Rows11168_11200
theorem screenA125000Block11136_11200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11136 screenA125000Boundary11200 screenA125000Rows11136_11200 :=
  screenA125000Block11136_11168.append screenA125000Block11168_11200

def screenA125000Rows11200_11264 : List CellEndpoint := screenA125000Rows11200_11232++screenA125000Rows11232_11264
theorem screenA125000Block11200_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11200 screenA125000Boundary11264 screenA125000Rows11200_11264 :=
  screenA125000Block11200_11232.append screenA125000Block11232_11264

def screenA125000Rows11136_11264 : List CellEndpoint := screenA125000Rows11136_11200++screenA125000Rows11200_11264
theorem screenA125000Block11136_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11136 screenA125000Boundary11264 screenA125000Rows11136_11264 :=
  screenA125000Block11136_11200.append screenA125000Block11200_11264

def screenA125000Rows11008_11264 : List CellEndpoint := screenA125000Rows11008_11136++screenA125000Rows11136_11264
theorem screenA125000Block11008_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary11008 screenA125000Boundary11264 screenA125000Rows11008_11264 :=
  screenA125000Block11008_11136.append screenA125000Block11136_11264

def screenA125000Rows10752_11264 : List CellEndpoint := screenA125000Rows10752_11008++screenA125000Rows11008_11264
theorem screenA125000Block10752_11264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary10752 screenA125000Boundary11264 screenA125000Rows10752_11264 :=
  screenA125000Block10752_11008.append screenA125000Block11008_11264

end V8.RealModel.ScreenGrid
