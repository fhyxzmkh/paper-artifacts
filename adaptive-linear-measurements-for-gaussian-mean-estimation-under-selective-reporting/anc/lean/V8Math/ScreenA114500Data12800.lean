import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows12800_12832 : List CellEndpoint := [
  ⟨3155214,3470066⟩,
  ⟨3155166,3470024⟩,
  ⟨3155119,3469982⟩,
  ⟨3155071,3469940⟩,
  ⟨3155024,3469898⟩,
  ⟨3154976,3469856⟩,
  ⟨3154928,3469814⟩,
  ⟨3154881,3469772⟩,
  ⟨3154833,3469730⟩,
  ⟨3154786,3469688⟩,
  ⟨3154738,3469646⟩,
  ⟨3154690,3469604⟩,
  ⟨3154643,3469562⟩,
  ⟨3154595,3469520⟩,
  ⟨3154548,3469479⟩,
  ⟨3154500,3469437⟩,
  ⟨3154453,3469395⟩,
  ⟨3154405,3469353⟩,
  ⟨3154358,3469311⟩,
  ⟨3154310,3469269⟩,
  ⟨3154262,3469227⟩,
  ⟨3154215,3469185⟩,
  ⟨3154167,3469143⟩,
  ⟨3154120,3469101⟩,
  ⟨3154072,3469059⟩,
  ⟨3154025,3469017⟩,
  ⟨3153977,3468976⟩,
  ⟨3153930,3468934⟩,
  ⟨3153882,3468892⟩,
  ⟨3153835,3468850⟩,
  ⟨3153787,3468808⟩,
  ⟨3153740,3468766⟩
]

theorem screenA114500Block12800_12832 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12800 screenA114500Boundary12832 screenA114500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12800 screenA114500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12832_12864 : List CellEndpoint := [
  ⟨3153692,3468724⟩,
  ⟨3153645,3468682⟩,
  ⟨3153597,3468641⟩,
  ⟨3153549,3468599⟩,
  ⟨3153502,3468557⟩,
  ⟨3153454,3468515⟩,
  ⟨3153407,3468473⟩,
  ⟨3153359,3468431⟩,
  ⟨3153312,3468389⟩,
  ⟨3153264,3468348⟩,
  ⟨3153217,3468306⟩,
  ⟨3153170,3468264⟩,
  ⟨3153122,3468222⟩,
  ⟨3153075,3468180⟩,
  ⟨3153027,3468138⟩,
  ⟨3152980,3468096⟩,
  ⟨3152932,3468055⟩,
  ⟨3152885,3468013⟩,
  ⟨3152837,3467971⟩,
  ⟨3152790,3467929⟩,
  ⟨3152742,3467887⟩,
  ⟨3152695,3467846⟩,
  ⟨3152647,3467804⟩,
  ⟨3152600,3467762⟩,
  ⟨3152552,3467720⟩,
  ⟨3152505,3467678⟩,
  ⟨3152457,3467636⟩,
  ⟨3152410,3467595⟩,
  ⟨3152363,3467553⟩,
  ⟨3152315,3467511⟩,
  ⟨3152268,3467469⟩,
  ⟨3152220,3467427⟩
]

theorem screenA114500Block12832_12864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12832 screenA114500Boundary12864 screenA114500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12832 screenA114500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12864_12896 : List CellEndpoint := [
  ⟨3152173,3467386⟩,
  ⟨3152125,3467344⟩,
  ⟨3152078,3467302⟩,
  ⟨3152031,3467260⟩,
  ⟨3151983,3467219⟩,
  ⟨3151936,3467177⟩,
  ⟨3151888,3467135⟩,
  ⟨3151841,3467093⟩,
  ⟨3151793,3467051⟩,
  ⟨3151746,3467010⟩,
  ⟨3151699,3466968⟩,
  ⟨3151651,3466926⟩,
  ⟨3151604,3466884⟩,
  ⟨3151556,3466843⟩,
  ⟨3151509,3466801⟩,
  ⟨3151462,3466759⟩,
  ⟨3151414,3466717⟩,
  ⟨3151367,3466676⟩,
  ⟨3151319,3466634⟩,
  ⟨3151272,3466592⟩,
  ⟨3151225,3466551⟩,
  ⟨3151177,3466509⟩,
  ⟨3151130,3466467⟩,
  ⟨3151083,3466425⟩,
  ⟨3151035,3466384⟩,
  ⟨3150988,3466342⟩,
  ⟨3150940,3466300⟩,
  ⟨3150893,3466258⟩,
  ⟨3150846,3466217⟩,
  ⟨3150798,3466175⟩,
  ⟨3150751,3466133⟩,
  ⟨3150704,3466092⟩
]

theorem screenA114500Block12864_12896 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12864 screenA114500Boundary12896 screenA114500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12864 screenA114500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12896_12928 : List CellEndpoint := [
  ⟨3150656,3466050⟩,
  ⟨3150609,3466008⟩,
  ⟨3150562,3465967⟩,
  ⟨3150514,3465925⟩,
  ⟨3150467,3465883⟩,
  ⟨3150420,3465842⟩,
  ⟨3150372,3465800⟩,
  ⟨3150325,3465758⟩,
  ⟨3150278,3465716⟩,
  ⟨3150230,3465675⟩,
  ⟨3150183,3465633⟩,
  ⟨3150136,3465591⟩,
  ⟨3150088,3465550⟩,
  ⟨3150041,3465508⟩,
  ⟨3149994,3465466⟩,
  ⟨3149946,3465425⟩,
  ⟨3149899,3465383⟩,
  ⟨3149852,3465342⟩,
  ⟨3149804,3465300⟩,
  ⟨3149757,3465258⟩,
  ⟨3149710,3465217⟩,
  ⟨3149663,3465175⟩,
  ⟨3149615,3465133⟩,
  ⟨3149568,3465092⟩,
  ⟨3149521,3465050⟩,
  ⟨3149473,3465008⟩,
  ⟨3149426,3464967⟩,
  ⟨3149379,3464925⟩,
  ⟨3149332,3464884⟩,
  ⟨3149284,3464842⟩,
  ⟨3149237,3464800⟩,
  ⟨3149190,3464759⟩
]

theorem screenA114500Block12896_12928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12896 screenA114500Boundary12928 screenA114500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12896 screenA114500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12928_12960 : List CellEndpoint := [
  ⟨3149142,3464717⟩,
  ⟨3149095,3464675⟩,
  ⟨3149048,3464634⟩,
  ⟨3149001,3464592⟩,
  ⟨3148953,3464551⟩,
  ⟨3148906,3464509⟩,
  ⟨3148859,3464467⟩,
  ⟨3148812,3464426⟩,
  ⟨3148764,3464384⟩,
  ⟨3148717,3464343⟩,
  ⟨3148670,3464301⟩,
  ⟨3148623,3464260⟩,
  ⟨3148576,3464218⟩,
  ⟨3148528,3464176⟩,
  ⟨3148481,3464135⟩,
  ⟨3148434,3464093⟩,
  ⟨3148387,3464052⟩,
  ⟨3148339,3464010⟩,
  ⟨3148292,3463969⟩,
  ⟨3148245,3463927⟩,
  ⟨3148198,3463885⟩,
  ⟨3148151,3463844⟩,
  ⟨3148103,3463802⟩,
  ⟨3148056,3463761⟩,
  ⟨3148009,3463719⟩,
  ⟨3147962,3463678⟩,
  ⟨3147915,3463636⟩,
  ⟨3147867,3463595⟩,
  ⟨3147820,3463553⟩,
  ⟨3147773,3463512⟩,
  ⟨3147726,3463470⟩,
  ⟨3147679,3463429⟩
]

theorem screenA114500Block12928_12960 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12928 screenA114500Boundary12960 screenA114500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12928 screenA114500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12960_12992 : List CellEndpoint := [
  ⟨3147632,3463387⟩,
  ⟨3147584,3463346⟩,
  ⟨3147537,3463304⟩,
  ⟨3147490,3463263⟩,
  ⟨3147443,3463221⟩,
  ⟨3147396,3463179⟩,
  ⟨3147349,3463138⟩,
  ⟨3147301,3463096⟩,
  ⟨3147254,3463055⟩,
  ⟨3147207,3463013⟩,
  ⟨3147160,3462972⟩,
  ⟨3147113,3462931⟩,
  ⟨3147066,3462889⟩,
  ⟨3147019,3462848⟩,
  ⟨3146971,3462806⟩,
  ⟨3146924,3462765⟩,
  ⟨3146877,3462723⟩,
  ⟨3146830,3462682⟩,
  ⟨3146783,3462640⟩,
  ⟨3146736,3462599⟩,
  ⟨3146689,3462557⟩,
  ⟨3146641,3462516⟩,
  ⟨3146594,3462474⟩,
  ⟨3146547,3462433⟩,
  ⟨3146500,3462391⟩,
  ⟨3146453,3462350⟩,
  ⟨3146406,3462308⟩,
  ⟨3146359,3462267⟩,
  ⟨3146312,3462226⟩,
  ⟨3146265,3462184⟩,
  ⟨3146217,3462143⟩,
  ⟨3146170,3462101⟩
]

theorem screenA114500Block12960_12992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12960 screenA114500Boundary12992 screenA114500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12960 screenA114500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12992_13024 : List CellEndpoint := [
  ⟨3146123,3462060⟩,
  ⟨3146076,3462018⟩,
  ⟨3146029,3461977⟩,
  ⟨3145982,3461936⟩,
  ⟨3145935,3461894⟩,
  ⟨3145888,3461853⟩,
  ⟨3145841,3461811⟩,
  ⟨3145794,3461770⟩,
  ⟨3145747,3461729⟩,
  ⟨3145700,3461687⟩,
  ⟨3145652,3461646⟩,
  ⟨3145605,3461604⟩,
  ⟨3145558,3461563⟩,
  ⟨3145511,3461521⟩,
  ⟨3145464,3461480⟩,
  ⟨3145417,3461439⟩,
  ⟨3145370,3461397⟩,
  ⟨3145323,3461356⟩,
  ⟨3145276,3461315⟩,
  ⟨3145229,3461273⟩,
  ⟨3145182,3461232⟩,
  ⟨3145135,3461190⟩,
  ⟨3145088,3461149⟩,
  ⟨3145041,3461108⟩,
  ⟨3144994,3461066⟩,
  ⟨3144947,3461025⟩,
  ⟨3144900,3460984⟩,
  ⟨3144853,3460942⟩,
  ⟨3144806,3460901⟩,
  ⟨3144759,3460860⟩,
  ⟨3144712,3460818⟩,
  ⟨3144665,3460777⟩
]

theorem screenA114500Block12992_13024 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12992 screenA114500Boundary13024 screenA114500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 12992 screenA114500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13024_13056 : List CellEndpoint := [
  ⟨3144618,3460735⟩,
  ⟨3144571,3460694⟩,
  ⟨3144524,3460653⟩,
  ⟨3144477,3460611⟩,
  ⟨3144430,3460570⟩,
  ⟨3144383,3460529⟩,
  ⟨3144336,3460487⟩,
  ⟨3144289,3460446⟩,
  ⟨3144242,3460405⟩,
  ⟨3144195,3460364⟩,
  ⟨3144148,3460322⟩,
  ⟨3144101,3460281⟩,
  ⟨3144054,3460240⟩,
  ⟨3144007,3460198⟩,
  ⟨3143960,3460157⟩,
  ⟨3143913,3460116⟩,
  ⟨3143866,3460074⟩,
  ⟨3143819,3460033⟩,
  ⟨3143772,3459992⟩,
  ⟨3143725,3459950⟩,
  ⟨3143678,3459909⟩,
  ⟨3143631,3459868⟩,
  ⟨3143584,3459827⟩,
  ⟨3143537,3459785⟩,
  ⟨3143490,3459744⟩,
  ⟨3143443,3459703⟩,
  ⟨3143396,3459661⟩,
  ⟨3143349,3459620⟩,
  ⟨3143303,3459579⟩,
  ⟨3143256,3459538⟩,
  ⟨3143209,3459496⟩,
  ⟨3143162,3459455⟩
]

theorem screenA114500Block13024_13056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13024 screenA114500Boundary13056 screenA114500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13024 screenA114500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13056_13088 : List CellEndpoint := [
  ⟨3143115,3459414⟩,
  ⟨3143068,3459373⟩,
  ⟨3143021,3459331⟩,
  ⟨3142974,3459290⟩,
  ⟨3142927,3459249⟩,
  ⟨3142880,3459208⟩,
  ⟨3142833,3459166⟩,
  ⟨3142787,3459125⟩,
  ⟨3142740,3459084⟩,
  ⟨3142693,3459043⟩,
  ⟨3142646,3459002⟩,
  ⟨3142599,3458960⟩,
  ⟨3142552,3458919⟩,
  ⟨3142505,3458878⟩,
  ⟨3142458,3458837⟩,
  ⟨3142411,3458795⟩,
  ⟨3142365,3458754⟩,
  ⟨3142318,3458713⟩,
  ⟨3142271,3458672⟩,
  ⟨3142224,3458631⟩,
  ⟨3142177,3458589⟩,
  ⟨3142130,3458548⟩,
  ⟨3142083,3458507⟩,
  ⟨3142036,3458466⟩,
  ⟨3141990,3458425⟩,
  ⟨3141943,3458383⟩,
  ⟨3141896,3458342⟩,
  ⟨3141849,3458301⟩,
  ⟨3141802,3458260⟩,
  ⟨3141755,3458219⟩,
  ⟨3141708,3458177⟩,
  ⟨3141662,3458136⟩
]

theorem screenA114500Block13056_13088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13056 screenA114500Boundary13088 screenA114500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13056 screenA114500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13088_13120 : List CellEndpoint := [
  ⟨3141615,3458095⟩,
  ⟨3141568,3458054⟩,
  ⟨3141521,3458013⟩,
  ⟨3141474,3457972⟩,
  ⟨3141427,3457930⟩,
  ⟨3141381,3457889⟩,
  ⟨3141334,3457848⟩,
  ⟨3141287,3457807⟩,
  ⟨3141240,3457766⟩,
  ⟨3141193,3457725⟩,
  ⟨3141147,3457684⟩,
  ⟨3141100,3457642⟩,
  ⟨3141053,3457601⟩,
  ⟨3141006,3457560⟩,
  ⟨3140959,3457519⟩,
  ⟨3140912,3457478⟩,
  ⟨3140866,3457437⟩,
  ⟨3140819,3457396⟩,
  ⟨3140772,3457355⟩,
  ⟨3140725,3457313⟩,
  ⟨3140678,3457272⟩,
  ⟨3140632,3457231⟩,
  ⟨3140585,3457190⟩,
  ⟨3140538,3457149⟩,
  ⟨3140491,3457108⟩,
  ⟨3140445,3457067⟩,
  ⟨3140398,3457026⟩,
  ⟨3140351,3456985⟩,
  ⟨3140304,3456944⟩,
  ⟨3140257,3456902⟩,
  ⟨3140211,3456861⟩,
  ⟨3140164,3456820⟩
]

theorem screenA114500Block13088_13120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13088 screenA114500Boundary13120 screenA114500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13088 screenA114500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13120_13152 : List CellEndpoint := [
  ⟨3140117,3456779⟩,
  ⟨3140070,3456738⟩,
  ⟨3140024,3456697⟩,
  ⟨3139977,3456656⟩,
  ⟨3139930,3456615⟩,
  ⟨3139883,3456574⟩,
  ⟨3139837,3456533⟩,
  ⟨3139790,3456492⟩,
  ⟨3139743,3456451⟩,
  ⟨3139696,3456410⟩,
  ⟨3139650,3456368⟩,
  ⟨3139603,3456327⟩,
  ⟨3139556,3456286⟩,
  ⟨3139510,3456245⟩,
  ⟨3139463,3456204⟩,
  ⟨3139416,3456163⟩,
  ⟨3139369,3456122⟩,
  ⟨3139323,3456081⟩,
  ⟨3139276,3456040⟩,
  ⟨3139229,3455999⟩,
  ⟨3139183,3455958⟩,
  ⟨3139136,3455917⟩,
  ⟨3139089,3455876⟩,
  ⟨3139042,3455835⟩,
  ⟨3138996,3455794⟩,
  ⟨3138949,3455753⟩,
  ⟨3138902,3455712⟩,
  ⟨3138856,3455671⟩,
  ⟨3138809,3455630⟩,
  ⟨3138762,3455589⟩,
  ⟨3138716,3455548⟩,
  ⟨3138669,3455507⟩
]

theorem screenA114500Block13120_13152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13120 screenA114500Boundary13152 screenA114500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13120 screenA114500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13152_13184 : List CellEndpoint := [
  ⟨3138622,3455466⟩,
  ⟨3138576,3455425⟩,
  ⟨3138529,3455384⟩,
  ⟨3138482,3455343⟩,
  ⟨3138436,3455302⟩,
  ⟨3138389,3455261⟩,
  ⟨3138342,3455220⟩,
  ⟨3138296,3455179⟩,
  ⟨3138249,3455138⟩,
  ⟨3138202,3455097⟩,
  ⟨3138156,3455056⟩,
  ⟨3138109,3455015⟩,
  ⟨3138062,3454974⟩,
  ⟨3138016,3454933⟩,
  ⟨3137969,3454892⟩,
  ⟨3137923,3454851⟩,
  ⟨3137876,3454810⟩,
  ⟨3137829,3454769⟩,
  ⟨3137783,3454728⟩,
  ⟨3137736,3454688⟩,
  ⟨3137689,3454647⟩,
  ⟨3137643,3454606⟩,
  ⟨3137596,3454565⟩,
  ⟨3137550,3454524⟩,
  ⟨3137503,3454483⟩,
  ⟨3137456,3454442⟩,
  ⟨3137410,3454401⟩,
  ⟨3137363,3454360⟩,
  ⟨3137317,3454319⟩,
  ⟨3137270,3454278⟩,
  ⟨3137223,3454237⟩,
  ⟨3137177,3454196⟩
]

theorem screenA114500Block13152_13184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13152 screenA114500Boundary13184 screenA114500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13152 screenA114500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13184_13216 : List CellEndpoint := [
  ⟨3137130,3454155⟩,
  ⟨3137084,3454115⟩,
  ⟨3137037,3454074⟩,
  ⟨3136990,3454033⟩,
  ⟨3136944,3453992⟩,
  ⟨3136897,3453951⟩,
  ⟨3136851,3453910⟩,
  ⟨3136804,3453869⟩,
  ⟨3136758,3453828⟩,
  ⟨3136711,3453787⟩,
  ⟨3136664,3453746⟩,
  ⟨3136618,3453706⟩,
  ⟨3136571,3453665⟩,
  ⟨3136525,3453624⟩,
  ⟨3136478,3453583⟩,
  ⟨3136432,3453542⟩,
  ⟨3136385,3453501⟩,
  ⟨3136339,3453460⟩,
  ⟨3136292,3453420⟩,
  ⟨3136245,3453379⟩,
  ⟨3136199,3453338⟩,
  ⟨3136152,3453297⟩,
  ⟨3136106,3453256⟩,
  ⟨3136059,3453215⟩,
  ⟨3136013,3453174⟩,
  ⟨3135966,3453134⟩,
  ⟨3135920,3453093⟩,
  ⟨3135873,3453052⟩,
  ⟨3135827,3453011⟩,
  ⟨3135780,3452970⟩,
  ⟨3135734,3452929⟩,
  ⟨3135687,3452889⟩
]

theorem screenA114500Block13184_13216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13184 screenA114500Boundary13216 screenA114500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13184 screenA114500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13216_13248 : List CellEndpoint := [
  ⟨3135641,3452848⟩,
  ⟨3135594,3452807⟩,
  ⟨3135548,3452766⟩,
  ⟨3135501,3452725⟩,
  ⟨3135455,3452684⟩,
  ⟨3135408,3452644⟩,
  ⟨3135362,3452603⟩,
  ⟨3135315,3452562⟩,
  ⟨3135269,3452521⟩,
  ⟨3135222,3452480⟩,
  ⟨3135176,3452440⟩,
  ⟨3135129,3452399⟩,
  ⟨3135083,3452358⟩,
  ⟨3135036,3452317⟩,
  ⟨3134990,3452276⟩,
  ⟨3134943,3452236⟩,
  ⟨3134897,3452195⟩,
  ⟨3134850,3452154⟩,
  ⟨3134804,3452113⟩,
  ⟨3134758,3452073⟩,
  ⟨3134711,3452032⟩,
  ⟨3134665,3451991⟩,
  ⟨3134618,3451950⟩,
  ⟨3134572,3451909⟩,
  ⟨3134525,3451869⟩,
  ⟨3134479,3451828⟩,
  ⟨3134432,3451787⟩,
  ⟨3134386,3451746⟩,
  ⟨3134340,3451706⟩,
  ⟨3134293,3451665⟩,
  ⟨3134247,3451624⟩,
  ⟨3134200,3451583⟩
]

theorem screenA114500Block13216_13248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13216 screenA114500Boundary13248 screenA114500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13216 screenA114500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13248_13280 : List CellEndpoint := [
  ⟨3134154,3451543⟩,
  ⟨3134107,3451502⟩,
  ⟨3134061,3451461⟩,
  ⟨3134015,3451421⟩,
  ⟨3133968,3451380⟩,
  ⟨3133922,3451339⟩,
  ⟨3133875,3451298⟩,
  ⟨3133829,3451258⟩,
  ⟨3133782,3451217⟩,
  ⟨3133736,3451176⟩,
  ⟨3133690,3451135⟩,
  ⟨3133643,3451095⟩,
  ⟨3133597,3451054⟩,
  ⟨3133550,3451013⟩,
  ⟨3133504,3450973⟩,
  ⟨3133458,3450932⟩,
  ⟨3133411,3450891⟩,
  ⟨3133365,3450851⟩,
  ⟨3133319,3450810⟩,
  ⟨3133272,3450769⟩,
  ⟨3133226,3450728⟩,
  ⟨3133179,3450688⟩,
  ⟨3133133,3450647⟩,
  ⟨3133087,3450606⟩,
  ⟨3133040,3450566⟩,
  ⟨3132994,3450525⟩,
  ⟨3132948,3450484⟩,
  ⟨3132901,3450444⟩,
  ⟨3132855,3450403⟩,
  ⟨3132808,3450362⟩,
  ⟨3132762,3450322⟩,
  ⟨3132716,3450281⟩
]

theorem screenA114500Block13248_13280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13248 screenA114500Boundary13280 screenA114500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13248 screenA114500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows13280_13312 : List CellEndpoint := [
  ⟨3132669,3450240⟩,
  ⟨3132623,3450200⟩,
  ⟨3132577,3450159⟩,
  ⟨3132530,3450118⟩,
  ⟨3132484,3450078⟩,
  ⟨3132438,3450037⟩,
  ⟨3132391,3449997⟩,
  ⟨3132345,3449956⟩,
  ⟨3132299,3449915⟩,
  ⟨3132252,3449875⟩,
  ⟨3132206,3449834⟩,
  ⟨3132160,3449793⟩,
  ⟨3132113,3449753⟩,
  ⟨3132067,3449712⟩,
  ⟨3132021,3449672⟩,
  ⟨3131975,3449631⟩,
  ⟨3131928,3449590⟩,
  ⟨3131882,3449550⟩,
  ⟨3131836,3449509⟩,
  ⟨3131789,3449468⟩,
  ⟨3131743,3449428⟩,
  ⟨3131697,3449387⟩,
  ⟨3131650,3449347⟩,
  ⟨3131604,3449306⟩,
  ⟨3131558,3449266⟩,
  ⟨3131512,3449225⟩,
  ⟨3131465,3449184⟩,
  ⟨3131419,3449144⟩,
  ⟨3131373,3449103⟩,
  ⟨3131326,3449063⟩,
  ⟨3131280,3449022⟩,
  ⟨3131234,3448981⟩
]

theorem screenA114500Block13280_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13280 screenA114500Boundary13312 screenA114500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 13280 screenA114500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows12800_12864 : List CellEndpoint := screenA114500Rows12800_12832++screenA114500Rows12832_12864
theorem screenA114500Block12800_12864 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12800 screenA114500Boundary12864 screenA114500Rows12800_12864 :=
  screenA114500Block12800_12832.append screenA114500Block12832_12864

def screenA114500Rows12864_12928 : List CellEndpoint := screenA114500Rows12864_12896++screenA114500Rows12896_12928
theorem screenA114500Block12864_12928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12864 screenA114500Boundary12928 screenA114500Rows12864_12928 :=
  screenA114500Block12864_12896.append screenA114500Block12896_12928

def screenA114500Rows12800_12928 : List CellEndpoint := screenA114500Rows12800_12864++screenA114500Rows12864_12928
theorem screenA114500Block12800_12928 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12800 screenA114500Boundary12928 screenA114500Rows12800_12928 :=
  screenA114500Block12800_12864.append screenA114500Block12864_12928

def screenA114500Rows12928_12992 : List CellEndpoint := screenA114500Rows12928_12960++screenA114500Rows12960_12992
theorem screenA114500Block12928_12992 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12928 screenA114500Boundary12992 screenA114500Rows12928_12992 :=
  screenA114500Block12928_12960.append screenA114500Block12960_12992

def screenA114500Rows12992_13056 : List CellEndpoint := screenA114500Rows12992_13024++screenA114500Rows13024_13056
theorem screenA114500Block12992_13056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12992 screenA114500Boundary13056 screenA114500Rows12992_13056 :=
  screenA114500Block12992_13024.append screenA114500Block13024_13056

def screenA114500Rows12928_13056 : List CellEndpoint := screenA114500Rows12928_12992++screenA114500Rows12992_13056
theorem screenA114500Block12928_13056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12928 screenA114500Boundary13056 screenA114500Rows12928_13056 :=
  screenA114500Block12928_12992.append screenA114500Block12992_13056

def screenA114500Rows12800_13056 : List CellEndpoint := screenA114500Rows12800_12928++screenA114500Rows12928_13056
theorem screenA114500Block12800_13056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12800 screenA114500Boundary13056 screenA114500Rows12800_13056 :=
  screenA114500Block12800_12928.append screenA114500Block12928_13056

def screenA114500Rows13056_13120 : List CellEndpoint := screenA114500Rows13056_13088++screenA114500Rows13088_13120
theorem screenA114500Block13056_13120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13056 screenA114500Boundary13120 screenA114500Rows13056_13120 :=
  screenA114500Block13056_13088.append screenA114500Block13088_13120

def screenA114500Rows13120_13184 : List CellEndpoint := screenA114500Rows13120_13152++screenA114500Rows13152_13184
theorem screenA114500Block13120_13184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13120 screenA114500Boundary13184 screenA114500Rows13120_13184 :=
  screenA114500Block13120_13152.append screenA114500Block13152_13184

def screenA114500Rows13056_13184 : List CellEndpoint := screenA114500Rows13056_13120++screenA114500Rows13120_13184
theorem screenA114500Block13056_13184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13056 screenA114500Boundary13184 screenA114500Rows13056_13184 :=
  screenA114500Block13056_13120.append screenA114500Block13120_13184

def screenA114500Rows13184_13248 : List CellEndpoint := screenA114500Rows13184_13216++screenA114500Rows13216_13248
theorem screenA114500Block13184_13248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13184 screenA114500Boundary13248 screenA114500Rows13184_13248 :=
  screenA114500Block13184_13216.append screenA114500Block13216_13248

def screenA114500Rows13248_13312 : List CellEndpoint := screenA114500Rows13248_13280++screenA114500Rows13280_13312
theorem screenA114500Block13248_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13248 screenA114500Boundary13312 screenA114500Rows13248_13312 :=
  screenA114500Block13248_13280.append screenA114500Block13280_13312

def screenA114500Rows13184_13312 : List CellEndpoint := screenA114500Rows13184_13248++screenA114500Rows13248_13312
theorem screenA114500Block13184_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13184 screenA114500Boundary13312 screenA114500Rows13184_13312 :=
  screenA114500Block13184_13248.append screenA114500Block13248_13312

def screenA114500Rows13056_13312 : List CellEndpoint := screenA114500Rows13056_13184++screenA114500Rows13184_13312
theorem screenA114500Block13056_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary13056 screenA114500Boundary13312 screenA114500Rows13056_13312 :=
  screenA114500Block13056_13184.append screenA114500Block13184_13312

def screenA114500Rows12800_13312 : List CellEndpoint := screenA114500Rows12800_13056++screenA114500Rows13056_13312
theorem screenA114500Block12800_13312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary12800 screenA114500Boundary13312 screenA114500Rows12800_13312 :=
  screenA114500Block12800_13056.append screenA114500Block13056_13312

end V8.RealModel.ScreenGrid
