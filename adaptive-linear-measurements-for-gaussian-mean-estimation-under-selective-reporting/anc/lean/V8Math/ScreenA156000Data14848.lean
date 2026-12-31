import V8Math.ScreenA156000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA156000Rows14848_14880 : List CellEndpoint := [
  ⟨3161988,3480696⟩,
  ⟨3161947,3480660⟩,
  ⟨3161905,3480624⟩,
  ⟨3161863,3480588⟩,
  ⟨3161822,3480552⟩,
  ⟨3161780,3480516⟩,
  ⟨3161739,3480480⟩,
  ⟨3161697,3480444⟩,
  ⟨3161656,3480408⟩,
  ⟨3161614,3480372⟩,
  ⟨3161572,3480336⟩,
  ⟨3161531,3480299⟩,
  ⟨3161489,3480263⟩,
  ⟨3161448,3480227⟩,
  ⟨3161406,3480191⟩,
  ⟨3161365,3480155⟩,
  ⟨3161323,3480119⟩,
  ⟨3161281,3480083⟩,
  ⟨3161240,3480047⟩,
  ⟨3161198,3480011⟩,
  ⟨3161157,3479975⟩,
  ⟨3161115,3479939⟩,
  ⟨3161074,3479903⟩,
  ⟨3161032,3479867⟩,
  ⟨3160991,3479831⟩,
  ⟨3160949,3479795⟩,
  ⟨3160908,3479759⟩,
  ⟨3160866,3479723⟩,
  ⟨3160824,3479687⟩,
  ⟨3160783,3479651⟩,
  ⟨3160741,3479615⟩,
  ⟨3160700,3479579⟩
]

theorem screenA156000Block14848_14880 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14848 screenA156000Boundary14880 screenA156000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14848 screenA156000Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14880_14912 : List CellEndpoint := [
  ⟨3160658,3479543⟩,
  ⟨3160617,3479507⟩,
  ⟨3160575,3479471⟩,
  ⟨3160534,3479435⟩,
  ⟨3160492,3479399⟩,
  ⟨3160451,3479363⟩,
  ⟨3160409,3479327⟩,
  ⟨3160368,3479291⟩,
  ⟨3160326,3479255⟩,
  ⟨3160285,3479219⟩,
  ⟨3160243,3479183⟩,
  ⟨3160202,3479147⟩,
  ⟨3160160,3479111⟩,
  ⟨3160119,3479075⟩,
  ⟨3160077,3479039⟩,
  ⟨3160036,3479003⟩,
  ⟨3159994,3478967⟩,
  ⟨3159953,3478931⟩,
  ⟨3159911,3478895⟩,
  ⟨3159870,3478859⟩,
  ⟨3159828,3478823⟩,
  ⟨3159787,3478787⟩,
  ⟨3159745,3478751⟩,
  ⟨3159704,3478715⟩,
  ⟨3159662,3478679⟩,
  ⟨3159621,3478643⟩,
  ⟨3159579,3478607⟩,
  ⟨3159538,3478571⟩,
  ⟨3159497,3478535⟩,
  ⟨3159455,3478499⟩,
  ⟨3159414,3478463⟩,
  ⟨3159372,3478427⟩
]

theorem screenA156000Block14880_14912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14880 screenA156000Boundary14912 screenA156000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14880 screenA156000Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14912_14944 : List CellEndpoint := [
  ⟨3159331,3478391⟩,
  ⟨3159289,3478355⟩,
  ⟨3159248,3478319⟩,
  ⟨3159206,3478283⟩,
  ⟨3159165,3478248⟩,
  ⟨3159123,3478212⟩,
  ⟨3159082,3478176⟩,
  ⟨3159041,3478140⟩,
  ⟨3158999,3478104⟩,
  ⟨3158958,3478068⟩,
  ⟨3158916,3478032⟩,
  ⟨3158875,3477996⟩,
  ⟨3158833,3477960⟩,
  ⟨3158792,3477924⟩,
  ⟨3158750,3477888⟩,
  ⟨3158709,3477852⟩,
  ⟨3158668,3477816⟩,
  ⟨3158626,3477781⟩,
  ⟨3158585,3477745⟩,
  ⟨3158543,3477709⟩,
  ⟨3158502,3477673⟩,
  ⟨3158460,3477637⟩,
  ⟨3158419,3477601⟩,
  ⟨3158378,3477565⟩,
  ⟨3158336,3477529⟩,
  ⟨3158295,3477493⟩,
  ⟨3158253,3477457⟩,
  ⟨3158212,3477422⟩,
  ⟨3158171,3477386⟩,
  ⟨3158129,3477350⟩,
  ⟨3158088,3477314⟩,
  ⟨3158046,3477278⟩
]

theorem screenA156000Block14912_14944 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14912 screenA156000Boundary14944 screenA156000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14912 screenA156000Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14944_14976 : List CellEndpoint := [
  ⟨3158005,3477242⟩,
  ⟨3157964,3477206⟩,
  ⟨3157922,3477170⟩,
  ⟨3157881,3477134⟩,
  ⟨3157839,3477099⟩,
  ⟨3157798,3477063⟩,
  ⟨3157757,3477027⟩,
  ⟨3157715,3476991⟩,
  ⟨3157674,3476955⟩,
  ⟨3157632,3476919⟩,
  ⟨3157591,3476883⟩,
  ⟨3157550,3476848⟩,
  ⟨3157508,3476812⟩,
  ⟨3157467,3476776⟩,
  ⟨3157426,3476740⟩,
  ⟨3157384,3476704⟩,
  ⟨3157343,3476668⟩,
  ⟨3157301,3476632⟩,
  ⟨3157260,3476597⟩,
  ⟨3157219,3476561⟩,
  ⟨3157177,3476525⟩,
  ⟨3157136,3476489⟩,
  ⟨3157095,3476453⟩,
  ⟨3157053,3476417⟩,
  ⟨3157012,3476382⟩,
  ⟨3156971,3476346⟩,
  ⟨3156929,3476310⟩,
  ⟨3156888,3476274⟩,
  ⟨3156847,3476238⟩,
  ⟨3156805,3476202⟩,
  ⟨3156764,3476167⟩,
  ⟨3156723,3476131⟩
]

theorem screenA156000Block14944_14976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14944 screenA156000Boundary14976 screenA156000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14944 screenA156000Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14976_15008 : List CellEndpoint := [
  ⟨3156681,3476095⟩,
  ⟨3156640,3476059⟩,
  ⟨3156599,3476023⟩,
  ⟨3156557,3475988⟩,
  ⟨3156516,3475952⟩,
  ⟨3156475,3475916⟩,
  ⟨3156433,3475880⟩,
  ⟨3156392,3475844⟩,
  ⟨3156351,3475809⟩,
  ⟨3156309,3475773⟩,
  ⟨3156268,3475737⟩,
  ⟨3156227,3475701⟩,
  ⟨3156185,3475665⟩,
  ⟨3156144,3475630⟩,
  ⟨3156103,3475594⟩,
  ⟨3156061,3475558⟩,
  ⟨3156020,3475522⟩,
  ⟨3155979,3475486⟩,
  ⟨3155938,3475451⟩,
  ⟨3155896,3475415⟩,
  ⟨3155855,3475379⟩,
  ⟨3155814,3475343⟩,
  ⟨3155772,3475308⟩,
  ⟨3155731,3475272⟩,
  ⟨3155690,3475236⟩,
  ⟨3155648,3475200⟩,
  ⟨3155607,3475164⟩,
  ⟨3155566,3475129⟩,
  ⟨3155525,3475093⟩,
  ⟨3155483,3475057⟩,
  ⟨3155442,3475021⟩,
  ⟨3155401,3474986⟩
]

theorem screenA156000Block14976_15008 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14976 screenA156000Boundary15008 screenA156000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 14976 screenA156000Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15008_15040 : List CellEndpoint := [
  ⟨3155360,3474950⟩,
  ⟨3155318,3474914⟩,
  ⟨3155277,3474878⟩,
  ⟨3155236,3474843⟩,
  ⟨3155194,3474807⟩,
  ⟨3155153,3474771⟩,
  ⟨3155112,3474735⟩,
  ⟨3155071,3474700⟩,
  ⟨3155029,3474664⟩,
  ⟨3154988,3474628⟩,
  ⟨3154947,3474593⟩,
  ⟨3154906,3474557⟩,
  ⟨3154864,3474521⟩,
  ⟨3154823,3474485⟩,
  ⟨3154782,3474450⟩,
  ⟨3154741,3474414⟩,
  ⟨3154699,3474378⟩,
  ⟨3154658,3474343⟩,
  ⟨3154617,3474307⟩,
  ⟨3154576,3474271⟩,
  ⟨3154535,3474235⟩,
  ⟨3154493,3474200⟩,
  ⟨3154452,3474164⟩,
  ⟨3154411,3474128⟩,
  ⟨3154370,3474093⟩,
  ⟨3154328,3474057⟩,
  ⟨3154287,3474021⟩,
  ⟨3154246,3473985⟩,
  ⟨3154205,3473950⟩,
  ⟨3154164,3473914⟩,
  ⟨3154122,3473878⟩,
  ⟨3154081,3473843⟩
]

theorem screenA156000Block15008_15040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15008 screenA156000Boundary15040 screenA156000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15008 screenA156000Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15040_15072 : List CellEndpoint := [
  ⟨3154040,3473807⟩,
  ⟨3153999,3473771⟩,
  ⟨3153958,3473736⟩,
  ⟨3153916,3473700⟩,
  ⟨3153875,3473664⟩,
  ⟨3153834,3473629⟩,
  ⟨3153793,3473593⟩,
  ⟨3153752,3473557⟩,
  ⟨3153710,3473522⟩,
  ⟨3153669,3473486⟩,
  ⟨3153628,3473450⟩,
  ⟨3153587,3473415⟩,
  ⟨3153546,3473379⟩,
  ⟨3153504,3473343⟩,
  ⟨3153463,3473308⟩,
  ⟨3153422,3473272⟩,
  ⟨3153381,3473236⟩,
  ⟨3153340,3473201⟩,
  ⟨3153299,3473165⟩,
  ⟨3153257,3473129⟩,
  ⟨3153216,3473094⟩,
  ⟨3153175,3473058⟩,
  ⟨3153134,3473023⟩,
  ⟨3153093,3472987⟩,
  ⟨3153052,3472951⟩,
  ⟨3153010,3472916⟩,
  ⟨3152969,3472880⟩,
  ⟨3152928,3472844⟩,
  ⟨3152887,3472809⟩,
  ⟨3152846,3472773⟩,
  ⟨3152805,3472737⟩,
  ⟨3152764,3472702⟩
]

theorem screenA156000Block15040_15072 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15040 screenA156000Boundary15072 screenA156000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15040 screenA156000Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15072_15104 : List CellEndpoint := [
  ⟨3152722,3472666⟩,
  ⟨3152681,3472631⟩,
  ⟨3152640,3472595⟩,
  ⟨3152599,3472559⟩,
  ⟨3152558,3472524⟩,
  ⟨3152517,3472488⟩,
  ⟨3152476,3472453⟩,
  ⟨3152434,3472417⟩,
  ⟨3152393,3472381⟩,
  ⟨3152352,3472346⟩,
  ⟨3152311,3472310⟩,
  ⟨3152270,3472275⟩,
  ⟨3152229,3472239⟩,
  ⟨3152188,3472203⟩,
  ⟨3152147,3472168⟩,
  ⟨3152106,3472132⟩,
  ⟨3152064,3472097⟩,
  ⟨3152023,3472061⟩,
  ⟨3151982,3472025⟩,
  ⟨3151941,3471990⟩,
  ⟨3151900,3471954⟩,
  ⟨3151859,3471919⟩,
  ⟨3151818,3471883⟩,
  ⟨3151777,3471848⟩,
  ⟨3151736,3471812⟩,
  ⟨3151695,3471776⟩,
  ⟨3151653,3471741⟩,
  ⟨3151612,3471705⟩,
  ⟨3151571,3471670⟩,
  ⟨3151530,3471634⟩,
  ⟨3151489,3471599⟩,
  ⟨3151448,3471563⟩
]

theorem screenA156000Block15072_15104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15072 screenA156000Boundary15104 screenA156000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15072 screenA156000Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15104_15136 : List CellEndpoint := [
  ⟨3151407,3471528⟩,
  ⟨3151366,3471492⟩,
  ⟨3151325,3471456⟩,
  ⟨3151284,3471421⟩,
  ⟨3151243,3471385⟩,
  ⟨3151201,3471350⟩,
  ⟨3151160,3471314⟩,
  ⟨3151119,3471279⟩,
  ⟨3151078,3471243⟩,
  ⟨3151037,3471208⟩,
  ⟨3150996,3471172⟩,
  ⟨3150955,3471137⟩,
  ⟨3150914,3471101⟩,
  ⟨3150873,3471066⟩,
  ⟨3150832,3471030⟩,
  ⟨3150791,3470994⟩,
  ⟨3150750,3470959⟩,
  ⟨3150709,3470923⟩,
  ⟨3150668,3470888⟩,
  ⟨3150627,3470852⟩,
  ⟨3150586,3470817⟩,
  ⟨3150545,3470781⟩,
  ⟨3150504,3470746⟩,
  ⟨3150462,3470710⟩,
  ⟨3150421,3470675⟩,
  ⟨3150380,3470639⟩,
  ⟨3150339,3470604⟩,
  ⟨3150298,3470568⟩,
  ⟨3150257,3470533⟩,
  ⟨3150216,3470497⟩,
  ⟨3150175,3470462⟩,
  ⟨3150134,3470426⟩
]

theorem screenA156000Block15104_15136 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15104 screenA156000Boundary15136 screenA156000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15104 screenA156000Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15136_15168 : List CellEndpoint := [
  ⟨3150093,3470391⟩,
  ⟨3150052,3470355⟩,
  ⟨3150011,3470320⟩,
  ⟨3149970,3470284⟩,
  ⟨3149929,3470249⟩,
  ⟨3149888,3470214⟩,
  ⟨3149847,3470178⟩,
  ⟨3149806,3470143⟩,
  ⟨3149765,3470107⟩,
  ⟨3149724,3470072⟩,
  ⟨3149683,3470036⟩,
  ⟨3149642,3470001⟩,
  ⟨3149601,3469965⟩,
  ⟨3149560,3469930⟩,
  ⟨3149519,3469894⟩,
  ⟨3149478,3469859⟩,
  ⟨3149437,3469823⟩,
  ⟨3149396,3469788⟩,
  ⟨3149355,3469752⟩,
  ⟨3149314,3469717⟩,
  ⟨3149273,3469682⟩,
  ⟨3149232,3469646⟩,
  ⟨3149191,3469611⟩,
  ⟨3149150,3469575⟩,
  ⟨3149109,3469540⟩,
  ⟨3149068,3469504⟩,
  ⟨3149027,3469469⟩,
  ⟨3148986,3469433⟩,
  ⟨3148945,3469398⟩,
  ⟨3148904,3469363⟩,
  ⟨3148863,3469327⟩,
  ⟨3148823,3469292⟩
]

theorem screenA156000Block15136_15168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15136 screenA156000Boundary15168 screenA156000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15136 screenA156000Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15168_15200 : List CellEndpoint := [
  ⟨3148782,3469256⟩,
  ⟨3148741,3469221⟩,
  ⟨3148700,3469186⟩,
  ⟨3148659,3469150⟩,
  ⟨3148618,3469115⟩,
  ⟨3148577,3469079⟩,
  ⟨3148536,3469044⟩,
  ⟨3148495,3469008⟩,
  ⟨3148454,3468973⟩,
  ⟨3148413,3468938⟩,
  ⟨3148372,3468902⟩,
  ⟨3148331,3468867⟩,
  ⟨3148290,3468831⟩,
  ⟨3148249,3468796⟩,
  ⟨3148208,3468761⟩,
  ⟨3148167,3468725⟩,
  ⟨3148127,3468690⟩,
  ⟨3148086,3468654⟩,
  ⟨3148045,3468619⟩,
  ⟨3148004,3468584⟩,
  ⟨3147963,3468548⟩,
  ⟨3147922,3468513⟩,
  ⟨3147881,3468478⟩,
  ⟨3147840,3468442⟩,
  ⟨3147799,3468407⟩,
  ⟨3147758,3468371⟩,
  ⟨3147717,3468336⟩,
  ⟨3147676,3468301⟩,
  ⟨3147636,3468265⟩,
  ⟨3147595,3468230⟩,
  ⟨3147554,3468195⟩,
  ⟨3147513,3468159⟩
]

theorem screenA156000Block15168_15200 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15168 screenA156000Boundary15200 screenA156000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15168 screenA156000Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15200_15232 : List CellEndpoint := [
  ⟨3147472,3468124⟩,
  ⟨3147431,3468089⟩,
  ⟨3147390,3468053⟩,
  ⟨3147349,3468018⟩,
  ⟨3147308,3467982⟩,
  ⟨3147268,3467947⟩,
  ⟨3147227,3467912⟩,
  ⟨3147186,3467876⟩,
  ⟨3147145,3467841⟩,
  ⟨3147104,3467806⟩,
  ⟨3147063,3467770⟩,
  ⟨3147022,3467735⟩,
  ⟨3146981,3467700⟩,
  ⟨3146941,3467664⟩,
  ⟨3146900,3467629⟩,
  ⟨3146859,3467594⟩,
  ⟨3146818,3467558⟩,
  ⟨3146777,3467523⟩,
  ⟨3146736,3467488⟩,
  ⟨3146695,3467452⟩,
  ⟨3146655,3467417⟩,
  ⟨3146614,3467382⟩,
  ⟨3146573,3467346⟩,
  ⟨3146532,3467311⟩,
  ⟨3146491,3467276⟩,
  ⟨3146450,3467241⟩,
  ⟨3146410,3467205⟩,
  ⟨3146369,3467170⟩,
  ⟨3146328,3467135⟩,
  ⟨3146287,3467099⟩,
  ⟨3146246,3467064⟩,
  ⟨3146205,3467029⟩
]

theorem screenA156000Block15200_15232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15200 screenA156000Boundary15232 screenA156000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15200 screenA156000Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15232_15264 : List CellEndpoint := [
  ⟨3146165,3466993⟩,
  ⟨3146124,3466958⟩,
  ⟨3146083,3466923⟩,
  ⟨3146042,3466888⟩,
  ⟨3146001,3466852⟩,
  ⟨3145960,3466817⟩,
  ⟨3145920,3466782⟩,
  ⟨3145879,3466746⟩,
  ⟨3145838,3466711⟩,
  ⟨3145797,3466676⟩,
  ⟨3145756,3466641⟩,
  ⟨3145715,3466605⟩,
  ⟨3145675,3466570⟩,
  ⟨3145634,3466535⟩,
  ⟨3145593,3466500⟩,
  ⟨3145552,3466464⟩,
  ⟨3145511,3466429⟩,
  ⟨3145471,3466394⟩,
  ⟨3145430,3466358⟩,
  ⟨3145389,3466323⟩,
  ⟨3145348,3466288⟩,
  ⟨3145308,3466253⟩,
  ⟨3145267,3466217⟩,
  ⟨3145226,3466182⟩,
  ⟨3145185,3466147⟩,
  ⟨3145144,3466112⟩,
  ⟨3145104,3466076⟩,
  ⟨3145063,3466041⟩,
  ⟨3145022,3466006⟩,
  ⟨3144981,3465971⟩,
  ⟨3144940,3465936⟩,
  ⟨3144900,3465900⟩
]

theorem screenA156000Block15232_15264 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15232 screenA156000Boundary15264 screenA156000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15232 screenA156000Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15264_15296 : List CellEndpoint := [
  ⟨3144859,3465865⟩,
  ⟨3144818,3465830⟩,
  ⟨3144777,3465795⟩,
  ⟨3144737,3465759⟩,
  ⟨3144696,3465724⟩,
  ⟨3144655,3465689⟩,
  ⟨3144614,3465654⟩,
  ⟨3144574,3465619⟩,
  ⟨3144533,3465583⟩,
  ⟨3144492,3465548⟩,
  ⟨3144451,3465513⟩,
  ⟨3144411,3465478⟩,
  ⟨3144370,3465442⟩,
  ⟨3144329,3465407⟩,
  ⟨3144288,3465372⟩,
  ⟨3144248,3465337⟩,
  ⟨3144207,3465302⟩,
  ⟨3144166,3465266⟩,
  ⟨3144125,3465231⟩,
  ⟨3144085,3465196⟩,
  ⟨3144044,3465161⟩,
  ⟨3144003,3465126⟩,
  ⟨3143962,3465090⟩,
  ⟨3143922,3465055⟩,
  ⟨3143881,3465020⟩,
  ⟨3143840,3464985⟩,
  ⟨3143799,3464950⟩,
  ⟨3143759,3464915⟩,
  ⟨3143718,3464879⟩,
  ⟨3143677,3464844⟩,
  ⟨3143637,3464809⟩,
  ⟨3143596,3464774⟩
]

theorem screenA156000Block15264_15296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15264 screenA156000Boundary15296 screenA156000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15264 screenA156000Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15296_15328 : List CellEndpoint := [
  ⟨3143555,3464739⟩,
  ⟨3143514,3464704⟩,
  ⟨3143474,3464668⟩,
  ⟨3143433,3464633⟩,
  ⟨3143392,3464598⟩,
  ⟨3143352,3464563⟩,
  ⟨3143311,3464528⟩,
  ⟨3143270,3464493⟩,
  ⟨3143230,3464457⟩,
  ⟨3143189,3464422⟩,
  ⟨3143148,3464387⟩,
  ⟨3143107,3464352⟩,
  ⟨3143067,3464317⟩,
  ⟨3143026,3464282⟩,
  ⟨3142985,3464247⟩,
  ⟨3142945,3464211⟩,
  ⟨3142904,3464176⟩,
  ⟨3142863,3464141⟩,
  ⟨3142823,3464106⟩,
  ⟨3142782,3464071⟩,
  ⟨3142741,3464036⟩,
  ⟨3142701,3464001⟩,
  ⟨3142660,3463966⟩,
  ⟨3142619,3463930⟩,
  ⟨3142579,3463895⟩,
  ⟨3142538,3463860⟩,
  ⟨3142497,3463825⟩,
  ⟨3142457,3463790⟩,
  ⟨3142416,3463755⟩,
  ⟨3142375,3463720⟩,
  ⟨3142335,3463685⟩,
  ⟨3142294,3463650⟩
]

theorem screenA156000Block15296_15328 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15296 screenA156000Boundary15328 screenA156000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15296 screenA156000Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows15328_15360 : List CellEndpoint := [
  ⟨3142253,3463614⟩,
  ⟨3142213,3463579⟩,
  ⟨3142172,3463544⟩,
  ⟨3142131,3463509⟩,
  ⟨3142091,3463474⟩,
  ⟨3142050,3463439⟩,
  ⟨3142010,3463404⟩,
  ⟨3141969,3463369⟩,
  ⟨3141928,3463334⟩,
  ⟨3141888,3463299⟩,
  ⟨3141847,3463264⟩,
  ⟨3141806,3463228⟩,
  ⟨3141766,3463193⟩,
  ⟨3141725,3463158⟩,
  ⟨3141685,3463123⟩,
  ⟨3141644,3463088⟩,
  ⟨3141603,3463053⟩,
  ⟨3141563,3463018⟩,
  ⟨3141522,3462983⟩,
  ⟨3141481,3462948⟩,
  ⟨3141441,3462913⟩,
  ⟨3141400,3462878⟩,
  ⟨3141360,3462843⟩,
  ⟨3141319,3462808⟩,
  ⟨3141278,3462773⟩,
  ⟨3141238,3462737⟩,
  ⟨3141197,3462702⟩,
  ⟨3141157,3462667⟩,
  ⟨3141116,3462632⟩,
  ⟨3141075,3462597⟩,
  ⟨3141035,3462562⟩,
  ⟨3140994,3462527⟩
]

theorem screenA156000Block15328_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15328 screenA156000Boundary15360 screenA156000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 119000 100 92 1900000 15328 screenA156000Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA156000Rows14848_14912 : List CellEndpoint := screenA156000Rows14848_14880++screenA156000Rows14880_14912
theorem screenA156000Block14848_14912 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14848 screenA156000Boundary14912 screenA156000Rows14848_14912 :=
  screenA156000Block14848_14880.append screenA156000Block14880_14912

def screenA156000Rows14912_14976 : List CellEndpoint := screenA156000Rows14912_14944++screenA156000Rows14944_14976
theorem screenA156000Block14912_14976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14912 screenA156000Boundary14976 screenA156000Rows14912_14976 :=
  screenA156000Block14912_14944.append screenA156000Block14944_14976

def screenA156000Rows14848_14976 : List CellEndpoint := screenA156000Rows14848_14912++screenA156000Rows14912_14976
theorem screenA156000Block14848_14976 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14848 screenA156000Boundary14976 screenA156000Rows14848_14976 :=
  screenA156000Block14848_14912.append screenA156000Block14912_14976

def screenA156000Rows14976_15040 : List CellEndpoint := screenA156000Rows14976_15008++screenA156000Rows15008_15040
theorem screenA156000Block14976_15040 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14976 screenA156000Boundary15040 screenA156000Rows14976_15040 :=
  screenA156000Block14976_15008.append screenA156000Block15008_15040

def screenA156000Rows15040_15104 : List CellEndpoint := screenA156000Rows15040_15072++screenA156000Rows15072_15104
theorem screenA156000Block15040_15104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15040 screenA156000Boundary15104 screenA156000Rows15040_15104 :=
  screenA156000Block15040_15072.append screenA156000Block15072_15104

def screenA156000Rows14976_15104 : List CellEndpoint := screenA156000Rows14976_15040++screenA156000Rows15040_15104
theorem screenA156000Block14976_15104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14976 screenA156000Boundary15104 screenA156000Rows14976_15104 :=
  screenA156000Block14976_15040.append screenA156000Block15040_15104

def screenA156000Rows14848_15104 : List CellEndpoint := screenA156000Rows14848_14976++screenA156000Rows14976_15104
theorem screenA156000Block14848_15104 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14848 screenA156000Boundary15104 screenA156000Rows14848_15104 :=
  screenA156000Block14848_14976.append screenA156000Block14976_15104

def screenA156000Rows15104_15168 : List CellEndpoint := screenA156000Rows15104_15136++screenA156000Rows15136_15168
theorem screenA156000Block15104_15168 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15104 screenA156000Boundary15168 screenA156000Rows15104_15168 :=
  screenA156000Block15104_15136.append screenA156000Block15136_15168

def screenA156000Rows15168_15232 : List CellEndpoint := screenA156000Rows15168_15200++screenA156000Rows15200_15232
theorem screenA156000Block15168_15232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15168 screenA156000Boundary15232 screenA156000Rows15168_15232 :=
  screenA156000Block15168_15200.append screenA156000Block15200_15232

def screenA156000Rows15104_15232 : List CellEndpoint := screenA156000Rows15104_15168++screenA156000Rows15168_15232
theorem screenA156000Block15104_15232 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15104 screenA156000Boundary15232 screenA156000Rows15104_15232 :=
  screenA156000Block15104_15168.append screenA156000Block15168_15232

def screenA156000Rows15232_15296 : List CellEndpoint := screenA156000Rows15232_15264++screenA156000Rows15264_15296
theorem screenA156000Block15232_15296 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15232 screenA156000Boundary15296 screenA156000Rows15232_15296 :=
  screenA156000Block15232_15264.append screenA156000Block15264_15296

def screenA156000Rows15296_15360 : List CellEndpoint := screenA156000Rows15296_15328++screenA156000Rows15328_15360
theorem screenA156000Block15296_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15296 screenA156000Boundary15360 screenA156000Rows15296_15360 :=
  screenA156000Block15296_15328.append screenA156000Block15328_15360

def screenA156000Rows15232_15360 : List CellEndpoint := screenA156000Rows15232_15296++screenA156000Rows15296_15360
theorem screenA156000Block15232_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15232 screenA156000Boundary15360 screenA156000Rows15232_15360 :=
  screenA156000Block15232_15296.append screenA156000Block15296_15360

def screenA156000Rows15104_15360 : List CellEndpoint := screenA156000Rows15104_15232++screenA156000Rows15232_15360
theorem screenA156000Block15104_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary15104 screenA156000Boundary15360 screenA156000Rows15104_15360 :=
  screenA156000Block15104_15232.append screenA156000Block15232_15360

def screenA156000Rows14848_15360 : List CellEndpoint := screenA156000Rows14848_15104++screenA156000Rows15104_15360
theorem screenA156000Block14848_15360 : GridCertificateBlock screenA156000Parameters screenA156000Boundary14848 screenA156000Boundary15360 screenA156000Rows14848_15360 :=
  screenA156000Block14848_15104.append screenA156000Block15104_15360

end V8.RealModel.ScreenGrid
