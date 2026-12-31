import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows15360_15392 : List CellEndpoint := [
  ⟨3110969,3433783⟩,
  ⟨3110929,3433748⟩,
  ⟨3110888,3433713⟩,
  ⟨3110847,3433677⟩,
  ⟨3110806,3433642⟩,
  ⟨3110765,3433607⟩,
  ⟨3110725,3433572⟩,
  ⟨3110684,3433536⟩,
  ⟨3110643,3433501⟩,
  ⟨3110602,3433466⟩,
  ⟨3110561,3433431⟩,
  ⟨3110521,3433395⟩,
  ⟨3110480,3433360⟩,
  ⟨3110439,3433325⟩,
  ⟨3110398,3433289⟩,
  ⟨3110358,3433254⟩,
  ⟨3110317,3433219⟩,
  ⟨3110276,3433184⟩,
  ⟨3110235,3433148⟩,
  ⟨3110195,3433113⟩,
  ⟨3110154,3433078⟩,
  ⟨3110113,3433043⟩,
  ⟨3110072,3433007⟩,
  ⟨3110032,3432972⟩,
  ⟨3109991,3432937⟩,
  ⟨3109950,3432902⟩,
  ⟨3109909,3432866⟩,
  ⟨3109869,3432831⟩,
  ⟨3109828,3432796⟩,
  ⟨3109787,3432761⟩,
  ⟨3109746,3432725⟩,
  ⟨3109706,3432690⟩
]

theorem screenA142000Block15360_15392 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary15392 screenA142000Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15360 screenA142000Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15392_15424 : List CellEndpoint := [
  ⟨3109665,3432655⟩,
  ⟨3109624,3432620⟩,
  ⟨3109583,3432584⟩,
  ⟨3109543,3432549⟩,
  ⟨3109502,3432514⟩,
  ⟨3109461,3432479⟩,
  ⟨3109421,3432444⟩,
  ⟨3109380,3432408⟩,
  ⟨3109339,3432373⟩,
  ⟨3109298,3432338⟩,
  ⟨3109258,3432303⟩,
  ⟨3109217,3432267⟩,
  ⟨3109176,3432232⟩,
  ⟨3109136,3432197⟩,
  ⟨3109095,3432162⟩,
  ⟨3109054,3432127⟩,
  ⟨3109013,3432091⟩,
  ⟨3108973,3432056⟩,
  ⟨3108932,3432021⟩,
  ⟨3108891,3431986⟩,
  ⟨3108851,3431951⟩,
  ⟨3108810,3431915⟩,
  ⟨3108769,3431880⟩,
  ⟨3108729,3431845⟩,
  ⟨3108688,3431810⟩,
  ⟨3108647,3431775⟩,
  ⟨3108606,3431740⟩,
  ⟨3108566,3431704⟩,
  ⟨3108525,3431669⟩,
  ⟨3108484,3431634⟩,
  ⟨3108444,3431599⟩,
  ⟨3108403,3431564⟩
]

theorem screenA142000Block15392_15424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15392 screenA142000Boundary15424 screenA142000Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15392 screenA142000Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15424_15456 : List CellEndpoint := [
  ⟨3108362,3431528⟩,
  ⟨3108322,3431493⟩,
  ⟨3108281,3431458⟩,
  ⟨3108240,3431423⟩,
  ⟨3108200,3431388⟩,
  ⟨3108159,3431353⟩,
  ⟨3108118,3431317⟩,
  ⟨3108078,3431282⟩,
  ⟨3108037,3431247⟩,
  ⟨3107996,3431212⟩,
  ⟨3107956,3431177⟩,
  ⟨3107915,3431142⟩,
  ⟨3107874,3431107⟩,
  ⟨3107834,3431071⟩,
  ⟨3107793,3431036⟩,
  ⟨3107752,3431001⟩,
  ⟨3107712,3430966⟩,
  ⟨3107671,3430931⟩,
  ⟨3107630,3430896⟩,
  ⟨3107590,3430861⟩,
  ⟨3107549,3430825⟩,
  ⟨3107509,3430790⟩,
  ⟨3107468,3430755⟩,
  ⟨3107427,3430720⟩,
  ⟨3107387,3430685⟩,
  ⟨3107346,3430650⟩,
  ⟨3107305,3430615⟩,
  ⟨3107265,3430580⟩,
  ⟨3107224,3430544⟩,
  ⟨3107184,3430509⟩,
  ⟨3107143,3430474⟩,
  ⟨3107102,3430439⟩
]

theorem screenA142000Block15424_15456 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15424 screenA142000Boundary15456 screenA142000Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15424 screenA142000Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15456_15488 : List CellEndpoint := [
  ⟨3107062,3430404⟩,
  ⟨3107021,3430369⟩,
  ⟨3106980,3430334⟩,
  ⟨3106940,3430299⟩,
  ⟨3106899,3430264⟩,
  ⟨3106859,3430228⟩,
  ⟨3106818,3430193⟩,
  ⟨3106777,3430158⟩,
  ⟨3106737,3430123⟩,
  ⟨3106696,3430088⟩,
  ⟨3106656,3430053⟩,
  ⟨3106615,3430018⟩,
  ⟨3106574,3429983⟩,
  ⟨3106534,3429948⟩,
  ⟨3106493,3429913⟩,
  ⟨3106453,3429878⟩,
  ⟨3106412,3429843⟩,
  ⟨3106371,3429807⟩,
  ⟨3106331,3429772⟩,
  ⟨3106290,3429737⟩,
  ⟨3106250,3429702⟩,
  ⟨3106209,3429667⟩,
  ⟨3106169,3429632⟩,
  ⟨3106128,3429597⟩,
  ⟨3106087,3429562⟩,
  ⟨3106047,3429527⟩,
  ⟨3106006,3429492⟩,
  ⟨3105966,3429457⟩,
  ⟨3105925,3429422⟩,
  ⟨3105885,3429387⟩,
  ⟨3105844,3429352⟩,
  ⟨3105803,3429317⟩
]

theorem screenA142000Block15456_15488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15456 screenA142000Boundary15488 screenA142000Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15456 screenA142000Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15488_15520 : List CellEndpoint := [
  ⟨3105763,3429282⟩,
  ⟨3105722,3429247⟩,
  ⟨3105682,3429211⟩,
  ⟨3105641,3429176⟩,
  ⟨3105601,3429141⟩,
  ⟨3105560,3429106⟩,
  ⟨3105520,3429071⟩,
  ⟨3105479,3429036⟩,
  ⟨3105438,3429001⟩,
  ⟨3105398,3428966⟩,
  ⟨3105357,3428931⟩,
  ⟨3105317,3428896⟩,
  ⟨3105276,3428861⟩,
  ⟨3105236,3428826⟩,
  ⟨3105195,3428791⟩,
  ⟨3105155,3428756⟩,
  ⟨3105114,3428721⟩,
  ⟨3105074,3428686⟩,
  ⟨3105033,3428651⟩,
  ⟨3104993,3428616⟩,
  ⟨3104952,3428581⟩,
  ⟨3104912,3428546⟩,
  ⟨3104871,3428511⟩,
  ⟨3104831,3428476⟩,
  ⟨3104790,3428441⟩,
  ⟨3104750,3428406⟩,
  ⟨3104709,3428371⟩,
  ⟨3104669,3428336⟩,
  ⟨3104628,3428301⟩,
  ⟨3104588,3428266⟩,
  ⟨3104547,3428231⟩,
  ⟨3104507,3428196⟩
]

theorem screenA142000Block15488_15520 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15488 screenA142000Boundary15520 screenA142000Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15488 screenA142000Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15520_15552 : List CellEndpoint := [
  ⟨3104466,3428161⟩,
  ⟨3104426,3428126⟩,
  ⟨3104385,3428091⟩,
  ⟨3104345,3428056⟩,
  ⟨3104304,3428021⟩,
  ⟨3104264,3427986⟩,
  ⟨3104223,3427951⟩,
  ⟨3104183,3427916⟩,
  ⟨3104142,3427881⟩,
  ⟨3104102,3427846⟩,
  ⟨3104061,3427811⟩,
  ⟨3104021,3427776⟩,
  ⟨3103980,3427741⟩,
  ⟨3103940,3427707⟩,
  ⟨3103899,3427672⟩,
  ⟨3103859,3427637⟩,
  ⟨3103818,3427602⟩,
  ⟨3103778,3427567⟩,
  ⟨3103737,3427532⟩,
  ⟨3103697,3427497⟩,
  ⟨3103657,3427462⟩,
  ⟨3103616,3427427⟩,
  ⟨3103576,3427392⟩,
  ⟨3103535,3427357⟩,
  ⟨3103495,3427322⟩,
  ⟨3103454,3427287⟩,
  ⟨3103414,3427252⟩,
  ⟨3103373,3427217⟩,
  ⟨3103333,3427182⟩,
  ⟨3103293,3427147⟩,
  ⟨3103252,3427113⟩,
  ⟨3103212,3427078⟩
]

theorem screenA142000Block15520_15552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15520 screenA142000Boundary15552 screenA142000Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15520 screenA142000Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15552_15584 : List CellEndpoint := [
  ⟨3103171,3427043⟩,
  ⟨3103131,3427008⟩,
  ⟨3103090,3426973⟩,
  ⟨3103050,3426938⟩,
  ⟨3103009,3426903⟩,
  ⟨3102969,3426868⟩,
  ⟨3102929,3426833⟩,
  ⟨3102888,3426798⟩,
  ⟨3102848,3426763⟩,
  ⟨3102807,3426728⟩,
  ⟨3102767,3426694⟩,
  ⟨3102727,3426659⟩,
  ⟨3102686,3426624⟩,
  ⟨3102646,3426589⟩,
  ⟨3102605,3426554⟩,
  ⟨3102565,3426519⟩,
  ⟨3102525,3426484⟩,
  ⟨3102484,3426449⟩,
  ⟨3102444,3426414⟩,
  ⟨3102403,3426380⟩,
  ⟨3102363,3426345⟩,
  ⟨3102323,3426310⟩,
  ⟨3102282,3426275⟩,
  ⟨3102242,3426240⟩,
  ⟨3102201,3426205⟩,
  ⟨3102161,3426170⟩,
  ⟨3102121,3426135⟩,
  ⟨3102080,3426101⟩,
  ⟨3102040,3426066⟩,
  ⟨3101999,3426031⟩,
  ⟨3101959,3425996⟩,
  ⟨3101919,3425961⟩
]

theorem screenA142000Block15552_15584 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15552 screenA142000Boundary15584 screenA142000Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15552 screenA142000Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15584_15616 : List CellEndpoint := [
  ⟨3101878,3425926⟩,
  ⟨3101838,3425891⟩,
  ⟨3101798,3425856⟩,
  ⟨3101757,3425822⟩,
  ⟨3101717,3425787⟩,
  ⟨3101676,3425752⟩,
  ⟨3101636,3425717⟩,
  ⟨3101596,3425682⟩,
  ⟨3101555,3425647⟩,
  ⟨3101515,3425613⟩,
  ⟨3101475,3425578⟩,
  ⟨3101434,3425543⟩,
  ⟨3101394,3425508⟩,
  ⟨3101354,3425473⟩,
  ⟨3101313,3425438⟩,
  ⟨3101273,3425404⟩,
  ⟨3101233,3425369⟩,
  ⟨3101192,3425334⟩,
  ⟨3101152,3425299⟩,
  ⟨3101111,3425264⟩,
  ⟨3101071,3425229⟩,
  ⟨3101031,3425195⟩,
  ⟨3100990,3425160⟩,
  ⟨3100950,3425125⟩,
  ⟨3100910,3425090⟩,
  ⟨3100869,3425055⟩,
  ⟨3100829,3425021⟩,
  ⟨3100789,3424986⟩,
  ⟨3100748,3424951⟩,
  ⟨3100708,3424916⟩,
  ⟨3100668,3424881⟩,
  ⟨3100627,3424846⟩
]

theorem screenA142000Block15584_15616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15584 screenA142000Boundary15616 screenA142000Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15584 screenA142000Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15616_15648 : List CellEndpoint := [
  ⟨3100587,3424812⟩,
  ⟨3100547,3424777⟩,
  ⟨3100506,3424742⟩,
  ⟨3100466,3424707⟩,
  ⟨3100426,3424673⟩,
  ⟨3100386,3424638⟩,
  ⟨3100345,3424603⟩,
  ⟨3100305,3424568⟩,
  ⟨3100265,3424533⟩,
  ⟨3100224,3424499⟩,
  ⟨3100184,3424464⟩,
  ⟨3100144,3424429⟩,
  ⟨3100103,3424394⟩,
  ⟨3100063,3424359⟩,
  ⟨3100023,3424325⟩,
  ⟨3099983,3424290⟩,
  ⟨3099942,3424255⟩,
  ⟨3099902,3424220⟩,
  ⟨3099862,3424186⟩,
  ⟨3099821,3424151⟩,
  ⟨3099781,3424116⟩,
  ⟨3099741,3424081⟩,
  ⟨3099701,3424047⟩,
  ⟨3099660,3424012⟩,
  ⟨3099620,3423977⟩,
  ⟨3099580,3423942⟩,
  ⟨3099539,3423908⟩,
  ⟨3099499,3423873⟩,
  ⟨3099459,3423838⟩,
  ⟨3099419,3423803⟩,
  ⟨3099378,3423769⟩,
  ⟨3099338,3423734⟩
]

theorem screenA142000Block15616_15648 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15616 screenA142000Boundary15648 screenA142000Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15616 screenA142000Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15648_15680 : List CellEndpoint := [
  ⟨3099298,3423699⟩,
  ⟨3099258,3423664⟩,
  ⟨3099217,3423630⟩,
  ⟨3099177,3423595⟩,
  ⟨3099137,3423560⟩,
  ⟨3099097,3423525⟩,
  ⟨3099056,3423491⟩,
  ⟨3099016,3423456⟩,
  ⟨3098976,3423421⟩,
  ⟨3098936,3423387⟩,
  ⟨3098895,3423352⟩,
  ⟨3098855,3423317⟩,
  ⟨3098815,3423282⟩,
  ⟨3098775,3423248⟩,
  ⟨3098734,3423213⟩,
  ⟨3098694,3423178⟩,
  ⟨3098654,3423144⟩,
  ⟨3098614,3423109⟩,
  ⟨3098573,3423074⟩,
  ⟨3098533,3423040⟩,
  ⟨3098493,3423005⟩,
  ⟨3098453,3422970⟩,
  ⟨3098413,3422935⟩,
  ⟨3098372,3422901⟩,
  ⟨3098332,3422866⟩,
  ⟨3098292,3422831⟩,
  ⟨3098252,3422797⟩,
  ⟨3098211,3422762⟩,
  ⟨3098171,3422727⟩,
  ⟨3098131,3422693⟩,
  ⟨3098091,3422658⟩,
  ⟨3098051,3422623⟩
]

theorem screenA142000Block15648_15680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15648 screenA142000Boundary15680 screenA142000Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15648 screenA142000Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15680_15712 : List CellEndpoint := [
  ⟨3098010,3422589⟩,
  ⟨3097970,3422554⟩,
  ⟨3097930,3422519⟩,
  ⟨3097890,3422485⟩,
  ⟨3097850,3422450⟩,
  ⟨3097809,3422415⟩,
  ⟨3097769,3422381⟩,
  ⟨3097729,3422346⟩,
  ⟨3097689,3422311⟩,
  ⟨3097649,3422277⟩,
  ⟨3097609,3422242⟩,
  ⟨3097568,3422207⟩,
  ⟨3097528,3422173⟩,
  ⟨3097488,3422138⟩,
  ⟨3097448,3422103⟩,
  ⟨3097408,3422069⟩,
  ⟨3097368,3422034⟩,
  ⟨3097327,3421999⟩,
  ⟨3097287,3421965⟩,
  ⟨3097247,3421930⟩,
  ⟨3097207,3421895⟩,
  ⟨3097167,3421861⟩,
  ⟨3097127,3421826⟩,
  ⟨3097086,3421792⟩,
  ⟨3097046,3421757⟩,
  ⟨3097006,3421722⟩,
  ⟨3096966,3421688⟩,
  ⟨3096926,3421653⟩,
  ⟨3096886,3421618⟩,
  ⟨3096845,3421584⟩,
  ⟨3096805,3421549⟩,
  ⟨3096765,3421515⟩
]

theorem screenA142000Block15680_15712 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15680 screenA142000Boundary15712 screenA142000Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15680 screenA142000Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15712_15744 : List CellEndpoint := [
  ⟨3096725,3421480⟩,
  ⟨3096685,3421445⟩,
  ⟨3096645,3421411⟩,
  ⟨3096605,3421376⟩,
  ⟨3096565,3421341⟩,
  ⟨3096524,3421307⟩,
  ⟨3096484,3421272⟩,
  ⟨3096444,3421238⟩,
  ⟨3096404,3421203⟩,
  ⟨3096364,3421168⟩,
  ⟨3096324,3421134⟩,
  ⟨3096284,3421099⟩,
  ⟨3096244,3421065⟩,
  ⟨3096203,3421030⟩,
  ⟨3096163,3420996⟩,
  ⟨3096123,3420961⟩,
  ⟨3096083,3420926⟩,
  ⟨3096043,3420892⟩,
  ⟨3096003,3420857⟩,
  ⟨3095963,3420823⟩,
  ⟨3095923,3420788⟩,
  ⟨3095883,3420753⟩,
  ⟨3095842,3420719⟩,
  ⟨3095802,3420684⟩,
  ⟨3095762,3420650⟩,
  ⟨3095722,3420615⟩,
  ⟨3095682,3420581⟩,
  ⟨3095642,3420546⟩,
  ⟨3095602,3420511⟩,
  ⟨3095562,3420477⟩,
  ⟨3095522,3420442⟩,
  ⟨3095482,3420408⟩
]

theorem screenA142000Block15712_15744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15712 screenA142000Boundary15744 screenA142000Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15712 screenA142000Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15744_15776 : List CellEndpoint := [
  ⟨3095441,3420373⟩,
  ⟨3095401,3420339⟩,
  ⟨3095361,3420304⟩,
  ⟨3095321,3420270⟩,
  ⟨3095281,3420235⟩,
  ⟨3095241,3420201⟩,
  ⟨3095201,3420166⟩,
  ⟨3095161,3420131⟩,
  ⟨3095121,3420097⟩,
  ⟨3095081,3420062⟩,
  ⟨3095041,3420028⟩,
  ⟨3095001,3419993⟩,
  ⟨3094961,3419959⟩,
  ⟨3094921,3419924⟩,
  ⟨3094881,3419890⟩,
  ⟨3094840,3419855⟩,
  ⟨3094800,3419821⟩,
  ⟨3094760,3419786⟩,
  ⟨3094720,3419752⟩,
  ⟨3094680,3419717⟩,
  ⟨3094640,3419683⟩,
  ⟨3094600,3419648⟩,
  ⟨3094560,3419614⟩,
  ⟨3094520,3419579⟩,
  ⟨3094480,3419545⟩,
  ⟨3094440,3419510⟩,
  ⟨3094400,3419475⟩,
  ⟨3094360,3419441⟩,
  ⟨3094320,3419406⟩,
  ⟨3094280,3419372⟩,
  ⟨3094240,3419337⟩,
  ⟨3094200,3419303⟩
]

theorem screenA142000Block15744_15776 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15744 screenA142000Boundary15776 screenA142000Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15744 screenA142000Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15776_15808 : List CellEndpoint := [
  ⟨3094160,3419268⟩,
  ⟨3094120,3419234⟩,
  ⟨3094080,3419200⟩,
  ⟨3094040,3419165⟩,
  ⟨3094000,3419131⟩,
  ⟨3093960,3419096⟩,
  ⟨3093920,3419062⟩,
  ⟨3093879,3419027⟩,
  ⟨3093839,3418993⟩,
  ⟨3093799,3418958⟩,
  ⟨3093759,3418924⟩,
  ⟨3093719,3418889⟩,
  ⟨3093679,3418855⟩,
  ⟨3093639,3418820⟩,
  ⟨3093599,3418786⟩,
  ⟨3093559,3418751⟩,
  ⟨3093519,3418717⟩,
  ⟨3093479,3418682⟩,
  ⟨3093439,3418648⟩,
  ⟨3093399,3418613⟩,
  ⟨3093359,3418579⟩,
  ⟨3093319,3418545⟩,
  ⟨3093279,3418510⟩,
  ⟨3093239,3418476⟩,
  ⟨3093199,3418441⟩,
  ⟨3093159,3418407⟩,
  ⟨3093120,3418372⟩,
  ⟨3093080,3418338⟩,
  ⟨3093040,3418303⟩,
  ⟨3093000,3418269⟩,
  ⟨3092960,3418235⟩,
  ⟨3092920,3418200⟩
]

theorem screenA142000Block15776_15808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15776 screenA142000Boundary15808 screenA142000Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15776 screenA142000Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15808_15840 : List CellEndpoint := [
  ⟨3092880,3418166⟩,
  ⟨3092840,3418131⟩,
  ⟨3092800,3418097⟩,
  ⟨3092760,3418062⟩,
  ⟨3092720,3418028⟩,
  ⟨3092680,3417994⟩,
  ⟨3092640,3417959⟩,
  ⟨3092600,3417925⟩,
  ⟨3092560,3417890⟩,
  ⟨3092520,3417856⟩,
  ⟨3092480,3417821⟩,
  ⟨3092440,3417787⟩,
  ⟨3092400,3417753⟩,
  ⟨3092360,3417718⟩,
  ⟨3092320,3417684⟩,
  ⟨3092280,3417649⟩,
  ⟨3092240,3417615⟩,
  ⟨3092200,3417581⟩,
  ⟨3092161,3417546⟩,
  ⟨3092121,3417512⟩,
  ⟨3092081,3417477⟩,
  ⟨3092041,3417443⟩,
  ⟨3092001,3417409⟩,
  ⟨3091961,3417374⟩,
  ⟨3091921,3417340⟩,
  ⟨3091881,3417305⟩,
  ⟨3091841,3417271⟩,
  ⟨3091801,3417237⟩,
  ⟨3091761,3417202⟩,
  ⟨3091721,3417168⟩,
  ⟨3091681,3417134⟩,
  ⟨3091642,3417099⟩
]

theorem screenA142000Block15808_15840 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15808 screenA142000Boundary15840 screenA142000Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15808 screenA142000Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15840_15872 : List CellEndpoint := [
  ⟨3091602,3417065⟩,
  ⟨3091562,3417030⟩,
  ⟨3091522,3416996⟩,
  ⟨3091482,3416962⟩,
  ⟨3091442,3416927⟩,
  ⟨3091402,3416893⟩,
  ⟨3091362,3416859⟩,
  ⟨3091322,3416824⟩,
  ⟨3091282,3416790⟩,
  ⟨3091243,3416755⟩,
  ⟨3091203,3416721⟩,
  ⟨3091163,3416687⟩,
  ⟨3091123,3416652⟩,
  ⟨3091083,3416618⟩,
  ⟨3091043,3416584⟩,
  ⟨3091003,3416549⟩,
  ⟨3090963,3416515⟩,
  ⟨3090923,3416481⟩,
  ⟨3090884,3416446⟩,
  ⟨3090844,3416412⟩,
  ⟨3090804,3416378⟩,
  ⟨3090764,3416343⟩,
  ⟨3090724,3416309⟩,
  ⟨3090684,3416275⟩,
  ⟨3090644,3416240⟩,
  ⟨3090604,3416206⟩,
  ⟨3090565,3416172⟩,
  ⟨3090525,3416137⟩,
  ⟨3090485,3416103⟩,
  ⟨3090445,3416069⟩,
  ⟨3090405,3416034⟩,
  ⟨3090365,3416000⟩
]

theorem screenA142000Block15840_15872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15840 screenA142000Boundary15872 screenA142000Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15840 screenA142000Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15360_15424 : List CellEndpoint := screenA142000Rows15360_15392++screenA142000Rows15392_15424
theorem screenA142000Block15360_15424 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary15424 screenA142000Rows15360_15424 :=
  screenA142000Block15360_15392.append screenA142000Block15392_15424

def screenA142000Rows15424_15488 : List CellEndpoint := screenA142000Rows15424_15456++screenA142000Rows15456_15488
theorem screenA142000Block15424_15488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15424 screenA142000Boundary15488 screenA142000Rows15424_15488 :=
  screenA142000Block15424_15456.append screenA142000Block15456_15488

def screenA142000Rows15360_15488 : List CellEndpoint := screenA142000Rows15360_15424++screenA142000Rows15424_15488
theorem screenA142000Block15360_15488 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary15488 screenA142000Rows15360_15488 :=
  screenA142000Block15360_15424.append screenA142000Block15424_15488

def screenA142000Rows15488_15552 : List CellEndpoint := screenA142000Rows15488_15520++screenA142000Rows15520_15552
theorem screenA142000Block15488_15552 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15488 screenA142000Boundary15552 screenA142000Rows15488_15552 :=
  screenA142000Block15488_15520.append screenA142000Block15520_15552

def screenA142000Rows15552_15616 : List CellEndpoint := screenA142000Rows15552_15584++screenA142000Rows15584_15616
theorem screenA142000Block15552_15616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15552 screenA142000Boundary15616 screenA142000Rows15552_15616 :=
  screenA142000Block15552_15584.append screenA142000Block15584_15616

def screenA142000Rows15488_15616 : List CellEndpoint := screenA142000Rows15488_15552++screenA142000Rows15552_15616
theorem screenA142000Block15488_15616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15488 screenA142000Boundary15616 screenA142000Rows15488_15616 :=
  screenA142000Block15488_15552.append screenA142000Block15552_15616

def screenA142000Rows15360_15616 : List CellEndpoint := screenA142000Rows15360_15488++screenA142000Rows15488_15616
theorem screenA142000Block15360_15616 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary15616 screenA142000Rows15360_15616 :=
  screenA142000Block15360_15488.append screenA142000Block15488_15616

def screenA142000Rows15616_15680 : List CellEndpoint := screenA142000Rows15616_15648++screenA142000Rows15648_15680
theorem screenA142000Block15616_15680 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15616 screenA142000Boundary15680 screenA142000Rows15616_15680 :=
  screenA142000Block15616_15648.append screenA142000Block15648_15680

def screenA142000Rows15680_15744 : List CellEndpoint := screenA142000Rows15680_15712++screenA142000Rows15712_15744
theorem screenA142000Block15680_15744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15680 screenA142000Boundary15744 screenA142000Rows15680_15744 :=
  screenA142000Block15680_15712.append screenA142000Block15712_15744

def screenA142000Rows15616_15744 : List CellEndpoint := screenA142000Rows15616_15680++screenA142000Rows15680_15744
theorem screenA142000Block15616_15744 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15616 screenA142000Boundary15744 screenA142000Rows15616_15744 :=
  screenA142000Block15616_15680.append screenA142000Block15680_15744

def screenA142000Rows15744_15808 : List CellEndpoint := screenA142000Rows15744_15776++screenA142000Rows15776_15808
theorem screenA142000Block15744_15808 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15744 screenA142000Boundary15808 screenA142000Rows15744_15808 :=
  screenA142000Block15744_15776.append screenA142000Block15776_15808

def screenA142000Rows15808_15872 : List CellEndpoint := screenA142000Rows15808_15840++screenA142000Rows15840_15872
theorem screenA142000Block15808_15872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15808 screenA142000Boundary15872 screenA142000Rows15808_15872 :=
  screenA142000Block15808_15840.append screenA142000Block15840_15872

def screenA142000Rows15744_15872 : List CellEndpoint := screenA142000Rows15744_15808++screenA142000Rows15808_15872
theorem screenA142000Block15744_15872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15744 screenA142000Boundary15872 screenA142000Rows15744_15872 :=
  screenA142000Block15744_15808.append screenA142000Block15808_15872

def screenA142000Rows15616_15872 : List CellEndpoint := screenA142000Rows15616_15744++screenA142000Rows15744_15872
theorem screenA142000Block15616_15872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15616 screenA142000Boundary15872 screenA142000Rows15616_15872 :=
  screenA142000Block15616_15744.append screenA142000Block15744_15872

def screenA142000Rows15360_15872 : List CellEndpoint := screenA142000Rows15360_15616++screenA142000Rows15616_15872
theorem screenA142000Block15360_15872 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15360 screenA142000Boundary15872 screenA142000Rows15360_15872 :=
  screenA142000Block15360_15616.append screenA142000Block15616_15872

end V8.RealModel.ScreenGrid
