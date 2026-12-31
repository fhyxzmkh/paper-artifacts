import V8Math.ScreenA121100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA121100Rows15872_15904 : List CellEndpoint := [
  ⟨3038475,3371607⟩,
  ⟨3038434,3371572⟩,
  ⟨3038393,3371538⟩,
  ⟨3038352,3371503⟩,
  ⟨3038311,3371468⟩,
  ⟨3038271,3371434⟩,
  ⟨3038230,3371399⟩,
  ⟨3038189,3371364⟩,
  ⟨3038148,3371330⟩,
  ⟨3038107,3371295⟩,
  ⟨3038067,3371260⟩,
  ⟨3038026,3371225⟩,
  ⟨3037985,3371191⟩,
  ⟨3037944,3371156⟩,
  ⟨3037903,3371121⟩,
  ⟨3037863,3371087⟩,
  ⟨3037822,3371052⟩,
  ⟨3037781,3371017⟩,
  ⟨3037740,3370983⟩,
  ⟨3037699,3370948⟩,
  ⟨3037659,3370913⟩,
  ⟨3037618,3370879⟩,
  ⟨3037577,3370844⟩,
  ⟨3037536,3370809⟩,
  ⟨3037495,3370775⟩,
  ⟨3037455,3370740⟩,
  ⟨3037414,3370705⟩,
  ⟨3037373,3370671⟩,
  ⟨3037332,3370636⟩,
  ⟨3037292,3370601⟩,
  ⟨3037251,3370567⟩,
  ⟨3037210,3370532⟩
]

theorem screenA121100Block15872_15904 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15872 screenA121100Boundary15904 screenA121100Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15872 screenA121100Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15904_15936 : List CellEndpoint := [
  ⟨3037169,3370497⟩,
  ⟨3037128,3370463⟩,
  ⟨3037088,3370428⟩,
  ⟨3037047,3370394⟩,
  ⟨3037006,3370359⟩,
  ⟨3036965,3370324⟩,
  ⟨3036925,3370290⟩,
  ⟨3036884,3370255⟩,
  ⟨3036843,3370220⟩,
  ⟨3036802,3370186⟩,
  ⟨3036762,3370151⟩,
  ⟨3036721,3370116⟩,
  ⟨3036680,3370082⟩,
  ⟨3036639,3370047⟩,
  ⟨3036599,3370013⟩,
  ⟨3036558,3369978⟩,
  ⟨3036517,3369943⟩,
  ⟨3036476,3369909⟩,
  ⟨3036436,3369874⟩,
  ⟨3036395,3369839⟩,
  ⟨3036354,3369805⟩,
  ⟨3036313,3369770⟩,
  ⟨3036273,3369736⟩,
  ⟨3036232,3369701⟩,
  ⟨3036191,3369666⟩,
  ⟨3036150,3369632⟩,
  ⟨3036110,3369597⟩,
  ⟨3036069,3369563⟩,
  ⟨3036028,3369528⟩,
  ⟨3035988,3369493⟩,
  ⟨3035947,3369459⟩,
  ⟨3035906,3369424⟩
]

theorem screenA121100Block15904_15936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15904 screenA121100Boundary15936 screenA121100Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15904 screenA121100Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15936_15968 : List CellEndpoint := [
  ⟨3035865,3369390⟩,
  ⟨3035825,3369355⟩,
  ⟨3035784,3369320⟩,
  ⟨3035743,3369286⟩,
  ⟨3035703,3369251⟩,
  ⟨3035662,3369217⟩,
  ⟨3035621,3369182⟩,
  ⟨3035580,3369148⟩,
  ⟨3035540,3369113⟩,
  ⟨3035499,3369078⟩,
  ⟨3035458,3369044⟩,
  ⟨3035418,3369009⟩,
  ⟨3035377,3368975⟩,
  ⟨3035336,3368940⟩,
  ⟨3035296,3368906⟩,
  ⟨3035255,3368871⟩,
  ⟨3035214,3368836⟩,
  ⟨3035173,3368802⟩,
  ⟨3035133,3368767⟩,
  ⟨3035092,3368733⟩,
  ⟨3035051,3368698⟩,
  ⟨3035011,3368664⟩,
  ⟨3034970,3368629⟩,
  ⟨3034929,3368595⟩,
  ⟨3034889,3368560⟩,
  ⟨3034848,3368526⟩,
  ⟨3034807,3368491⟩,
  ⟨3034767,3368456⟩,
  ⟨3034726,3368422⟩,
  ⟨3034685,3368387⟩,
  ⟨3034645,3368353⟩,
  ⟨3034604,3368318⟩
]

theorem screenA121100Block15936_15968 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15936 screenA121100Boundary15968 screenA121100Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15936 screenA121100Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15968_16000 : List CellEndpoint := [
  ⟨3034563,3368284⟩,
  ⟨3034523,3368249⟩,
  ⟨3034482,3368215⟩,
  ⟨3034441,3368180⟩,
  ⟨3034401,3368146⟩,
  ⟨3034360,3368111⟩,
  ⟨3034319,3368077⟩,
  ⟨3034279,3368042⟩,
  ⟨3034238,3368008⟩,
  ⟨3034197,3367973⟩,
  ⟨3034157,3367939⟩,
  ⟨3034116,3367904⟩,
  ⟨3034076,3367870⟩,
  ⟨3034035,3367835⟩,
  ⟨3033994,3367801⟩,
  ⟨3033954,3367766⟩,
  ⟨3033913,3367732⟩,
  ⟨3033872,3367697⟩,
  ⟨3033832,3367663⟩,
  ⟨3033791,3367628⟩,
  ⟨3033750,3367594⟩,
  ⟨3033710,3367559⟩,
  ⟨3033669,3367525⟩,
  ⟨3033629,3367490⟩,
  ⟨3033588,3367456⟩,
  ⟨3033547,3367421⟩,
  ⟨3033507,3367387⟩,
  ⟨3033466,3367352⟩,
  ⟨3033426,3367318⟩,
  ⟨3033385,3367283⟩,
  ⟨3033344,3367249⟩,
  ⟨3033304,3367214⟩
]

theorem screenA121100Block15968_16000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15968 screenA121100Boundary16000 screenA121100Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 15968 screenA121100Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16000_16032 : List CellEndpoint := [
  ⟨3033263,3367180⟩,
  ⟨3033222,3367145⟩,
  ⟨3033182,3367111⟩,
  ⟨3033141,3367076⟩,
  ⟨3033101,3367042⟩,
  ⟨3033060,3367007⟩,
  ⟨3033019,3366973⟩,
  ⟨3032979,3366939⟩,
  ⟨3032938,3366904⟩,
  ⟨3032898,3366870⟩,
  ⟨3032857,3366835⟩,
  ⟨3032817,3366801⟩,
  ⟨3032776,3366766⟩,
  ⟨3032735,3366732⟩,
  ⟨3032695,3366697⟩,
  ⟨3032654,3366663⟩,
  ⟨3032614,3366628⟩,
  ⟨3032573,3366594⟩,
  ⟨3032533,3366560⟩,
  ⟨3032492,3366525⟩,
  ⟨3032451,3366491⟩,
  ⟨3032411,3366456⟩,
  ⟨3032370,3366422⟩,
  ⟨3032330,3366387⟩,
  ⟨3032289,3366353⟩,
  ⟨3032249,3366319⟩,
  ⟨3032208,3366284⟩,
  ⟨3032167,3366250⟩,
  ⟨3032127,3366215⟩,
  ⟨3032086,3366181⟩,
  ⟨3032046,3366147⟩,
  ⟨3032005,3366112⟩
]

theorem screenA121100Block16000_16032 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16000 screenA121100Boundary16032 screenA121100Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16000 screenA121100Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16032_16064 : List CellEndpoint := [
  ⟨3031965,3366078⟩,
  ⟨3031924,3366043⟩,
  ⟨3031884,3366009⟩,
  ⟨3031843,3365974⟩,
  ⟨3031803,3365940⟩,
  ⟨3031762,3365906⟩,
  ⟨3031721,3365871⟩,
  ⟨3031681,3365837⟩,
  ⟨3031640,3365802⟩,
  ⟨3031600,3365768⟩,
  ⟨3031559,3365734⟩,
  ⟨3031519,3365699⟩,
  ⟨3031478,3365665⟩,
  ⟨3031438,3365630⟩,
  ⟨3031397,3365596⟩,
  ⟨3031357,3365562⟩,
  ⟨3031316,3365527⟩,
  ⟨3031276,3365493⟩,
  ⟨3031235,3365459⟩,
  ⟨3031195,3365424⟩,
  ⟨3031154,3365390⟩,
  ⟨3031114,3365355⟩,
  ⟨3031073,3365321⟩,
  ⟨3031033,3365287⟩,
  ⟨3030992,3365252⟩,
  ⟨3030952,3365218⟩,
  ⟨3030911,3365184⟩,
  ⟨3030871,3365149⟩,
  ⟨3030830,3365115⟩,
  ⟨3030790,3365081⟩,
  ⟨3030749,3365046⟩,
  ⟨3030709,3365012⟩
]

theorem screenA121100Block16032_16064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16032 screenA121100Boundary16064 screenA121100Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16032 screenA121100Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16064_16096 : List CellEndpoint := [
  ⟨3030668,3364977⟩,
  ⟨3030628,3364943⟩,
  ⟨3030587,3364909⟩,
  ⟨3030547,3364874⟩,
  ⟨3030506,3364840⟩,
  ⟨3030466,3364806⟩,
  ⟨3030425,3364771⟩,
  ⟨3030385,3364737⟩,
  ⟨3030344,3364703⟩,
  ⟨3030304,3364668⟩,
  ⟨3030263,3364634⟩,
  ⟨3030223,3364600⟩,
  ⟨3030182,3364565⟩,
  ⟨3030142,3364531⟩,
  ⟨3030101,3364497⟩,
  ⟨3030061,3364462⟩,
  ⟨3030021,3364428⟩,
  ⟨3029980,3364394⟩,
  ⟨3029940,3364359⟩,
  ⟨3029899,3364325⟩,
  ⟨3029859,3364291⟩,
  ⟨3029818,3364256⟩,
  ⟨3029778,3364222⟩,
  ⟨3029737,3364188⟩,
  ⟨3029697,3364154⟩,
  ⟨3029656,3364119⟩,
  ⟨3029616,3364085⟩,
  ⟨3029576,3364051⟩,
  ⟨3029535,3364016⟩,
  ⟨3029495,3363982⟩,
  ⟨3029454,3363948⟩,
  ⟨3029414,3363913⟩
]

theorem screenA121100Block16064_16096 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16064 screenA121100Boundary16096 screenA121100Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16064 screenA121100Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16096_16128 : List CellEndpoint := [
  ⟨3029373,3363879⟩,
  ⟨3029333,3363845⟩,
  ⟨3029292,3363811⟩,
  ⟨3029252,3363776⟩,
  ⟨3029212,3363742⟩,
  ⟨3029171,3363708⟩,
  ⟨3029131,3363673⟩,
  ⟨3029090,3363639⟩,
  ⟨3029050,3363605⟩,
  ⟨3029009,3363571⟩,
  ⟨3028969,3363536⟩,
  ⟨3028929,3363502⟩,
  ⟨3028888,3363468⟩,
  ⟨3028848,3363433⟩,
  ⟨3028807,3363399⟩,
  ⟨3028767,3363365⟩,
  ⟨3028727,3363331⟩,
  ⟨3028686,3363296⟩,
  ⟨3028646,3363262⟩,
  ⟨3028605,3363228⟩,
  ⟨3028565,3363194⟩,
  ⟨3028524,3363159⟩,
  ⟨3028484,3363125⟩,
  ⟨3028444,3363091⟩,
  ⟨3028403,3363057⟩,
  ⟨3028363,3363022⟩,
  ⟨3028323,3362988⟩,
  ⟨3028282,3362954⟩,
  ⟨3028242,3362920⟩,
  ⟨3028201,3362885⟩,
  ⟨3028161,3362851⟩,
  ⟨3028121,3362817⟩
]

theorem screenA121100Block16096_16128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16096 screenA121100Boundary16128 screenA121100Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16096 screenA121100Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16128_16160 : List CellEndpoint := [
  ⟨3028080,3362783⟩,
  ⟨3028040,3362748⟩,
  ⟨3027999,3362714⟩,
  ⟨3027959,3362680⟩,
  ⟨3027919,3362646⟩,
  ⟨3027878,3362612⟩,
  ⟨3027838,3362577⟩,
  ⟨3027798,3362543⟩,
  ⟨3027757,3362509⟩,
  ⟨3027717,3362475⟩,
  ⟨3027676,3362440⟩,
  ⟨3027636,3362406⟩,
  ⟨3027596,3362372⟩,
  ⟨3027555,3362338⟩,
  ⟨3027515,3362304⟩,
  ⟨3027475,3362269⟩,
  ⟨3027434,3362235⟩,
  ⟨3027394,3362201⟩,
  ⟨3027354,3362167⟩,
  ⟨3027313,3362133⟩,
  ⟨3027273,3362098⟩,
  ⟨3027233,3362064⟩,
  ⟨3027192,3362030⟩,
  ⟨3027152,3361996⟩,
  ⟨3027112,3361962⟩,
  ⟨3027071,3361927⟩,
  ⟨3027031,3361893⟩,
  ⟨3026991,3361859⟩,
  ⟨3026950,3361825⟩,
  ⟨3026910,3361791⟩,
  ⟨3026870,3361756⟩,
  ⟨3026829,3361722⟩
]

theorem screenA121100Block16128_16160 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16128 screenA121100Boundary16160 screenA121100Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16128 screenA121100Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16160_16192 : List CellEndpoint := [
  ⟨3026789,3361688⟩,
  ⟨3026749,3361654⟩,
  ⟨3026708,3361620⟩,
  ⟨3026668,3361586⟩,
  ⟨3026628,3361551⟩,
  ⟨3026587,3361517⟩,
  ⟨3026547,3361483⟩,
  ⟨3026507,3361449⟩,
  ⟨3026466,3361415⟩,
  ⟨3026426,3361381⟩,
  ⟨3026386,3361346⟩,
  ⟨3026345,3361312⟩,
  ⟨3026305,3361278⟩,
  ⟨3026265,3361244⟩,
  ⟨3026224,3361210⟩,
  ⟨3026184,3361176⟩,
  ⟨3026144,3361141⟩,
  ⟨3026104,3361107⟩,
  ⟨3026063,3361073⟩,
  ⟨3026023,3361039⟩,
  ⟨3025983,3361005⟩,
  ⟨3025942,3360971⟩,
  ⟨3025902,3360937⟩,
  ⟨3025862,3360902⟩,
  ⟨3025822,3360868⟩,
  ⟨3025781,3360834⟩,
  ⟨3025741,3360800⟩,
  ⟨3025701,3360766⟩,
  ⟨3025660,3360732⟩,
  ⟨3025620,3360698⟩,
  ⟨3025580,3360664⟩,
  ⟨3025540,3360629⟩
]

theorem screenA121100Block16160_16192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16160 screenA121100Boundary16192 screenA121100Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16160 screenA121100Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16192_16224 : List CellEndpoint := [
  ⟨3025499,3360595⟩,
  ⟨3025459,3360561⟩,
  ⟨3025419,3360527⟩,
  ⟨3025379,3360493⟩,
  ⟨3025338,3360459⟩,
  ⟨3025298,3360425⟩,
  ⟨3025258,3360391⟩,
  ⟨3025217,3360357⟩,
  ⟨3025177,3360322⟩,
  ⟨3025137,3360288⟩,
  ⟨3025097,3360254⟩,
  ⟨3025056,3360220⟩,
  ⟨3025016,3360186⟩,
  ⟨3024976,3360152⟩,
  ⟨3024936,3360118⟩,
  ⟨3024895,3360084⟩,
  ⟨3024855,3360050⟩,
  ⟨3024815,3360016⟩,
  ⟨3024775,3359981⟩,
  ⟨3024735,3359947⟩,
  ⟨3024694,3359913⟩,
  ⟨3024654,3359879⟩,
  ⟨3024614,3359845⟩,
  ⟨3024574,3359811⟩,
  ⟨3024533,3359777⟩,
  ⟨3024493,3359743⟩,
  ⟨3024453,3359709⟩,
  ⟨3024413,3359675⟩,
  ⟨3024372,3359641⟩,
  ⟨3024332,3359607⟩,
  ⟨3024292,3359573⟩,
  ⟨3024252,3359538⟩
]

theorem screenA121100Block16192_16224 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16192 screenA121100Boundary16224 screenA121100Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16192 screenA121100Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16224_16256 : List CellEndpoint := [
  ⟨3024212,3359504⟩,
  ⟨3024171,3359470⟩,
  ⟨3024131,3359436⟩,
  ⟨3024091,3359402⟩,
  ⟨3024051,3359368⟩,
  ⟨3024011,3359334⟩,
  ⟨3023970,3359300⟩,
  ⟨3023930,3359266⟩,
  ⟨3023890,3359232⟩,
  ⟨3023850,3359198⟩,
  ⟨3023810,3359164⟩,
  ⟨3023769,3359130⟩,
  ⟨3023729,3359096⟩,
  ⟨3023689,3359062⟩,
  ⟨3023649,3359028⟩,
  ⟨3023609,3358994⟩,
  ⟨3023568,3358960⟩,
  ⟨3023528,3358926⟩,
  ⟨3023488,3358892⟩,
  ⟨3023448,3358858⟩,
  ⟨3023408,3358824⟩,
  ⟨3023368,3358790⟩,
  ⟨3023327,3358755⟩,
  ⟨3023287,3358721⟩,
  ⟨3023247,3358687⟩,
  ⟨3023207,3358653⟩,
  ⟨3023167,3358619⟩,
  ⟨3023126,3358585⟩,
  ⟨3023086,3358551⟩,
  ⟨3023046,3358517⟩,
  ⟨3023006,3358483⟩,
  ⟨3022966,3358449⟩
]

theorem screenA121100Block16224_16256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16224 screenA121100Boundary16256 screenA121100Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16224 screenA121100Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16256_16288 : List CellEndpoint := [
  ⟨3022926,3358415⟩,
  ⟨3022885,3358381⟩,
  ⟨3022845,3358347⟩,
  ⟨3022805,3358313⟩,
  ⟨3022765,3358279⟩,
  ⟨3022725,3358245⟩,
  ⟨3022685,3358211⟩,
  ⟨3022645,3358177⟩,
  ⟨3022604,3358143⟩,
  ⟨3022564,3358109⟩,
  ⟨3022524,3358075⟩,
  ⟨3022484,3358041⟩,
  ⟨3022444,3358007⟩,
  ⟨3022404,3357973⟩,
  ⟨3022364,3357939⟩,
  ⟨3022323,3357906⟩,
  ⟨3022283,3357872⟩,
  ⟨3022243,3357838⟩,
  ⟨3022203,3357804⟩,
  ⟨3022163,3357770⟩,
  ⟨3022123,3357736⟩,
  ⟨3022083,3357702⟩,
  ⟨3022042,3357668⟩,
  ⟨3022002,3357634⟩,
  ⟨3021962,3357600⟩,
  ⟨3021922,3357566⟩,
  ⟨3021882,3357532⟩,
  ⟨3021842,3357498⟩,
  ⟨3021802,3357464⟩,
  ⟨3021762,3357430⟩,
  ⟨3021721,3357396⟩,
  ⟨3021681,3357362⟩
]

theorem screenA121100Block16256_16288 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16256 screenA121100Boundary16288 screenA121100Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16256 screenA121100Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16288_16320 : List CellEndpoint := [
  ⟨3021641,3357328⟩,
  ⟨3021601,3357294⟩,
  ⟨3021561,3357260⟩,
  ⟨3021521,3357226⟩,
  ⟨3021481,3357192⟩,
  ⟨3021441,3357158⟩,
  ⟨3021401,3357124⟩,
  ⟨3021361,3357091⟩,
  ⟨3021320,3357057⟩,
  ⟨3021280,3357023⟩,
  ⟨3021240,3356989⟩,
  ⟨3021200,3356955⟩,
  ⟨3021160,3356921⟩,
  ⟨3021120,3356887⟩,
  ⟨3021080,3356853⟩,
  ⟨3021040,3356819⟩,
  ⟨3021000,3356785⟩,
  ⟨3020960,3356751⟩,
  ⟨3020920,3356717⟩,
  ⟨3020879,3356683⟩,
  ⟨3020839,3356650⟩,
  ⟨3020799,3356616⟩,
  ⟨3020759,3356582⟩,
  ⟨3020719,3356548⟩,
  ⟨3020679,3356514⟩,
  ⟨3020639,3356480⟩,
  ⟨3020599,3356446⟩,
  ⟨3020559,3356412⟩,
  ⟨3020519,3356378⟩,
  ⟨3020479,3356344⟩,
  ⟨3020439,3356311⟩,
  ⟨3020399,3356277⟩
]

theorem screenA121100Block16288_16320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16288 screenA121100Boundary16320 screenA121100Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16288 screenA121100Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16320_16352 : List CellEndpoint := [
  ⟨3020359,3356243⟩,
  ⟨3020319,3356209⟩,
  ⟨3020279,3356175⟩,
  ⟨3020238,3356141⟩,
  ⟨3020198,3356107⟩,
  ⟨3020158,3356073⟩,
  ⟨3020118,3356039⟩,
  ⟨3020078,3356006⟩,
  ⟨3020038,3355972⟩,
  ⟨3019998,3355938⟩,
  ⟨3019958,3355904⟩,
  ⟨3019918,3355870⟩,
  ⟨3019878,3355836⟩,
  ⟨3019838,3355802⟩,
  ⟨3019798,3355768⟩,
  ⟨3019758,3355735⟩,
  ⟨3019718,3355701⟩,
  ⟨3019678,3355667⟩,
  ⟨3019638,3355633⟩,
  ⟨3019598,3355599⟩,
  ⟨3019558,3355565⟩,
  ⟨3019518,3355531⟩,
  ⟨3019478,3355498⟩,
  ⟨3019438,3355464⟩,
  ⟨3019398,3355430⟩,
  ⟨3019358,3355396⟩,
  ⟨3019318,3355362⟩,
  ⟨3019278,3355328⟩,
  ⟨3019238,3355295⟩,
  ⟨3019198,3355261⟩,
  ⟨3019158,3355227⟩,
  ⟨3019118,3355193⟩
]

theorem screenA121100Block16320_16352 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16320 screenA121100Boundary16352 screenA121100Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16320 screenA121100Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows16352_16384 : List CellEndpoint := [
  ⟨3019078,3355159⟩,
  ⟨3019038,3355125⟩,
  ⟨3018998,3355092⟩,
  ⟨3018958,3355058⟩,
  ⟨3018918,3355024⟩,
  ⟨3018878,3354990⟩,
  ⟨3018838,3354956⟩,
  ⟨3018798,3354922⟩,
  ⟨3018758,3354889⟩,
  ⟨3018718,3354855⟩,
  ⟨3018678,3354821⟩,
  ⟨3018638,3354787⟩,
  ⟨3018598,3354753⟩,
  ⟨3018558,3354719⟩,
  ⟨3018518,3354686⟩,
  ⟨3018478,3354652⟩,
  ⟨3018438,3354618⟩,
  ⟨3018398,3354584⟩,
  ⟨3018358,3354550⟩,
  ⟨3018318,3354517⟩,
  ⟨3018278,3354483⟩,
  ⟨3018238,3354449⟩,
  ⟨3018198,3354415⟩,
  ⟨3018158,3354381⟩,
  ⟨3018118,3354348⟩,
  ⟨3018078,3354314⟩,
  ⟨3018039,3354280⟩,
  ⟨3017999,3354246⟩,
  ⟨3017959,3354213⟩,
  ⟨3017919,3354179⟩,
  ⟨3017879,3354145⟩,
  ⟨3017839,3354111⟩
]

theorem screenA121100Block16352_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16352 screenA121100Boundary16384 screenA121100Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 91000 100 92 1850000 16352 screenA121100Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA121100Rows15872_15936 : List CellEndpoint := screenA121100Rows15872_15904++screenA121100Rows15904_15936
theorem screenA121100Block15872_15936 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15872 screenA121100Boundary15936 screenA121100Rows15872_15936 :=
  screenA121100Block15872_15904.append screenA121100Block15904_15936

def screenA121100Rows15936_16000 : List CellEndpoint := screenA121100Rows15936_15968++screenA121100Rows15968_16000
theorem screenA121100Block15936_16000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15936 screenA121100Boundary16000 screenA121100Rows15936_16000 :=
  screenA121100Block15936_15968.append screenA121100Block15968_16000

def screenA121100Rows15872_16000 : List CellEndpoint := screenA121100Rows15872_15936++screenA121100Rows15936_16000
theorem screenA121100Block15872_16000 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15872 screenA121100Boundary16000 screenA121100Rows15872_16000 :=
  screenA121100Block15872_15936.append screenA121100Block15936_16000

def screenA121100Rows16000_16064 : List CellEndpoint := screenA121100Rows16000_16032++screenA121100Rows16032_16064
theorem screenA121100Block16000_16064 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16000 screenA121100Boundary16064 screenA121100Rows16000_16064 :=
  screenA121100Block16000_16032.append screenA121100Block16032_16064

def screenA121100Rows16064_16128 : List CellEndpoint := screenA121100Rows16064_16096++screenA121100Rows16096_16128
theorem screenA121100Block16064_16128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16064 screenA121100Boundary16128 screenA121100Rows16064_16128 :=
  screenA121100Block16064_16096.append screenA121100Block16096_16128

def screenA121100Rows16000_16128 : List CellEndpoint := screenA121100Rows16000_16064++screenA121100Rows16064_16128
theorem screenA121100Block16000_16128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16000 screenA121100Boundary16128 screenA121100Rows16000_16128 :=
  screenA121100Block16000_16064.append screenA121100Block16064_16128

def screenA121100Rows15872_16128 : List CellEndpoint := screenA121100Rows15872_16000++screenA121100Rows16000_16128
theorem screenA121100Block15872_16128 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15872 screenA121100Boundary16128 screenA121100Rows15872_16128 :=
  screenA121100Block15872_16000.append screenA121100Block16000_16128

def screenA121100Rows16128_16192 : List CellEndpoint := screenA121100Rows16128_16160++screenA121100Rows16160_16192
theorem screenA121100Block16128_16192 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16128 screenA121100Boundary16192 screenA121100Rows16128_16192 :=
  screenA121100Block16128_16160.append screenA121100Block16160_16192

def screenA121100Rows16192_16256 : List CellEndpoint := screenA121100Rows16192_16224++screenA121100Rows16224_16256
theorem screenA121100Block16192_16256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16192 screenA121100Boundary16256 screenA121100Rows16192_16256 :=
  screenA121100Block16192_16224.append screenA121100Block16224_16256

def screenA121100Rows16128_16256 : List CellEndpoint := screenA121100Rows16128_16192++screenA121100Rows16192_16256
theorem screenA121100Block16128_16256 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16128 screenA121100Boundary16256 screenA121100Rows16128_16256 :=
  screenA121100Block16128_16192.append screenA121100Block16192_16256

def screenA121100Rows16256_16320 : List CellEndpoint := screenA121100Rows16256_16288++screenA121100Rows16288_16320
theorem screenA121100Block16256_16320 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16256 screenA121100Boundary16320 screenA121100Rows16256_16320 :=
  screenA121100Block16256_16288.append screenA121100Block16288_16320

def screenA121100Rows16320_16384 : List CellEndpoint := screenA121100Rows16320_16352++screenA121100Rows16352_16384
theorem screenA121100Block16320_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16320 screenA121100Boundary16384 screenA121100Rows16320_16384 :=
  screenA121100Block16320_16352.append screenA121100Block16352_16384

def screenA121100Rows16256_16384 : List CellEndpoint := screenA121100Rows16256_16320++screenA121100Rows16320_16384
theorem screenA121100Block16256_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16256 screenA121100Boundary16384 screenA121100Rows16256_16384 :=
  screenA121100Block16256_16320.append screenA121100Block16320_16384

def screenA121100Rows16128_16384 : List CellEndpoint := screenA121100Rows16128_16256++screenA121100Rows16256_16384
theorem screenA121100Block16128_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary16128 screenA121100Boundary16384 screenA121100Rows16128_16384 :=
  screenA121100Block16128_16256.append screenA121100Block16256_16384

def screenA121100Rows15872_16384 : List CellEndpoint := screenA121100Rows15872_16128++screenA121100Rows16128_16384
theorem screenA121100Block15872_16384 : GridCertificateBlock screenA121100Parameters screenA121100Boundary15872 screenA121100Boundary16384 screenA121100Rows15872_16384 :=
  screenA121100Block15872_16128.append screenA121100Block16128_16384

end V8.RealModel.ScreenGrid
