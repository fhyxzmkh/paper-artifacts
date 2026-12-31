import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows11776_11808 : List CellEndpoint := [
  ⟨3371583,3667774⟩,
  ⟨3371535,3667731⟩,
  ⟨3371487,3667687⟩,
  ⟨3371438,3667644⟩,
  ⟨3371390,3667600⟩,
  ⟨3371342,3667557⟩,
  ⟨3371293,3667514⟩,
  ⟨3371245,3667470⟩,
  ⟨3371197,3667427⟩,
  ⟨3371148,3667383⟩,
  ⟨3371100,3667340⟩,
  ⟨3371052,3667297⟩,
  ⟨3371003,3667253⟩,
  ⟨3370955,3667210⟩,
  ⟨3370907,3667166⟩,
  ⟨3370859,3667123⟩,
  ⟨3370810,3667080⟩,
  ⟨3370762,3667036⟩,
  ⟨3370714,3666993⟩,
  ⟨3370665,3666949⟩,
  ⟨3370617,3666906⟩,
  ⟨3370569,3666863⟩,
  ⟨3370521,3666819⟩,
  ⟨3370472,3666776⟩,
  ⟨3370424,3666733⟩,
  ⟨3370376,3666689⟩,
  ⟨3370328,3666646⟩,
  ⟨3370279,3666603⟩,
  ⟨3370231,3666559⟩,
  ⟨3370183,3666516⟩,
  ⟨3370135,3666473⟩,
  ⟨3370086,3666429⟩
]

theorem screenA198400Block11776_11808 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11776 screenA198400Boundary11808 screenA198400Rows11776_11808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11776 screenA198400Rows11776_11808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11808_11840 : List CellEndpoint := [
  ⟨3370038,3666386⟩,
  ⟨3369990,3666343⟩,
  ⟨3369942,3666299⟩,
  ⟨3369893,3666256⟩,
  ⟨3369845,3666213⟩,
  ⟨3369797,3666169⟩,
  ⟨3369749,3666126⟩,
  ⟨3369701,3666083⟩,
  ⟨3369652,3666039⟩,
  ⟨3369604,3665996⟩,
  ⟨3369556,3665953⟩,
  ⟨3369508,3665909⟩,
  ⟨3369459,3665866⟩,
  ⟨3369411,3665823⟩,
  ⟨3369363,3665780⟩,
  ⟨3369315,3665736⟩,
  ⟨3369267,3665693⟩,
  ⟨3369219,3665650⟩,
  ⟨3369170,3665606⟩,
  ⟨3369122,3665563⟩,
  ⟨3369074,3665520⟩,
  ⟨3369026,3665477⟩,
  ⟨3368978,3665433⟩,
  ⟨3368930,3665390⟩,
  ⟨3368881,3665347⟩,
  ⟨3368833,3665304⟩,
  ⟨3368785,3665260⟩,
  ⟨3368737,3665217⟩,
  ⟨3368689,3665174⟩,
  ⟨3368641,3665131⟩,
  ⟨3368593,3665087⟩,
  ⟨3368544,3665044⟩
]

theorem screenA198400Block11808_11840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11808 screenA198400Boundary11840 screenA198400Rows11808_11840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11808 screenA198400Rows11808_11840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11840_11872 : List CellEndpoint := [
  ⟨3368496,3665001⟩,
  ⟨3368448,3664958⟩,
  ⟨3368400,3664914⟩,
  ⟨3368352,3664871⟩,
  ⟨3368304,3664828⟩,
  ⟨3368256,3664785⟩,
  ⟨3368208,3664741⟩,
  ⟨3368159,3664698⟩,
  ⟨3368111,3664655⟩,
  ⟨3368063,3664612⟩,
  ⟨3368015,3664569⟩,
  ⟨3367967,3664525⟩,
  ⟨3367919,3664482⟩,
  ⟨3367871,3664439⟩,
  ⟨3367823,3664396⟩,
  ⟨3367775,3664353⟩,
  ⟨3367727,3664310⟩,
  ⟨3367678,3664266⟩,
  ⟨3367630,3664223⟩,
  ⟨3367582,3664180⟩,
  ⟨3367534,3664137⟩,
  ⟨3367486,3664094⟩,
  ⟨3367438,3664051⟩,
  ⟨3367390,3664007⟩,
  ⟨3367342,3663964⟩,
  ⟨3367294,3663921⟩,
  ⟨3367246,3663878⟩,
  ⟨3367198,3663835⟩,
  ⟨3367150,3663792⟩,
  ⟨3367102,3663748⟩,
  ⟨3367054,3663705⟩,
  ⟨3367006,3663662⟩
]

theorem screenA198400Block11840_11872 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11840 screenA198400Boundary11872 screenA198400Rows11840_11872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11840 screenA198400Rows11840_11872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11872_11904 : List CellEndpoint := [
  ⟨3366958,3663619⟩,
  ⟨3366910,3663576⟩,
  ⟨3366861,3663533⟩,
  ⟨3366813,3663490⟩,
  ⟨3366765,3663447⟩,
  ⟨3366717,3663403⟩,
  ⟨3366669,3663360⟩,
  ⟨3366621,3663317⟩,
  ⟨3366573,3663274⟩,
  ⟨3366525,3663231⟩,
  ⟨3366477,3663188⟩,
  ⟨3366429,3663145⟩,
  ⟨3366381,3663102⟩,
  ⟨3366333,3663059⟩,
  ⟨3366285,3663016⟩,
  ⟨3366237,3662972⟩,
  ⟨3366189,3662929⟩,
  ⟨3366141,3662886⟩,
  ⟨3366093,3662843⟩,
  ⟨3366045,3662800⟩,
  ⟨3365997,3662757⟩,
  ⟨3365949,3662714⟩,
  ⟨3365901,3662671⟩,
  ⟨3365854,3662628⟩,
  ⟨3365806,3662585⟩,
  ⟨3365758,3662542⟩,
  ⟨3365710,3662499⟩,
  ⟨3365662,3662456⟩,
  ⟨3365614,3662413⟩,
  ⟨3365566,3662370⟩,
  ⟨3365518,3662327⟩,
  ⟨3365470,3662284⟩
]

theorem screenA198400Block11872_11904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11872 screenA198400Boundary11904 screenA198400Rows11872_11904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11872 screenA198400Rows11872_11904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11904_11936 : List CellEndpoint := [
  ⟨3365422,3662241⟩,
  ⟨3365374,3662198⟩,
  ⟨3365326,3662154⟩,
  ⟨3365278,3662111⟩,
  ⟨3365230,3662068⟩,
  ⟨3365182,3662025⟩,
  ⟨3365134,3661982⟩,
  ⟨3365086,3661939⟩,
  ⟨3365039,3661896⟩,
  ⟨3364991,3661853⟩,
  ⟨3364943,3661810⟩,
  ⟨3364895,3661767⟩,
  ⟨3364847,3661724⟩,
  ⟨3364799,3661681⟩,
  ⟨3364751,3661638⟩,
  ⟨3364703,3661595⟩,
  ⟨3364655,3661552⟩,
  ⟨3364607,3661510⟩,
  ⟨3364560,3661467⟩,
  ⟨3364512,3661424⟩,
  ⟨3364464,3661381⟩,
  ⟨3364416,3661338⟩,
  ⟨3364368,3661295⟩,
  ⟨3364320,3661252⟩,
  ⟨3364272,3661209⟩,
  ⟨3364224,3661166⟩,
  ⟨3364177,3661123⟩,
  ⟨3364129,3661080⟩,
  ⟨3364081,3661037⟩,
  ⟨3364033,3660994⟩,
  ⟨3363985,3660951⟩,
  ⟨3363937,3660908⟩
]

theorem screenA198400Block11904_11936 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11904 screenA198400Boundary11936 screenA198400Rows11904_11936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11904 screenA198400Rows11904_11936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11936_11968 : List CellEndpoint := [
  ⟨3363890,3660865⟩,
  ⟨3363842,3660822⟩,
  ⟨3363794,3660779⟩,
  ⟨3363746,3660736⟩,
  ⟨3363698,3660694⟩,
  ⟨3363650,3660651⟩,
  ⟨3363603,3660608⟩,
  ⟨3363555,3660565⟩,
  ⟨3363507,3660522⟩,
  ⟨3363459,3660479⟩,
  ⟨3363411,3660436⟩,
  ⟨3363364,3660393⟩,
  ⟨3363316,3660350⟩,
  ⟨3363268,3660307⟩,
  ⟨3363220,3660265⟩,
  ⟨3363172,3660222⟩,
  ⟨3363125,3660179⟩,
  ⟨3363077,3660136⟩,
  ⟨3363029,3660093⟩,
  ⟨3362981,3660050⟩,
  ⟨3362933,3660007⟩,
  ⟨3362886,3659964⟩,
  ⟨3362838,3659922⟩,
  ⟨3362790,3659879⟩,
  ⟨3362742,3659836⟩,
  ⟨3362695,3659793⟩,
  ⟨3362647,3659750⟩,
  ⟨3362599,3659707⟩,
  ⟨3362551,3659665⟩,
  ⟨3362504,3659622⟩,
  ⟨3362456,3659579⟩,
  ⟨3362408,3659536⟩
]

theorem screenA198400Block11936_11968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11936 screenA198400Boundary11968 screenA198400Rows11936_11968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11936 screenA198400Rows11936_11968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11968_12000 : List CellEndpoint := [
  ⟨3362360,3659493⟩,
  ⟨3362313,3659450⟩,
  ⟨3362265,3659408⟩,
  ⟨3362217,3659365⟩,
  ⟨3362170,3659322⟩,
  ⟨3362122,3659279⟩,
  ⟨3362074,3659236⟩,
  ⟨3362026,3659194⟩,
  ⟨3361979,3659151⟩,
  ⟨3361931,3659108⟩,
  ⟨3361883,3659065⟩,
  ⟨3361836,3659022⟩,
  ⟨3361788,3658980⟩,
  ⟨3361740,3658937⟩,
  ⟨3361693,3658894⟩,
  ⟨3361645,3658851⟩,
  ⟨3361597,3658808⟩,
  ⟨3361549,3658766⟩,
  ⟨3361502,3658723⟩,
  ⟨3361454,3658680⟩,
  ⟨3361406,3658637⟩,
  ⟨3361359,3658595⟩,
  ⟨3361311,3658552⟩,
  ⟨3361263,3658509⟩,
  ⟨3361216,3658466⟩,
  ⟨3361168,3658424⟩,
  ⟨3361120,3658381⟩,
  ⟨3361073,3658338⟩,
  ⟨3361025,3658295⟩,
  ⟨3360977,3658253⟩,
  ⟨3360930,3658210⟩,
  ⟨3360882,3658167⟩
]

theorem screenA198400Block11968_12000 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11968 screenA198400Boundary12000 screenA198400Rows11968_12000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11968 screenA198400Rows11968_12000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12000_12032 : List CellEndpoint := [
  ⟨3360834,3658124⟩,
  ⟨3360787,3658082⟩,
  ⟨3360739,3658039⟩,
  ⟨3360691,3657996⟩,
  ⟨3360644,3657953⟩,
  ⟨3360596,3657911⟩,
  ⟨3360549,3657868⟩,
  ⟨3360501,3657825⟩,
  ⟨3360453,3657783⟩,
  ⟨3360406,3657740⟩,
  ⟨3360358,3657697⟩,
  ⟨3360310,3657655⟩,
  ⟨3360263,3657612⟩,
  ⟨3360215,3657569⟩,
  ⟨3360168,3657527⟩,
  ⟨3360120,3657484⟩,
  ⟨3360072,3657441⟩,
  ⟨3360025,3657398⟩,
  ⟨3359977,3657356⟩,
  ⟨3359930,3657313⟩,
  ⟨3359882,3657270⟩,
  ⟨3359834,3657228⟩,
  ⟨3359787,3657185⟩,
  ⟨3359739,3657142⟩,
  ⟨3359692,3657100⟩,
  ⟨3359644,3657057⟩,
  ⟨3359597,3657015⟩,
  ⟨3359549,3656972⟩,
  ⟨3359501,3656929⟩,
  ⟨3359454,3656887⟩,
  ⟨3359406,3656844⟩,
  ⟨3359359,3656801⟩
]

theorem screenA198400Block12000_12032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12000 screenA198400Boundary12032 screenA198400Rows12000_12032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12000 screenA198400Rows12000_12032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12032_12064 : List CellEndpoint := [
  ⟨3359311,3656759⟩,
  ⟨3359264,3656716⟩,
  ⟨3359216,3656673⟩,
  ⟨3359169,3656631⟩,
  ⟨3359121,3656588⟩,
  ⟨3359073,3656546⟩,
  ⟨3359026,3656503⟩,
  ⟨3358978,3656460⟩,
  ⟨3358931,3656418⟩,
  ⟨3358883,3656375⟩,
  ⟨3358836,3656333⟩,
  ⟨3358788,3656290⟩,
  ⟨3358741,3656247⟩,
  ⟨3358693,3656205⟩,
  ⟨3358646,3656162⟩,
  ⟨3358598,3656120⟩,
  ⟨3358551,3656077⟩,
  ⟨3358503,3656035⟩,
  ⟨3358456,3655992⟩,
  ⟨3358408,3655949⟩,
  ⟨3358361,3655907⟩,
  ⟨3358313,3655864⟩,
  ⟨3358266,3655822⟩,
  ⟨3358218,3655779⟩,
  ⟨3358171,3655737⟩,
  ⟨3358123,3655694⟩,
  ⟨3358076,3655651⟩,
  ⟨3358029,3655609⟩,
  ⟨3357981,3655566⟩,
  ⟨3357934,3655524⟩,
  ⟨3357886,3655481⟩,
  ⟨3357839,3655439⟩
]

theorem screenA198400Block12032_12064 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12032 screenA198400Boundary12064 screenA198400Rows12032_12064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12032 screenA198400Rows12032_12064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12064_12096 : List CellEndpoint := [
  ⟨3357791,3655396⟩,
  ⟨3357744,3655354⟩,
  ⟨3357696,3655311⟩,
  ⟨3357649,3655269⟩,
  ⟨3357602,3655226⟩,
  ⟨3357554,3655184⟩,
  ⟨3357507,3655141⟩,
  ⟨3357459,3655099⟩,
  ⟨3357412,3655056⟩,
  ⟨3357364,3655014⟩,
  ⟨3357317,3654971⟩,
  ⟨3357270,3654929⟩,
  ⟨3357222,3654886⟩,
  ⟨3357175,3654844⟩,
  ⟨3357127,3654801⟩,
  ⟨3357080,3654759⟩,
  ⟨3357033,3654716⟩,
  ⟨3356985,3654674⟩,
  ⟨3356938,3654631⟩,
  ⟨3356890,3654589⟩,
  ⟨3356843,3654546⟩,
  ⟨3356796,3654504⟩,
  ⟨3356748,3654461⟩,
  ⟨3356701,3654419⟩,
  ⟨3356653,3654376⟩,
  ⟨3356606,3654334⟩,
  ⟨3356559,3654292⟩,
  ⟨3356511,3654249⟩,
  ⟨3356464,3654207⟩,
  ⟨3356417,3654164⟩,
  ⟨3356369,3654122⟩,
  ⟨3356322,3654079⟩
]

theorem screenA198400Block12064_12096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12064 screenA198400Boundary12096 screenA198400Rows12064_12096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12064 screenA198400Rows12064_12096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12096_12128 : List CellEndpoint := [
  ⟨3356275,3654037⟩,
  ⟨3356227,3653995⟩,
  ⟨3356180,3653952⟩,
  ⟨3356133,3653910⟩,
  ⟨3356085,3653867⟩,
  ⟨3356038,3653825⟩,
  ⟨3355991,3653782⟩,
  ⟨3355943,3653740⟩,
  ⟨3355896,3653698⟩,
  ⟨3355849,3653655⟩,
  ⟨3355801,3653613⟩,
  ⟨3355754,3653570⟩,
  ⟨3355707,3653528⟩,
  ⟨3355659,3653486⟩,
  ⟨3355612,3653443⟩,
  ⟨3355565,3653401⟩,
  ⟨3355517,3653358⟩,
  ⟨3355470,3653316⟩,
  ⟨3355423,3653274⟩,
  ⟨3355375,3653231⟩,
  ⟨3355328,3653189⟩,
  ⟨3355281,3653147⟩,
  ⟨3355234,3653104⟩,
  ⟨3355186,3653062⟩,
  ⟨3355139,3653020⟩,
  ⟨3355092,3652977⟩,
  ⟨3355044,3652935⟩,
  ⟨3354997,3652892⟩,
  ⟨3354950,3652850⟩,
  ⟨3354903,3652808⟩,
  ⟨3354855,3652765⟩,
  ⟨3354808,3652723⟩
]

theorem screenA198400Block12096_12128 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12096 screenA198400Boundary12128 screenA198400Rows12096_12128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12096 screenA198400Rows12096_12128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12128_12160 : List CellEndpoint := [
  ⟨3354761,3652681⟩,
  ⟨3354714,3652638⟩,
  ⟨3354666,3652596⟩,
  ⟨3354619,3652554⟩,
  ⟨3354572,3652511⟩,
  ⟨3354525,3652469⟩,
  ⟨3354477,3652427⟩,
  ⟨3354430,3652385⟩,
  ⟨3354383,3652342⟩,
  ⟨3354336,3652300⟩,
  ⟨3354288,3652258⟩,
  ⟨3354241,3652215⟩,
  ⟨3354194,3652173⟩,
  ⟨3354147,3652131⟩,
  ⟨3354099,3652088⟩,
  ⟨3354052,3652046⟩,
  ⟨3354005,3652004⟩,
  ⟨3353958,3651962⟩,
  ⟨3353911,3651919⟩,
  ⟨3353863,3651877⟩,
  ⟨3353816,3651835⟩,
  ⟨3353769,3651792⟩,
  ⟨3353722,3651750⟩,
  ⟨3353675,3651708⟩,
  ⟨3353627,3651666⟩,
  ⟨3353580,3651623⟩,
  ⟨3353533,3651581⟩,
  ⟨3353486,3651539⟩,
  ⟨3353439,3651497⟩,
  ⟨3353392,3651454⟩,
  ⟨3353344,3651412⟩,
  ⟨3353297,3651370⟩
]

theorem screenA198400Block12128_12160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12128 screenA198400Boundary12160 screenA198400Rows12128_12160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12128 screenA198400Rows12128_12160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12160_12192 : List CellEndpoint := [
  ⟨3353250,3651328⟩,
  ⟨3353203,3651285⟩,
  ⟨3353156,3651243⟩,
  ⟨3353109,3651201⟩,
  ⟨3353061,3651159⟩,
  ⟨3353014,3651117⟩,
  ⟨3352967,3651074⟩,
  ⟨3352920,3651032⟩,
  ⟨3352873,3650990⟩,
  ⟨3352826,3650948⟩,
  ⟨3352779,3650906⟩,
  ⟨3352731,3650863⟩,
  ⟨3352684,3650821⟩,
  ⟨3352637,3650779⟩,
  ⟨3352590,3650737⟩,
  ⟨3352543,3650695⟩,
  ⟨3352496,3650652⟩,
  ⟨3352449,3650610⟩,
  ⟨3352402,3650568⟩,
  ⟨3352354,3650526⟩,
  ⟨3352307,3650484⟩,
  ⟨3352260,3650441⟩,
  ⟨3352213,3650399⟩,
  ⟨3352166,3650357⟩,
  ⟨3352119,3650315⟩,
  ⟨3352072,3650273⟩,
  ⟨3352025,3650231⟩,
  ⟨3351978,3650189⟩,
  ⟨3351931,3650146⟩,
  ⟨3351884,3650104⟩,
  ⟨3351837,3650062⟩,
  ⟨3351789,3650020⟩
]

theorem screenA198400Block12160_12192 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12160 screenA198400Boundary12192 screenA198400Rows12160_12192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12160 screenA198400Rows12160_12192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12192_12224 : List CellEndpoint := [
  ⟨3351742,3649978⟩,
  ⟨3351695,3649936⟩,
  ⟨3351648,3649894⟩,
  ⟨3351601,3649851⟩,
  ⟨3351554,3649809⟩,
  ⟨3351507,3649767⟩,
  ⟨3351460,3649725⟩,
  ⟨3351413,3649683⟩,
  ⟨3351366,3649641⟩,
  ⟨3351319,3649599⟩,
  ⟨3351272,3649557⟩,
  ⟨3351225,3649514⟩,
  ⟨3351178,3649472⟩,
  ⟨3351131,3649430⟩,
  ⟨3351084,3649388⟩,
  ⟨3351037,3649346⟩,
  ⟨3350990,3649304⟩,
  ⟨3350943,3649262⟩,
  ⟨3350896,3649220⟩,
  ⟨3350849,3649178⟩,
  ⟨3350802,3649136⟩,
  ⟨3350755,3649094⟩,
  ⟨3350708,3649052⟩,
  ⟨3350661,3649009⟩,
  ⟨3350614,3648967⟩,
  ⟨3350567,3648925⟩,
  ⟨3350520,3648883⟩,
  ⟨3350473,3648841⟩,
  ⟨3350426,3648799⟩,
  ⟨3350379,3648757⟩,
  ⟨3350332,3648715⟩,
  ⟨3350285,3648673⟩
]

theorem screenA198400Block12192_12224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12192 screenA198400Boundary12224 screenA198400Rows12192_12224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12192 screenA198400Rows12192_12224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12224_12256 : List CellEndpoint := [
  ⟨3350238,3648631⟩,
  ⟨3350191,3648589⟩,
  ⟨3350144,3648547⟩,
  ⟨3350097,3648505⟩,
  ⟨3350050,3648463⟩,
  ⟨3350003,3648421⟩,
  ⟨3349956,3648379⟩,
  ⟨3349909,3648337⟩,
  ⟨3349862,3648295⟩,
  ⟨3349815,3648253⟩,
  ⟨3349768,3648211⟩,
  ⟨3349721,3648169⟩,
  ⟨3349674,3648127⟩,
  ⟨3349627,3648085⟩,
  ⟨3349580,3648043⟩,
  ⟨3349533,3648001⟩,
  ⟨3349486,3647959⟩,
  ⟨3349440,3647917⟩,
  ⟨3349393,3647875⟩,
  ⟨3349346,3647833⟩,
  ⟨3349299,3647791⟩,
  ⟨3349252,3647749⟩,
  ⟨3349205,3647707⟩,
  ⟨3349158,3647665⟩,
  ⟨3349111,3647623⟩,
  ⟨3349064,3647581⟩,
  ⟨3349017,3647539⟩,
  ⟨3348970,3647497⟩,
  ⟨3348924,3647455⟩,
  ⟨3348877,3647413⟩,
  ⟨3348830,3647371⟩,
  ⟨3348783,3647329⟩
]

theorem screenA198400Block12224_12256 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12224 screenA198400Boundary12256 screenA198400Rows12224_12256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12224 screenA198400Rows12224_12256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12256_12288 : List CellEndpoint := [
  ⟨3348736,3647287⟩,
  ⟨3348689,3647245⟩,
  ⟨3348642,3647203⟩,
  ⟨3348595,3647161⟩,
  ⟨3348549,3647119⟩,
  ⟨3348502,3647078⟩,
  ⟨3348455,3647036⟩,
  ⟨3348408,3646994⟩,
  ⟨3348361,3646952⟩,
  ⟨3348314,3646910⟩,
  ⟨3348267,3646868⟩,
  ⟨3348221,3646826⟩,
  ⟨3348174,3646784⟩,
  ⟨3348127,3646742⟩,
  ⟨3348080,3646700⟩,
  ⟨3348033,3646658⟩,
  ⟨3347986,3646617⟩,
  ⟨3347940,3646575⟩,
  ⟨3347893,3646533⟩,
  ⟨3347846,3646491⟩,
  ⟨3347799,3646449⟩,
  ⟨3347752,3646407⟩,
  ⟨3347705,3646365⟩,
  ⟨3347659,3646323⟩,
  ⟨3347612,3646281⟩,
  ⟨3347565,3646240⟩,
  ⟨3347518,3646198⟩,
  ⟨3347471,3646156⟩,
  ⟨3347425,3646114⟩,
  ⟨3347378,3646072⟩,
  ⟨3347331,3646030⟩,
  ⟨3347284,3645988⟩
]

theorem screenA198400Block12256_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12256 screenA198400Boundary12288 screenA198400Rows12256_12288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12256 screenA198400Rows12256_12288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11776_11840 : List CellEndpoint := screenA198400Rows11776_11808++screenA198400Rows11808_11840
theorem screenA198400Block11776_11840 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11776 screenA198400Boundary11840 screenA198400Rows11776_11840 :=
  screenA198400Block11776_11808.append screenA198400Block11808_11840

def screenA198400Rows11840_11904 : List CellEndpoint := screenA198400Rows11840_11872++screenA198400Rows11872_11904
theorem screenA198400Block11840_11904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11840 screenA198400Boundary11904 screenA198400Rows11840_11904 :=
  screenA198400Block11840_11872.append screenA198400Block11872_11904

def screenA198400Rows11776_11904 : List CellEndpoint := screenA198400Rows11776_11840++screenA198400Rows11840_11904
theorem screenA198400Block11776_11904 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11776 screenA198400Boundary11904 screenA198400Rows11776_11904 :=
  screenA198400Block11776_11840.append screenA198400Block11840_11904

def screenA198400Rows11904_11968 : List CellEndpoint := screenA198400Rows11904_11936++screenA198400Rows11936_11968
theorem screenA198400Block11904_11968 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11904 screenA198400Boundary11968 screenA198400Rows11904_11968 :=
  screenA198400Block11904_11936.append screenA198400Block11936_11968

def screenA198400Rows11968_12032 : List CellEndpoint := screenA198400Rows11968_12000++screenA198400Rows12000_12032
theorem screenA198400Block11968_12032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11968 screenA198400Boundary12032 screenA198400Rows11968_12032 :=
  screenA198400Block11968_12000.append screenA198400Block12000_12032

def screenA198400Rows11904_12032 : List CellEndpoint := screenA198400Rows11904_11968++screenA198400Rows11968_12032
theorem screenA198400Block11904_12032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11904 screenA198400Boundary12032 screenA198400Rows11904_12032 :=
  screenA198400Block11904_11968.append screenA198400Block11968_12032

def screenA198400Rows11776_12032 : List CellEndpoint := screenA198400Rows11776_11904++screenA198400Rows11904_12032
theorem screenA198400Block11776_12032 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11776 screenA198400Boundary12032 screenA198400Rows11776_12032 :=
  screenA198400Block11776_11904.append screenA198400Block11904_12032

def screenA198400Rows12032_12096 : List CellEndpoint := screenA198400Rows12032_12064++screenA198400Rows12064_12096
theorem screenA198400Block12032_12096 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12032 screenA198400Boundary12096 screenA198400Rows12032_12096 :=
  screenA198400Block12032_12064.append screenA198400Block12064_12096

def screenA198400Rows12096_12160 : List CellEndpoint := screenA198400Rows12096_12128++screenA198400Rows12128_12160
theorem screenA198400Block12096_12160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12096 screenA198400Boundary12160 screenA198400Rows12096_12160 :=
  screenA198400Block12096_12128.append screenA198400Block12128_12160

def screenA198400Rows12032_12160 : List CellEndpoint := screenA198400Rows12032_12096++screenA198400Rows12096_12160
theorem screenA198400Block12032_12160 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12032 screenA198400Boundary12160 screenA198400Rows12032_12160 :=
  screenA198400Block12032_12096.append screenA198400Block12096_12160

def screenA198400Rows12160_12224 : List CellEndpoint := screenA198400Rows12160_12192++screenA198400Rows12192_12224
theorem screenA198400Block12160_12224 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12160 screenA198400Boundary12224 screenA198400Rows12160_12224 :=
  screenA198400Block12160_12192.append screenA198400Block12192_12224

def screenA198400Rows12224_12288 : List CellEndpoint := screenA198400Rows12224_12256++screenA198400Rows12256_12288
theorem screenA198400Block12224_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12224 screenA198400Boundary12288 screenA198400Rows12224_12288 :=
  screenA198400Block12224_12256.append screenA198400Block12256_12288

def screenA198400Rows12160_12288 : List CellEndpoint := screenA198400Rows12160_12224++screenA198400Rows12224_12288
theorem screenA198400Block12160_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12160 screenA198400Boundary12288 screenA198400Rows12160_12288 :=
  screenA198400Block12160_12224.append screenA198400Block12224_12288

def screenA198400Rows12032_12288 : List CellEndpoint := screenA198400Rows12032_12160++screenA198400Rows12160_12288
theorem screenA198400Block12032_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12032 screenA198400Boundary12288 screenA198400Rows12032_12288 :=
  screenA198400Block12032_12160.append screenA198400Block12160_12288

def screenA198400Rows11776_12288 : List CellEndpoint := screenA198400Rows11776_12032++screenA198400Rows12032_12288
theorem screenA198400Block11776_12288 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11776 screenA198400Boundary12288 screenA198400Rows11776_12288 :=
  screenA198400Block11776_12032.append screenA198400Block12032_12288

end V8.RealModel.ScreenGrid
