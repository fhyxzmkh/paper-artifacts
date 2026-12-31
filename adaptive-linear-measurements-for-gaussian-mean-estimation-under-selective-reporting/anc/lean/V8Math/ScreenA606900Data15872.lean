import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows15872_15904 : List CellEndpoint := [
  ⟨3524844,3813827⟩,
  ⟨3524809,3813796⟩,
  ⟨3524774,3813765⟩,
  ⟨3524739,3813734⟩,
  ⟨3524704,3813703⟩,
  ⟨3524669,3813671⟩,
  ⟨3524634,3813640⟩,
  ⟨3524599,3813609⟩,
  ⟨3524564,3813578⟩,
  ⟨3524529,3813547⟩,
  ⟨3524494,3813516⟩,
  ⟨3524459,3813485⟩,
  ⟨3524424,3813454⟩,
  ⟨3524389,3813423⟩,
  ⟨3524355,3813391⟩,
  ⟨3524320,3813360⟩,
  ⟨3524285,3813329⟩,
  ⟨3524250,3813298⟩,
  ⟨3524215,3813267⟩,
  ⟨3524180,3813236⟩,
  ⟨3524145,3813205⟩,
  ⟨3524110,3813174⟩,
  ⟨3524075,3813143⟩,
  ⟨3524040,3813112⟩,
  ⟨3524005,3813081⟩,
  ⟨3523970,3813049⟩,
  ⟨3523935,3813018⟩,
  ⟨3523900,3812987⟩,
  ⟨3523865,3812956⟩,
  ⟨3523830,3812925⟩,
  ⟨3523795,3812894⟩,
  ⟨3523760,3812863⟩
]

theorem screenA606900Block15872_15904 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15872 screenA606900Boundary15904 screenA606900Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15872 screenA606900Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15904_15936 : List CellEndpoint := [
  ⟨3523725,3812832⟩,
  ⟨3523690,3812801⟩,
  ⟨3523655,3812770⟩,
  ⟨3523620,3812739⟩,
  ⟨3523586,3812708⟩,
  ⟨3523551,3812677⟩,
  ⟨3523516,3812646⟩,
  ⟨3523481,3812614⟩,
  ⟨3523446,3812583⟩,
  ⟨3523411,3812552⟩,
  ⟨3523376,3812521⟩,
  ⟨3523341,3812490⟩,
  ⟨3523306,3812459⟩,
  ⟨3523271,3812428⟩,
  ⟨3523236,3812397⟩,
  ⟨3523201,3812366⟩,
  ⟨3523166,3812335⟩,
  ⟨3523132,3812304⟩,
  ⟨3523097,3812273⟩,
  ⟨3523062,3812242⟩,
  ⟨3523027,3812211⟩,
  ⟨3522992,3812180⟩,
  ⟨3522957,3812149⟩,
  ⟨3522922,3812118⟩,
  ⟨3522887,3812087⟩,
  ⟨3522852,3812056⟩,
  ⟨3522817,3812025⟩,
  ⟨3522782,3811994⟩,
  ⟨3522748,3811963⟩,
  ⟨3522713,3811932⟩,
  ⟨3522678,3811901⟩,
  ⟨3522643,3811870⟩
]

theorem screenA606900Block15904_15936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15904 screenA606900Boundary15936 screenA606900Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15904 screenA606900Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15936_15968 : List CellEndpoint := [
  ⟨3522608,3811839⟩,
  ⟨3522573,3811808⟩,
  ⟨3522538,3811777⟩,
  ⟨3522503,3811746⟩,
  ⟨3522468,3811715⟩,
  ⟨3522434,3811684⟩,
  ⟨3522399,3811653⟩,
  ⟨3522364,3811621⟩,
  ⟨3522329,3811590⟩,
  ⟨3522294,3811559⟩,
  ⟨3522259,3811528⟩,
  ⟨3522224,3811498⟩,
  ⟨3522189,3811467⟩,
  ⟨3522155,3811436⟩,
  ⟨3522120,3811405⟩,
  ⟨3522085,3811374⟩,
  ⟨3522050,3811343⟩,
  ⟨3522015,3811312⟩,
  ⟨3521980,3811281⟩,
  ⟨3521945,3811250⟩,
  ⟨3521911,3811219⟩,
  ⟨3521876,3811188⟩,
  ⟨3521841,3811157⟩,
  ⟨3521806,3811126⟩,
  ⟨3521771,3811095⟩,
  ⟨3521736,3811064⟩,
  ⟨3521701,3811033⟩,
  ⟨3521667,3811002⟩,
  ⟨3521632,3810971⟩,
  ⟨3521597,3810940⟩,
  ⟨3521562,3810909⟩,
  ⟨3521527,3810878⟩
]

theorem screenA606900Block15936_15968 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15936 screenA606900Boundary15968 screenA606900Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15936 screenA606900Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15968_16000 : List CellEndpoint := [
  ⟨3521492,3810847⟩,
  ⟨3521458,3810816⟩,
  ⟨3521423,3810785⟩,
  ⟨3521388,3810754⟩,
  ⟨3521353,3810723⟩,
  ⟨3521318,3810692⟩,
  ⟨3521283,3810661⟩,
  ⟨3521249,3810630⟩,
  ⟨3521214,3810599⟩,
  ⟨3521179,3810568⟩,
  ⟨3521144,3810537⟩,
  ⟨3521109,3810507⟩,
  ⟨3521075,3810476⟩,
  ⟨3521040,3810445⟩,
  ⟨3521005,3810414⟩,
  ⟨3520970,3810383⟩,
  ⟨3520935,3810352⟩,
  ⟨3520900,3810321⟩,
  ⟨3520866,3810290⟩,
  ⟨3520831,3810259⟩,
  ⟨3520796,3810228⟩,
  ⟨3520761,3810197⟩,
  ⟨3520726,3810166⟩,
  ⟨3520692,3810135⟩,
  ⟨3520657,3810104⟩,
  ⟨3520622,3810074⟩,
  ⟨3520587,3810043⟩,
  ⟨3520552,3810012⟩,
  ⟨3520518,3809981⟩,
  ⟨3520483,3809950⟩,
  ⟨3520448,3809919⟩,
  ⟨3520413,3809888⟩
]

theorem screenA606900Block15968_16000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15968 screenA606900Boundary16000 screenA606900Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 15968 screenA606900Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16000_16032 : List CellEndpoint := [
  ⟨3520379,3809857⟩,
  ⟨3520344,3809826⟩,
  ⟨3520309,3809795⟩,
  ⟨3520274,3809764⟩,
  ⟨3520239,3809734⟩,
  ⟨3520205,3809703⟩,
  ⟨3520170,3809672⟩,
  ⟨3520135,3809641⟩,
  ⟨3520100,3809610⟩,
  ⟨3520066,3809579⟩,
  ⟨3520031,3809548⟩,
  ⟨3519996,3809517⟩,
  ⟨3519961,3809486⟩,
  ⟨3519927,3809456⟩,
  ⟨3519892,3809425⟩,
  ⟨3519857,3809394⟩,
  ⟨3519822,3809363⟩,
  ⟨3519788,3809332⟩,
  ⟨3519753,3809301⟩,
  ⟨3519718,3809270⟩,
  ⟨3519683,3809239⟩,
  ⟨3519649,3809209⟩,
  ⟨3519614,3809178⟩,
  ⟨3519579,3809147⟩,
  ⟨3519544,3809116⟩,
  ⟨3519510,3809085⟩,
  ⟨3519475,3809054⟩,
  ⟨3519440,3809023⟩,
  ⟨3519405,3808992⟩,
  ⟨3519371,3808962⟩,
  ⟨3519336,3808931⟩,
  ⟨3519301,3808900⟩
]

theorem screenA606900Block16000_16032 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16000 screenA606900Boundary16032 screenA606900Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16000 screenA606900Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16032_16064 : List CellEndpoint := [
  ⟨3519266,3808869⟩,
  ⟨3519232,3808838⟩,
  ⟨3519197,3808807⟩,
  ⟨3519162,3808777⟩,
  ⟨3519128,3808746⟩,
  ⟨3519093,3808715⟩,
  ⟨3519058,3808684⟩,
  ⟨3519023,3808653⟩,
  ⟨3518989,3808622⟩,
  ⟨3518954,3808591⟩,
  ⟨3518919,3808561⟩,
  ⟨3518885,3808530⟩,
  ⟨3518850,3808499⟩,
  ⟨3518815,3808468⟩,
  ⟨3518781,3808437⟩,
  ⟨3518746,3808406⟩,
  ⟨3518711,3808376⟩,
  ⟨3518676,3808345⟩,
  ⟨3518642,3808314⟩,
  ⟨3518607,3808283⟩,
  ⟨3518572,3808252⟩,
  ⟨3518538,3808222⟩,
  ⟨3518503,3808191⟩,
  ⟨3518468,3808160⟩,
  ⟨3518434,3808129⟩,
  ⟨3518399,3808098⟩,
  ⟨3518364,3808068⟩,
  ⟨3518330,3808037⟩,
  ⟨3518295,3808006⟩,
  ⟨3518260,3807975⟩,
  ⟨3518226,3807944⟩,
  ⟨3518191,3807914⟩
]

theorem screenA606900Block16032_16064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16032 screenA606900Boundary16064 screenA606900Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16032 screenA606900Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16064_16096 : List CellEndpoint := [
  ⟨3518156,3807883⟩,
  ⟨3518122,3807852⟩,
  ⟨3518087,3807821⟩,
  ⟨3518052,3807790⟩,
  ⟨3518017,3807760⟩,
  ⟨3517983,3807729⟩,
  ⟨3517948,3807698⟩,
  ⟨3517914,3807667⟩,
  ⟨3517879,3807636⟩,
  ⟨3517844,3807606⟩,
  ⟨3517810,3807575⟩,
  ⟨3517775,3807544⟩,
  ⟨3517740,3807513⟩,
  ⟨3517706,3807483⟩,
  ⟨3517671,3807452⟩,
  ⟨3517636,3807421⟩,
  ⟨3517602,3807390⟩,
  ⟨3517567,3807359⟩,
  ⟨3517532,3807329⟩,
  ⟨3517498,3807298⟩,
  ⟨3517463,3807267⟩,
  ⟨3517428,3807236⟩,
  ⟨3517394,3807206⟩,
  ⟨3517359,3807175⟩,
  ⟨3517325,3807144⟩,
  ⟨3517290,3807113⟩,
  ⟨3517255,3807083⟩,
  ⟨3517221,3807052⟩,
  ⟨3517186,3807021⟩,
  ⟨3517151,3806990⟩,
  ⟨3517117,3806960⟩,
  ⟨3517082,3806929⟩
]

theorem screenA606900Block16064_16096 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16064 screenA606900Boundary16096 screenA606900Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16064 screenA606900Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16096_16128 : List CellEndpoint := [
  ⟨3517047,3806898⟩,
  ⟨3517013,3806867⟩,
  ⟨3516978,3806837⟩,
  ⟨3516944,3806806⟩,
  ⟨3516909,3806775⟩,
  ⟨3516874,3806744⟩,
  ⟨3516840,3806714⟩,
  ⟨3516805,3806683⟩,
  ⟨3516771,3806652⟩,
  ⟨3516736,3806622⟩,
  ⟨3516701,3806591⟩,
  ⟨3516667,3806560⟩,
  ⟨3516632,3806529⟩,
  ⟨3516598,3806499⟩,
  ⟨3516563,3806468⟩,
  ⟨3516528,3806437⟩,
  ⟨3516494,3806406⟩,
  ⟨3516459,3806376⟩,
  ⟨3516425,3806345⟩,
  ⟨3516390,3806314⟩,
  ⟨3516355,3806284⟩,
  ⟨3516321,3806253⟩,
  ⟨3516286,3806222⟩,
  ⟨3516252,3806191⟩,
  ⟨3516217,3806161⟩,
  ⟨3516182,3806130⟩,
  ⟨3516148,3806099⟩,
  ⟨3516113,3806069⟩,
  ⟨3516079,3806038⟩,
  ⟨3516044,3806007⟩,
  ⟨3516010,3805977⟩,
  ⟨3515975,3805946⟩
]

theorem screenA606900Block16096_16128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16096 screenA606900Boundary16128 screenA606900Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16096 screenA606900Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16128_16160 : List CellEndpoint := [
  ⟨3515940,3805915⟩,
  ⟨3515906,3805885⟩,
  ⟨3515871,3805854⟩,
  ⟨3515837,3805823⟩,
  ⟨3515802,3805792⟩,
  ⟨3515768,3805762⟩,
  ⟨3515733,3805731⟩,
  ⟨3515699,3805700⟩,
  ⟨3515664,3805670⟩,
  ⟨3515629,3805639⟩,
  ⟨3515595,3805608⟩,
  ⟨3515560,3805578⟩,
  ⟨3515526,3805547⟩,
  ⟨3515491,3805516⟩,
  ⟨3515457,3805486⟩,
  ⟨3515422,3805455⟩,
  ⟨3515388,3805424⟩,
  ⟨3515353,3805394⟩,
  ⟨3515318,3805363⟩,
  ⟨3515284,3805332⟩,
  ⟨3515249,3805302⟩,
  ⟨3515215,3805271⟩,
  ⟨3515180,3805241⟩,
  ⟨3515146,3805210⟩,
  ⟨3515111,3805179⟩,
  ⟨3515077,3805149⟩,
  ⟨3515042,3805118⟩,
  ⟨3515008,3805087⟩,
  ⟨3514973,3805057⟩,
  ⟨3514939,3805026⟩,
  ⟨3514904,3804995⟩,
  ⟨3514870,3804965⟩
]

theorem screenA606900Block16128_16160 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16128 screenA606900Boundary16160 screenA606900Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16128 screenA606900Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16160_16192 : List CellEndpoint := [
  ⟨3514835,3804934⟩,
  ⟨3514801,3804903⟩,
  ⟨3514766,3804873⟩,
  ⟨3514732,3804842⟩,
  ⟨3514697,3804812⟩,
  ⟨3514663,3804781⟩,
  ⟨3514628,3804750⟩,
  ⟨3514594,3804720⟩,
  ⟨3514559,3804689⟩,
  ⟨3514525,3804658⟩,
  ⟨3514490,3804628⟩,
  ⟨3514456,3804597⟩,
  ⟨3514421,3804567⟩,
  ⟨3514387,3804536⟩,
  ⟨3514352,3804505⟩,
  ⟨3514318,3804475⟩,
  ⟨3514283,3804444⟩,
  ⟨3514249,3804414⟩,
  ⟨3514214,3804383⟩,
  ⟨3514180,3804352⟩,
  ⟨3514145,3804322⟩,
  ⟨3514111,3804291⟩,
  ⟨3514076,3804261⟩,
  ⟨3514042,3804230⟩,
  ⟨3514007,3804199⟩,
  ⟨3513973,3804169⟩,
  ⟨3513938,3804138⟩,
  ⟨3513904,3804108⟩,
  ⟨3513869,3804077⟩,
  ⟨3513835,3804046⟩,
  ⟨3513800,3804016⟩,
  ⟨3513766,3803985⟩
]

theorem screenA606900Block16160_16192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16160 screenA606900Boundary16192 screenA606900Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16160 screenA606900Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16192_16224 : List CellEndpoint := [
  ⟨3513732,3803955⟩,
  ⟨3513697,3803924⟩,
  ⟨3513663,3803893⟩,
  ⟨3513628,3803863⟩,
  ⟨3513594,3803832⟩,
  ⟨3513559,3803802⟩,
  ⟨3513525,3803771⟩,
  ⟨3513490,3803741⟩,
  ⟨3513456,3803710⟩,
  ⟨3513421,3803679⟩,
  ⟨3513387,3803649⟩,
  ⟨3513353,3803618⟩,
  ⟨3513318,3803588⟩,
  ⟨3513284,3803557⟩,
  ⟨3513249,3803527⟩,
  ⟨3513215,3803496⟩,
  ⟨3513180,3803466⟩,
  ⟨3513146,3803435⟩,
  ⟨3513112,3803404⟩,
  ⟨3513077,3803374⟩,
  ⟨3513043,3803343⟩,
  ⟨3513008,3803313⟩,
  ⟨3512974,3803282⟩,
  ⟨3512939,3803252⟩,
  ⟨3512905,3803221⟩,
  ⟨3512871,3803191⟩,
  ⟨3512836,3803160⟩,
  ⟨3512802,3803130⟩,
  ⟨3512767,3803099⟩,
  ⟨3512733,3803068⟩,
  ⟨3512699,3803038⟩,
  ⟨3512664,3803007⟩
]

theorem screenA606900Block16192_16224 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16192 screenA606900Boundary16224 screenA606900Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16192 screenA606900Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16224_16256 : List CellEndpoint := [
  ⟨3512630,3802977⟩,
  ⟨3512595,3802946⟩,
  ⟨3512561,3802916⟩,
  ⟨3512526,3802885⟩,
  ⟨3512492,3802855⟩,
  ⟨3512458,3802824⟩,
  ⟨3512423,3802794⟩,
  ⟨3512389,3802763⟩,
  ⟨3512355,3802733⟩,
  ⟨3512320,3802702⟩,
  ⟨3512286,3802672⟩,
  ⟨3512251,3802641⟩,
  ⟨3512217,3802611⟩,
  ⟨3512183,3802580⟩,
  ⟨3512148,3802550⟩,
  ⟨3512114,3802519⟩,
  ⟨3512079,3802489⟩,
  ⟨3512045,3802458⟩,
  ⟨3512011,3802428⟩,
  ⟨3511976,3802397⟩,
  ⟨3511942,3802367⟩,
  ⟨3511908,3802336⟩,
  ⟨3511873,3802306⟩,
  ⟨3511839,3802275⟩,
  ⟨3511804,3802245⟩,
  ⟨3511770,3802214⟩,
  ⟨3511736,3802184⟩,
  ⟨3511701,3802153⟩,
  ⟨3511667,3802123⟩,
  ⟨3511633,3802092⟩,
  ⟨3511598,3802062⟩,
  ⟨3511564,3802031⟩
]

theorem screenA606900Block16224_16256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16224 screenA606900Boundary16256 screenA606900Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16224 screenA606900Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16256_16288 : List CellEndpoint := [
  ⟨3511530,3802001⟩,
  ⟨3511495,3801970⟩,
  ⟨3511461,3801940⟩,
  ⟨3511427,3801909⟩,
  ⟨3511392,3801879⟩,
  ⟨3511358,3801849⟩,
  ⟨3511323,3801818⟩,
  ⟨3511289,3801788⟩,
  ⟨3511255,3801757⟩,
  ⟨3511220,3801727⟩,
  ⟨3511186,3801696⟩,
  ⟨3511152,3801666⟩,
  ⟨3511117,3801635⟩,
  ⟨3511083,3801605⟩,
  ⟨3511049,3801574⟩,
  ⟨3511014,3801544⟩,
  ⟨3510980,3801513⟩,
  ⟨3510946,3801483⟩,
  ⟨3510911,3801453⟩,
  ⟨3510877,3801422⟩,
  ⟨3510843,3801392⟩,
  ⟨3510808,3801361⟩,
  ⟨3510774,3801331⟩,
  ⟨3510740,3801300⟩,
  ⟨3510706,3801270⟩,
  ⟨3510671,3801240⟩,
  ⟨3510637,3801209⟩,
  ⟨3510603,3801179⟩,
  ⟨3510568,3801148⟩,
  ⟨3510534,3801118⟩,
  ⟨3510500,3801087⟩,
  ⟨3510465,3801057⟩
]

theorem screenA606900Block16256_16288 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16256 screenA606900Boundary16288 screenA606900Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16256 screenA606900Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16288_16320 : List CellEndpoint := [
  ⟨3510431,3801027⟩,
  ⟨3510397,3800996⟩,
  ⟨3510362,3800966⟩,
  ⟨3510328,3800935⟩,
  ⟨3510294,3800905⟩,
  ⟨3510259,3800874⟩,
  ⟨3510225,3800844⟩,
  ⟨3510191,3800814⟩,
  ⟨3510157,3800783⟩,
  ⟨3510122,3800753⟩,
  ⟨3510088,3800722⟩,
  ⟨3510054,3800692⟩,
  ⟨3510019,3800662⟩,
  ⟨3509985,3800631⟩,
  ⟨3509951,3800601⟩,
  ⟨3509917,3800570⟩,
  ⟨3509882,3800540⟩,
  ⟨3509848,3800510⟩,
  ⟨3509814,3800479⟩,
  ⟨3509779,3800449⟩,
  ⟨3509745,3800418⟩,
  ⟨3509711,3800388⟩,
  ⟨3509677,3800358⟩,
  ⟨3509642,3800327⟩,
  ⟨3509608,3800297⟩,
  ⟨3509574,3800267⟩,
  ⟨3509540,3800236⟩,
  ⟨3509505,3800206⟩,
  ⟨3509471,3800175⟩,
  ⟨3509437,3800145⟩,
  ⟨3509403,3800115⟩,
  ⟨3509368,3800084⟩
]

theorem screenA606900Block16288_16320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16288 screenA606900Boundary16320 screenA606900Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16288 screenA606900Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16320_16352 : List CellEndpoint := [
  ⟨3509334,3800054⟩,
  ⟨3509300,3800024⟩,
  ⟨3509265,3799993⟩,
  ⟨3509231,3799963⟩,
  ⟨3509197,3799932⟩,
  ⟨3509163,3799902⟩,
  ⟨3509129,3799872⟩,
  ⟨3509094,3799841⟩,
  ⟨3509060,3799811⟩,
  ⟨3509026,3799781⟩,
  ⟨3508992,3799750⟩,
  ⟨3508957,3799720⟩,
  ⟨3508923,3799690⟩,
  ⟨3508889,3799659⟩,
  ⟨3508855,3799629⟩,
  ⟨3508820,3799599⟩,
  ⟨3508786,3799568⟩,
  ⟨3508752,3799538⟩,
  ⟨3508718,3799508⟩,
  ⟨3508683,3799477⟩,
  ⟨3508649,3799447⟩,
  ⟨3508615,3799417⟩,
  ⟨3508581,3799386⟩,
  ⟨3508547,3799356⟩,
  ⟨3508512,3799326⟩,
  ⟨3508478,3799295⟩,
  ⟨3508444,3799265⟩,
  ⟨3508410,3799235⟩,
  ⟨3508376,3799204⟩,
  ⟨3508341,3799174⟩,
  ⟨3508307,3799144⟩,
  ⟨3508273,3799113⟩
]

theorem screenA606900Block16320_16352 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16320 screenA606900Boundary16352 screenA606900Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16320 screenA606900Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows16352_16384 : List CellEndpoint := [
  ⟨3508239,3799083⟩,
  ⟨3508205,3799053⟩,
  ⟨3508170,3799022⟩,
  ⟨3508136,3798992⟩,
  ⟨3508102,3798962⟩,
  ⟨3508068,3798931⟩,
  ⟨3508034,3798901⟩,
  ⟨3507999,3798871⟩,
  ⟨3507965,3798840⟩,
  ⟨3507931,3798810⟩,
  ⟨3507897,3798780⟩,
  ⟨3507863,3798750⟩,
  ⟨3507828,3798719⟩,
  ⟨3507794,3798689⟩,
  ⟨3507760,3798659⟩,
  ⟨3507726,3798628⟩,
  ⟨3507692,3798598⟩,
  ⟨3507658,3798568⟩,
  ⟨3507623,3798538⟩,
  ⟨3507589,3798507⟩,
  ⟨3507555,3798477⟩,
  ⟨3507521,3798447⟩,
  ⟨3507487,3798416⟩,
  ⟨3507453,3798386⟩,
  ⟨3507418,3798356⟩,
  ⟨3507384,3798326⟩,
  ⟨3507350,3798295⟩,
  ⟨3507316,3798265⟩,
  ⟨3507282,3798235⟩,
  ⟨3507248,3798204⟩,
  ⟨3507214,3798174⟩,
  ⟨3507179,3798144⟩
]

theorem screenA606900Block16352_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16352 screenA606900Boundary16384 screenA606900Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 16352 screenA606900Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows15872_15936 : List CellEndpoint := screenA606900Rows15872_15904++screenA606900Rows15904_15936
theorem screenA606900Block15872_15936 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15872 screenA606900Boundary15936 screenA606900Rows15872_15936 :=
  screenA606900Block15872_15904.append screenA606900Block15904_15936

def screenA606900Rows15936_16000 : List CellEndpoint := screenA606900Rows15936_15968++screenA606900Rows15968_16000
theorem screenA606900Block15936_16000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15936 screenA606900Boundary16000 screenA606900Rows15936_16000 :=
  screenA606900Block15936_15968.append screenA606900Block15968_16000

def screenA606900Rows15872_16000 : List CellEndpoint := screenA606900Rows15872_15936++screenA606900Rows15936_16000
theorem screenA606900Block15872_16000 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15872 screenA606900Boundary16000 screenA606900Rows15872_16000 :=
  screenA606900Block15872_15936.append screenA606900Block15936_16000

def screenA606900Rows16000_16064 : List CellEndpoint := screenA606900Rows16000_16032++screenA606900Rows16032_16064
theorem screenA606900Block16000_16064 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16000 screenA606900Boundary16064 screenA606900Rows16000_16064 :=
  screenA606900Block16000_16032.append screenA606900Block16032_16064

def screenA606900Rows16064_16128 : List CellEndpoint := screenA606900Rows16064_16096++screenA606900Rows16096_16128
theorem screenA606900Block16064_16128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16064 screenA606900Boundary16128 screenA606900Rows16064_16128 :=
  screenA606900Block16064_16096.append screenA606900Block16096_16128

def screenA606900Rows16000_16128 : List CellEndpoint := screenA606900Rows16000_16064++screenA606900Rows16064_16128
theorem screenA606900Block16000_16128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16000 screenA606900Boundary16128 screenA606900Rows16000_16128 :=
  screenA606900Block16000_16064.append screenA606900Block16064_16128

def screenA606900Rows15872_16128 : List CellEndpoint := screenA606900Rows15872_16000++screenA606900Rows16000_16128
theorem screenA606900Block15872_16128 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15872 screenA606900Boundary16128 screenA606900Rows15872_16128 :=
  screenA606900Block15872_16000.append screenA606900Block16000_16128

def screenA606900Rows16128_16192 : List CellEndpoint := screenA606900Rows16128_16160++screenA606900Rows16160_16192
theorem screenA606900Block16128_16192 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16128 screenA606900Boundary16192 screenA606900Rows16128_16192 :=
  screenA606900Block16128_16160.append screenA606900Block16160_16192

def screenA606900Rows16192_16256 : List CellEndpoint := screenA606900Rows16192_16224++screenA606900Rows16224_16256
theorem screenA606900Block16192_16256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16192 screenA606900Boundary16256 screenA606900Rows16192_16256 :=
  screenA606900Block16192_16224.append screenA606900Block16224_16256

def screenA606900Rows16128_16256 : List CellEndpoint := screenA606900Rows16128_16192++screenA606900Rows16192_16256
theorem screenA606900Block16128_16256 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16128 screenA606900Boundary16256 screenA606900Rows16128_16256 :=
  screenA606900Block16128_16192.append screenA606900Block16192_16256

def screenA606900Rows16256_16320 : List CellEndpoint := screenA606900Rows16256_16288++screenA606900Rows16288_16320
theorem screenA606900Block16256_16320 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16256 screenA606900Boundary16320 screenA606900Rows16256_16320 :=
  screenA606900Block16256_16288.append screenA606900Block16288_16320

def screenA606900Rows16320_16384 : List CellEndpoint := screenA606900Rows16320_16352++screenA606900Rows16352_16384
theorem screenA606900Block16320_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16320 screenA606900Boundary16384 screenA606900Rows16320_16384 :=
  screenA606900Block16320_16352.append screenA606900Block16352_16384

def screenA606900Rows16256_16384 : List CellEndpoint := screenA606900Rows16256_16320++screenA606900Rows16320_16384
theorem screenA606900Block16256_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16256 screenA606900Boundary16384 screenA606900Rows16256_16384 :=
  screenA606900Block16256_16320.append screenA606900Block16320_16384

def screenA606900Rows16128_16384 : List CellEndpoint := screenA606900Rows16128_16256++screenA606900Rows16256_16384
theorem screenA606900Block16128_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary16128 screenA606900Boundary16384 screenA606900Rows16128_16384 :=
  screenA606900Block16128_16256.append screenA606900Block16256_16384

def screenA606900Rows15872_16384 : List CellEndpoint := screenA606900Rows15872_16128++screenA606900Rows16128_16384
theorem screenA606900Block15872_16384 : GridCertificateBlock screenA606900Parameters screenA606900Boundary15872 screenA606900Boundary16384 screenA606900Rows15872_16384 :=
  screenA606900Block15872_16128.append screenA606900Block16128_16384

end V8.RealModel.ScreenGrid
