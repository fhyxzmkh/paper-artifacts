import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows12288_12320 : List CellEndpoint := [
  ⟨3347237,3645947⟩,
  ⟨3347191,3645905⟩,
  ⟨3347144,3645863⟩,
  ⟨3347097,3645821⟩,
  ⟨3347050,3645779⟩,
  ⟨3347003,3645737⟩,
  ⟨3346957,3645696⟩,
  ⟨3346910,3645654⟩,
  ⟨3346863,3645612⟩,
  ⟨3346816,3645570⟩,
  ⟨3346770,3645528⟩,
  ⟨3346723,3645486⟩,
  ⟨3346676,3645445⟩,
  ⟨3346629,3645403⟩,
  ⟨3346583,3645361⟩,
  ⟨3346536,3645319⟩,
  ⟨3346489,3645277⟩,
  ⟨3346442,3645236⟩,
  ⟨3346396,3645194⟩,
  ⟨3346349,3645152⟩,
  ⟨3346302,3645110⟩,
  ⟨3346255,3645068⟩,
  ⟨3346209,3645027⟩,
  ⟨3346162,3644985⟩,
  ⟨3346115,3644943⟩,
  ⟨3346069,3644901⟩,
  ⟨3346022,3644859⟩,
  ⟨3345975,3644818⟩,
  ⟨3345928,3644776⟩,
  ⟨3345882,3644734⟩,
  ⟨3345835,3644692⟩,
  ⟨3345788,3644651⟩
]

theorem screenA198400Block12288_12320 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary12320 screenA198400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12288 screenA198400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12320_12352 : List CellEndpoint := [
  ⟨3345742,3644609⟩,
  ⟨3345695,3644567⟩,
  ⟨3345648,3644525⟩,
  ⟨3345602,3644484⟩,
  ⟨3345555,3644442⟩,
  ⟨3345508,3644400⟩,
  ⟨3345462,3644358⟩,
  ⟨3345415,3644317⟩,
  ⟨3345368,3644275⟩,
  ⟨3345322,3644233⟩,
  ⟨3345275,3644192⟩,
  ⟨3345228,3644150⟩,
  ⟨3345182,3644108⟩,
  ⟨3345135,3644066⟩,
  ⟨3345088,3644025⟩,
  ⟨3345042,3643983⟩,
  ⟨3344995,3643941⟩,
  ⟨3344948,3643900⟩,
  ⟨3344902,3643858⟩,
  ⟨3344855,3643816⟩,
  ⟨3344808,3643774⟩,
  ⟨3344762,3643733⟩,
  ⟨3344715,3643691⟩,
  ⟨3344668,3643649⟩,
  ⟨3344622,3643608⟩,
  ⟨3344575,3643566⟩,
  ⟨3344529,3643524⟩,
  ⟨3344482,3643483⟩,
  ⟨3344435,3643441⟩,
  ⟨3344389,3643399⟩,
  ⟨3344342,3643358⟩,
  ⟨3344295,3643316⟩
]

theorem screenA198400Block12320_12352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12320 screenA198400Boundary12352 screenA198400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12320 screenA198400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12352_12384 : List CellEndpoint := [
  ⟨3344249,3643274⟩,
  ⟨3344202,3643233⟩,
  ⟨3344156,3643191⟩,
  ⟨3344109,3643149⟩,
  ⟨3344062,3643108⟩,
  ⟨3344016,3643066⟩,
  ⟨3343969,3643024⟩,
  ⟨3343923,3642983⟩,
  ⟨3343876,3642941⟩,
  ⟨3343830,3642900⟩,
  ⟨3343783,3642858⟩,
  ⟨3343736,3642816⟩,
  ⟨3343690,3642775⟩,
  ⟨3343643,3642733⟩,
  ⟨3343597,3642691⟩,
  ⟨3343550,3642650⟩,
  ⟨3343504,3642608⟩,
  ⟨3343457,3642567⟩,
  ⟨3343410,3642525⟩,
  ⟨3343364,3642483⟩,
  ⟨3343317,3642442⟩,
  ⟨3343271,3642400⟩,
  ⟨3343224,3642359⟩,
  ⟨3343178,3642317⟩,
  ⟨3343131,3642275⟩,
  ⟨3343085,3642234⟩,
  ⟨3343038,3642192⟩,
  ⟨3342992,3642151⟩,
  ⟨3342945,3642109⟩,
  ⟨3342899,3642067⟩,
  ⟨3342852,3642026⟩,
  ⟨3342806,3641984⟩
]

theorem screenA198400Block12352_12384 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12352 screenA198400Boundary12384 screenA198400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12352 screenA198400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12384_12416 : List CellEndpoint := [
  ⟨3342759,3641943⟩,
  ⟨3342713,3641901⟩,
  ⟨3342666,3641860⟩,
  ⟨3342620,3641818⟩,
  ⟨3342573,3641777⟩,
  ⟨3342527,3641735⟩,
  ⟨3342480,3641693⟩,
  ⟨3342434,3641652⟩,
  ⟨3342387,3641610⟩,
  ⟨3342341,3641569⟩,
  ⟨3342294,3641527⟩,
  ⟨3342248,3641486⟩,
  ⟨3342201,3641444⟩,
  ⟨3342155,3641403⟩,
  ⟨3342108,3641361⟩,
  ⟨3342062,3641320⟩,
  ⟨3342015,3641278⟩,
  ⟨3341969,3641237⟩,
  ⟨3341922,3641195⟩,
  ⟨3341876,3641154⟩,
  ⟨3341829,3641112⟩,
  ⟨3341783,3641071⟩,
  ⟨3341737,3641029⟩,
  ⟨3341690,3640988⟩,
  ⟨3341644,3640946⟩,
  ⟨3341597,3640905⟩,
  ⟨3341551,3640863⟩,
  ⟨3341504,3640822⟩,
  ⟨3341458,3640780⟩,
  ⟨3341411,3640739⟩,
  ⟨3341365,3640697⟩,
  ⟨3341319,3640656⟩
]

theorem screenA198400Block12384_12416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12384 screenA198400Boundary12416 screenA198400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12384 screenA198400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12416_12448 : List CellEndpoint := [
  ⟨3341272,3640614⟩,
  ⟨3341226,3640573⟩,
  ⟨3341179,3640531⟩,
  ⟨3341133,3640490⟩,
  ⟨3341087,3640448⟩,
  ⟨3341040,3640407⟩,
  ⟨3340994,3640365⟩,
  ⟨3340947,3640324⟩,
  ⟨3340901,3640282⟩,
  ⟨3340855,3640241⟩,
  ⟨3340808,3640200⟩,
  ⟨3340762,3640158⟩,
  ⟨3340715,3640117⟩,
  ⟨3340669,3640075⟩,
  ⟨3340623,3640034⟩,
  ⟨3340576,3639992⟩,
  ⟨3340530,3639951⟩,
  ⟨3340483,3639910⟩,
  ⟨3340437,3639868⟩,
  ⟨3340391,3639827⟩,
  ⟨3340344,3639785⟩,
  ⟨3340298,3639744⟩,
  ⟨3340252,3639703⟩,
  ⟨3340205,3639661⟩,
  ⟨3340159,3639620⟩,
  ⟨3340113,3639578⟩,
  ⟨3340066,3639537⟩,
  ⟨3340020,3639496⟩,
  ⟨3339973,3639454⟩,
  ⟨3339927,3639413⟩,
  ⟨3339881,3639371⟩,
  ⟨3339834,3639330⟩
]

theorem screenA198400Block12416_12448 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12416 screenA198400Boundary12448 screenA198400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12416 screenA198400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12448_12480 : List CellEndpoint := [
  ⟨3339788,3639289⟩,
  ⟨3339742,3639247⟩,
  ⟨3339695,3639206⟩,
  ⟨3339649,3639164⟩,
  ⟨3339603,3639123⟩,
  ⟨3339557,3639082⟩,
  ⟨3339510,3639040⟩,
  ⟨3339464,3638999⟩,
  ⟨3339418,3638958⟩,
  ⟨3339371,3638916⟩,
  ⟨3339325,3638875⟩,
  ⟨3339279,3638834⟩,
  ⟨3339232,3638792⟩,
  ⟨3339186,3638751⟩,
  ⟨3339140,3638710⟩,
  ⟨3339094,3638668⟩,
  ⟨3339047,3638627⟩,
  ⟨3339001,3638586⟩,
  ⟨3338955,3638544⟩,
  ⟨3338908,3638503⟩,
  ⟨3338862,3638462⟩,
  ⟨3338816,3638420⟩,
  ⟨3338770,3638379⟩,
  ⟨3338723,3638338⟩,
  ⟨3338677,3638296⟩,
  ⟨3338631,3638255⟩,
  ⟨3338584,3638214⟩,
  ⟨3338538,3638172⟩,
  ⟨3338492,3638131⟩,
  ⟨3338446,3638090⟩,
  ⟨3338399,3638049⟩,
  ⟨3338353,3638007⟩
]

theorem screenA198400Block12448_12480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12448 screenA198400Boundary12480 screenA198400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12448 screenA198400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12480_12512 : List CellEndpoint := [
  ⟨3338307,3637966⟩,
  ⟨3338261,3637925⟩,
  ⟨3338215,3637883⟩,
  ⟨3338168,3637842⟩,
  ⟨3338122,3637801⟩,
  ⟨3338076,3637760⟩,
  ⟨3338030,3637718⟩,
  ⟨3337983,3637677⟩,
  ⟨3337937,3637636⟩,
  ⟨3337891,3637595⟩,
  ⟨3337845,3637553⟩,
  ⟨3337799,3637512⟩,
  ⟨3337752,3637471⟩,
  ⟨3337706,3637430⟩,
  ⟨3337660,3637388⟩,
  ⟨3337614,3637347⟩,
  ⟨3337568,3637306⟩,
  ⟨3337521,3637265⟩,
  ⟨3337475,3637223⟩,
  ⟨3337429,3637182⟩,
  ⟨3337383,3637141⟩,
  ⟨3337337,3637100⟩,
  ⟨3337290,3637058⟩,
  ⟨3337244,3637017⟩,
  ⟨3337198,3636976⟩,
  ⟨3337152,3636935⟩,
  ⟨3337106,3636894⟩,
  ⟨3337060,3636852⟩,
  ⟨3337013,3636811⟩,
  ⟨3336967,3636770⟩,
  ⟨3336921,3636729⟩,
  ⟨3336875,3636688⟩
]

theorem screenA198400Block12480_12512 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12480 screenA198400Boundary12512 screenA198400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12480 screenA198400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12512_12544 : List CellEndpoint := [
  ⟨3336829,3636646⟩,
  ⟨3336783,3636605⟩,
  ⟨3336737,3636564⟩,
  ⟨3336690,3636523⟩,
  ⟨3336644,3636482⟩,
  ⟨3336598,3636440⟩,
  ⟨3336552,3636399⟩,
  ⟨3336506,3636358⟩,
  ⟨3336460,3636317⟩,
  ⟨3336414,3636276⟩,
  ⟨3336367,3636235⟩,
  ⟨3336321,3636193⟩,
  ⟨3336275,3636152⟩,
  ⟨3336229,3636111⟩,
  ⟨3336183,3636070⟩,
  ⟨3336137,3636029⟩,
  ⟨3336091,3635988⟩,
  ⟨3336045,3635946⟩,
  ⟨3335999,3635905⟩,
  ⟨3335953,3635864⟩,
  ⟨3335906,3635823⟩,
  ⟨3335860,3635782⟩,
  ⟨3335814,3635741⟩,
  ⟨3335768,3635700⟩,
  ⟨3335722,3635659⟩,
  ⟨3335676,3635617⟩,
  ⟨3335630,3635576⟩,
  ⟨3335584,3635535⟩,
  ⟨3335538,3635494⟩,
  ⟨3335492,3635453⟩,
  ⟨3335446,3635412⟩,
  ⟨3335400,3635371⟩
]

theorem screenA198400Block12512_12544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12512 screenA198400Boundary12544 screenA198400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12512 screenA198400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12544_12576 : List CellEndpoint := [
  ⟨3335354,3635330⟩,
  ⟨3335308,3635289⟩,
  ⟨3335261,3635247⟩,
  ⟨3335215,3635206⟩,
  ⟨3335169,3635165⟩,
  ⟨3335123,3635124⟩,
  ⟨3335077,3635083⟩,
  ⟨3335031,3635042⟩,
  ⟨3334985,3635001⟩,
  ⟨3334939,3634960⟩,
  ⟨3334893,3634919⟩,
  ⟨3334847,3634878⟩,
  ⟨3334801,3634837⟩,
  ⟨3334755,3634796⟩,
  ⟨3334709,3634755⟩,
  ⟨3334663,3634713⟩,
  ⟨3334617,3634672⟩,
  ⟨3334571,3634631⟩,
  ⟨3334525,3634590⟩,
  ⟨3334479,3634549⟩,
  ⟨3334433,3634508⟩,
  ⟨3334387,3634467⟩,
  ⟨3334341,3634426⟩,
  ⟨3334295,3634385⟩,
  ⟨3334249,3634344⟩,
  ⟨3334203,3634303⟩,
  ⟨3334157,3634262⟩,
  ⟨3334111,3634221⟩,
  ⟨3334065,3634180⟩,
  ⟨3334019,3634139⟩,
  ⟨3333973,3634098⟩,
  ⟨3333927,3634057⟩
]

theorem screenA198400Block12544_12576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12544 screenA198400Boundary12576 screenA198400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12544 screenA198400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12576_12608 : List CellEndpoint := [
  ⟨3333881,3634016⟩,
  ⟨3333835,3633975⟩,
  ⟨3333789,3633934⟩,
  ⟨3333743,3633893⟩,
  ⟨3333697,3633852⟩,
  ⟨3333651,3633811⟩,
  ⟨3333605,3633770⟩,
  ⟨3333559,3633729⟩,
  ⟨3333513,3633688⟩,
  ⟨3333467,3633647⟩,
  ⟨3333421,3633606⟩,
  ⟨3333376,3633565⟩,
  ⟨3333330,3633524⟩,
  ⟨3333284,3633483⟩,
  ⟨3333238,3633442⟩,
  ⟨3333192,3633401⟩,
  ⟨3333146,3633360⟩,
  ⟨3333100,3633319⟩,
  ⟨3333054,3633278⟩,
  ⟨3333008,3633237⟩,
  ⟨3332962,3633196⟩,
  ⟨3332916,3633155⟩,
  ⟨3332870,3633114⟩,
  ⟨3332824,3633073⟩,
  ⟨3332778,3633033⟩,
  ⟨3332733,3632992⟩,
  ⟨3332687,3632951⟩,
  ⟨3332641,3632910⟩,
  ⟨3332595,3632869⟩,
  ⟨3332549,3632828⟩,
  ⟨3332503,3632787⟩,
  ⟨3332457,3632746⟩
]

theorem screenA198400Block12576_12608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12576 screenA198400Boundary12608 screenA198400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12576 screenA198400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12608_12640 : List CellEndpoint := [
  ⟨3332411,3632705⟩,
  ⟨3332365,3632664⟩,
  ⟨3332320,3632623⟩,
  ⟨3332274,3632582⟩,
  ⟨3332228,3632541⟩,
  ⟨3332182,3632501⟩,
  ⟨3332136,3632460⟩,
  ⟨3332090,3632419⟩,
  ⟨3332044,3632378⟩,
  ⟨3331998,3632337⟩,
  ⟨3331953,3632296⟩,
  ⟨3331907,3632255⟩,
  ⟨3331861,3632214⟩,
  ⟨3331815,3632173⟩,
  ⟨3331769,3632132⟩,
  ⟨3331723,3632092⟩,
  ⟨3331677,3632051⟩,
  ⟨3331632,3632010⟩,
  ⟨3331586,3631969⟩,
  ⟨3331540,3631928⟩,
  ⟨3331494,3631887⟩,
  ⟨3331448,3631846⟩,
  ⟨3331403,3631806⟩,
  ⟨3331357,3631765⟩,
  ⟨3331311,3631724⟩,
  ⟨3331265,3631683⟩,
  ⟨3331219,3631642⟩,
  ⟨3331173,3631601⟩,
  ⟨3331128,3631560⟩,
  ⟨3331082,3631520⟩,
  ⟨3331036,3631479⟩,
  ⟨3330990,3631438⟩
]

theorem screenA198400Block12608_12640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12608 screenA198400Boundary12640 screenA198400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12608 screenA198400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12640_12672 : List CellEndpoint := [
  ⟨3330944,3631397⟩,
  ⟨3330899,3631356⟩,
  ⟨3330853,3631315⟩,
  ⟨3330807,3631275⟩,
  ⟨3330761,3631234⟩,
  ⟨3330716,3631193⟩,
  ⟨3330670,3631152⟩,
  ⟨3330624,3631111⟩,
  ⟨3330578,3631071⟩,
  ⟨3330532,3631030⟩,
  ⟨3330487,3630989⟩,
  ⟨3330441,3630948⟩,
  ⟨3330395,3630907⟩,
  ⟨3330349,3630867⟩,
  ⟨3330304,3630826⟩,
  ⟨3330258,3630785⟩,
  ⟨3330212,3630744⟩,
  ⟨3330166,3630703⟩,
  ⟨3330121,3630663⟩,
  ⟨3330075,3630622⟩,
  ⟨3330029,3630581⟩,
  ⟨3329983,3630540⟩,
  ⟨3329938,3630500⟩,
  ⟨3329892,3630459⟩,
  ⟨3329846,3630418⟩,
  ⟨3329800,3630377⟩,
  ⟨3329755,3630337⟩,
  ⟨3329709,3630296⟩,
  ⟨3329663,3630255⟩,
  ⟨3329618,3630214⟩,
  ⟨3329572,3630174⟩,
  ⟨3329526,3630133⟩
]

theorem screenA198400Block12640_12672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12640 screenA198400Boundary12672 screenA198400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12640 screenA198400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12672_12704 : List CellEndpoint := [
  ⟨3329480,3630092⟩,
  ⟨3329435,3630051⟩,
  ⟨3329389,3630011⟩,
  ⟨3329343,3629970⟩,
  ⟨3329298,3629929⟩,
  ⟨3329252,3629888⟩,
  ⟨3329206,3629848⟩,
  ⟨3329161,3629807⟩,
  ⟨3329115,3629766⟩,
  ⟨3329069,3629726⟩,
  ⟨3329024,3629685⟩,
  ⟨3328978,3629644⟩,
  ⟨3328932,3629603⟩,
  ⟨3328887,3629563⟩,
  ⟨3328841,3629522⟩,
  ⟨3328795,3629481⟩,
  ⟨3328750,3629441⟩,
  ⟨3328704,3629400⟩,
  ⟨3328658,3629359⟩,
  ⟨3328613,3629319⟩,
  ⟨3328567,3629278⟩,
  ⟨3328521,3629237⟩,
  ⟨3328476,3629197⟩,
  ⟨3328430,3629156⟩,
  ⟨3328384,3629115⟩,
  ⟨3328339,3629075⟩,
  ⟨3328293,3629034⟩,
  ⟨3328248,3628993⟩,
  ⟨3328202,3628953⟩,
  ⟨3328156,3628912⟩,
  ⟨3328111,3628871⟩,
  ⟨3328065,3628831⟩
]

theorem screenA198400Block12672_12704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12672 screenA198400Boundary12704 screenA198400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12672 screenA198400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12704_12736 : List CellEndpoint := [
  ⟨3328019,3628790⟩,
  ⟨3327974,3628749⟩,
  ⟨3327928,3628709⟩,
  ⟨3327883,3628668⟩,
  ⟨3327837,3628627⟩,
  ⟨3327791,3628587⟩,
  ⟨3327746,3628546⟩,
  ⟨3327700,3628505⟩,
  ⟨3327654,3628465⟩,
  ⟨3327609,3628424⟩,
  ⟨3327563,3628384⟩,
  ⟨3327518,3628343⟩,
  ⟨3327472,3628302⟩,
  ⟨3327426,3628262⟩,
  ⟨3327381,3628221⟩,
  ⟨3327335,3628181⟩,
  ⟨3327290,3628140⟩,
  ⟨3327244,3628099⟩,
  ⟨3327199,3628059⟩,
  ⟨3327153,3628018⟩,
  ⟨3327107,3627978⟩,
  ⟨3327062,3627937⟩,
  ⟨3327016,3627896⟩,
  ⟨3326971,3627856⟩,
  ⟨3326925,3627815⟩,
  ⟨3326880,3627775⟩,
  ⟨3326834,3627734⟩,
  ⟨3326789,3627693⟩,
  ⟨3326743,3627653⟩,
  ⟨3326697,3627612⟩,
  ⟨3326652,3627572⟩,
  ⟨3326606,3627531⟩
]

theorem screenA198400Block12704_12736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12704 screenA198400Boundary12736 screenA198400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12704 screenA198400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12736_12768 : List CellEndpoint := [
  ⟨3326561,3627491⟩,
  ⟨3326515,3627450⟩,
  ⟨3326470,3627410⟩,
  ⟨3326424,3627369⟩,
  ⟨3326379,3627328⟩,
  ⟨3326333,3627288⟩,
  ⟨3326288,3627247⟩,
  ⟨3326242,3627207⟩,
  ⟨3326197,3627166⟩,
  ⟨3326151,3627126⟩,
  ⟨3326106,3627085⟩,
  ⟨3326060,3627045⟩,
  ⟨3326015,3627004⟩,
  ⟨3325969,3626964⟩,
  ⟨3325924,3626923⟩,
  ⟨3325878,3626883⟩,
  ⟨3325833,3626842⟩,
  ⟨3325787,3626802⟩,
  ⟨3325742,3626761⟩,
  ⟨3325696,3626721⟩,
  ⟨3325651,3626680⟩,
  ⟨3325605,3626640⟩,
  ⟨3325560,3626599⟩,
  ⟨3325514,3626559⟩,
  ⟨3325469,3626518⟩,
  ⟨3325423,3626478⟩,
  ⟨3325378,3626437⟩,
  ⟨3325332,3626397⟩,
  ⟨3325287,3626356⟩,
  ⟨3325241,3626316⟩,
  ⟨3325196,3626275⟩,
  ⟨3325151,3626235⟩
]

theorem screenA198400Block12736_12768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12736 screenA198400Boundary12768 screenA198400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12736 screenA198400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12768_12800 : List CellEndpoint := [
  ⟨3325105,3626194⟩,
  ⟨3325060,3626154⟩,
  ⟨3325014,3626113⟩,
  ⟨3324969,3626073⟩,
  ⟨3324923,3626032⟩,
  ⟨3324878,3625992⟩,
  ⟨3324833,3625951⟩,
  ⟨3324787,3625911⟩,
  ⟨3324742,3625871⟩,
  ⟨3324696,3625830⟩,
  ⟨3324651,3625790⟩,
  ⟨3324605,3625749⟩,
  ⟨3324560,3625709⟩,
  ⟨3324515,3625668⟩,
  ⟨3324469,3625628⟩,
  ⟨3324424,3625587⟩,
  ⟨3324378,3625547⟩,
  ⟨3324333,3625507⟩,
  ⟨3324288,3625466⟩,
  ⟨3324242,3625426⟩,
  ⟨3324197,3625385⟩,
  ⟨3324151,3625345⟩,
  ⟨3324106,3625305⟩,
  ⟨3324061,3625264⟩,
  ⟨3324015,3625224⟩,
  ⟨3323970,3625183⟩,
  ⟨3323924,3625143⟩,
  ⟨3323879,3625102⟩,
  ⟨3323834,3625062⟩,
  ⟨3323788,3625022⟩,
  ⟨3323743,3624981⟩,
  ⟨3323698,3624941⟩
]

theorem screenA198400Block12768_12800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12768 screenA198400Boundary12800 screenA198400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 12768 screenA198400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows12288_12352 : List CellEndpoint := screenA198400Rows12288_12320++screenA198400Rows12320_12352
theorem screenA198400Block12288_12352 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary12352 screenA198400Rows12288_12352 :=
  screenA198400Block12288_12320.append screenA198400Block12320_12352

def screenA198400Rows12352_12416 : List CellEndpoint := screenA198400Rows12352_12384++screenA198400Rows12384_12416
theorem screenA198400Block12352_12416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12352 screenA198400Boundary12416 screenA198400Rows12352_12416 :=
  screenA198400Block12352_12384.append screenA198400Block12384_12416

def screenA198400Rows12288_12416 : List CellEndpoint := screenA198400Rows12288_12352++screenA198400Rows12352_12416
theorem screenA198400Block12288_12416 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary12416 screenA198400Rows12288_12416 :=
  screenA198400Block12288_12352.append screenA198400Block12352_12416

def screenA198400Rows12416_12480 : List CellEndpoint := screenA198400Rows12416_12448++screenA198400Rows12448_12480
theorem screenA198400Block12416_12480 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12416 screenA198400Boundary12480 screenA198400Rows12416_12480 :=
  screenA198400Block12416_12448.append screenA198400Block12448_12480

def screenA198400Rows12480_12544 : List CellEndpoint := screenA198400Rows12480_12512++screenA198400Rows12512_12544
theorem screenA198400Block12480_12544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12480 screenA198400Boundary12544 screenA198400Rows12480_12544 :=
  screenA198400Block12480_12512.append screenA198400Block12512_12544

def screenA198400Rows12416_12544 : List CellEndpoint := screenA198400Rows12416_12480++screenA198400Rows12480_12544
theorem screenA198400Block12416_12544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12416 screenA198400Boundary12544 screenA198400Rows12416_12544 :=
  screenA198400Block12416_12480.append screenA198400Block12480_12544

def screenA198400Rows12288_12544 : List CellEndpoint := screenA198400Rows12288_12416++screenA198400Rows12416_12544
theorem screenA198400Block12288_12544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary12544 screenA198400Rows12288_12544 :=
  screenA198400Block12288_12416.append screenA198400Block12416_12544

def screenA198400Rows12544_12608 : List CellEndpoint := screenA198400Rows12544_12576++screenA198400Rows12576_12608
theorem screenA198400Block12544_12608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12544 screenA198400Boundary12608 screenA198400Rows12544_12608 :=
  screenA198400Block12544_12576.append screenA198400Block12576_12608

def screenA198400Rows12608_12672 : List CellEndpoint := screenA198400Rows12608_12640++screenA198400Rows12640_12672
theorem screenA198400Block12608_12672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12608 screenA198400Boundary12672 screenA198400Rows12608_12672 :=
  screenA198400Block12608_12640.append screenA198400Block12640_12672

def screenA198400Rows12544_12672 : List CellEndpoint := screenA198400Rows12544_12608++screenA198400Rows12608_12672
theorem screenA198400Block12544_12672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12544 screenA198400Boundary12672 screenA198400Rows12544_12672 :=
  screenA198400Block12544_12608.append screenA198400Block12608_12672

def screenA198400Rows12672_12736 : List CellEndpoint := screenA198400Rows12672_12704++screenA198400Rows12704_12736
theorem screenA198400Block12672_12736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12672 screenA198400Boundary12736 screenA198400Rows12672_12736 :=
  screenA198400Block12672_12704.append screenA198400Block12704_12736

def screenA198400Rows12736_12800 : List CellEndpoint := screenA198400Rows12736_12768++screenA198400Rows12768_12800
theorem screenA198400Block12736_12800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12736 screenA198400Boundary12800 screenA198400Rows12736_12800 :=
  screenA198400Block12736_12768.append screenA198400Block12768_12800

def screenA198400Rows12672_12800 : List CellEndpoint := screenA198400Rows12672_12736++screenA198400Rows12736_12800
theorem screenA198400Block12672_12800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12672 screenA198400Boundary12800 screenA198400Rows12672_12800 :=
  screenA198400Block12672_12736.append screenA198400Block12736_12800

def screenA198400Rows12544_12800 : List CellEndpoint := screenA198400Rows12544_12672++screenA198400Rows12672_12800
theorem screenA198400Block12544_12800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12544 screenA198400Boundary12800 screenA198400Rows12544_12800 :=
  screenA198400Block12544_12672.append screenA198400Block12672_12800

def screenA198400Rows12288_12800 : List CellEndpoint := screenA198400Rows12288_12544++screenA198400Rows12544_12800
theorem screenA198400Block12288_12800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary12288 screenA198400Boundary12800 screenA198400Rows12288_12800 :=
  screenA198400Block12288_12544.append screenA198400Block12544_12800

end V8.RealModel.ScreenGrid
