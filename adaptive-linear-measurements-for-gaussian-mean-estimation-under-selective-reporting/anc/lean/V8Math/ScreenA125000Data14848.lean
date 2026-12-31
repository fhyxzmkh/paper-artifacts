import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows14848_14880 : List CellEndpoint := [
  ⟨3091540,3417014⟩,
  ⟨3091497,3416977⟩,
  ⟨3091454,3416940⟩,
  ⟨3091412,3416904⟩,
  ⟨3091369,3416867⟩,
  ⟨3091327,3416830⟩,
  ⟨3091284,3416794⟩,
  ⟨3091242,3416757⟩,
  ⟨3091199,3416720⟩,
  ⟨3091157,3416684⟩,
  ⟨3091114,3416647⟩,
  ⟨3091071,3416610⟩,
  ⟨3091029,3416574⟩,
  ⟨3090986,3416537⟩,
  ⟨3090944,3416501⟩,
  ⟨3090901,3416464⟩,
  ⟨3090859,3416427⟩,
  ⟨3090816,3416391⟩,
  ⟨3090774,3416354⟩,
  ⟨3090731,3416317⟩,
  ⟨3090688,3416281⟩,
  ⟨3090646,3416244⟩,
  ⟨3090603,3416207⟩,
  ⟨3090561,3416171⟩,
  ⟨3090518,3416134⟩,
  ⟨3090476,3416098⟩,
  ⟨3090433,3416061⟩,
  ⟨3090391,3416024⟩,
  ⟨3090348,3415988⟩,
  ⟨3090306,3415951⟩,
  ⟨3090263,3415915⟩,
  ⟨3090221,3415878⟩
]

theorem screenA125000Block14848_14880 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14848 screenA125000Boundary14880 screenA125000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14848 screenA125000Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14880_14912 : List CellEndpoint := [
  ⟨3090178,3415841⟩,
  ⟨3090136,3415805⟩,
  ⟨3090093,3415768⟩,
  ⟨3090051,3415732⟩,
  ⟨3090008,3415695⟩,
  ⟨3089966,3415658⟩,
  ⟨3089923,3415622⟩,
  ⟨3089881,3415585⟩,
  ⟨3089838,3415549⟩,
  ⟨3089796,3415512⟩,
  ⟨3089753,3415475⟩,
  ⟨3089711,3415439⟩,
  ⟨3089668,3415402⟩,
  ⟨3089626,3415366⟩,
  ⟨3089583,3415329⟩,
  ⟨3089541,3415293⟩,
  ⟨3089498,3415256⟩,
  ⟨3089456,3415219⟩,
  ⟨3089413,3415183⟩,
  ⟨3089371,3415146⟩,
  ⟨3089328,3415110⟩,
  ⟨3089286,3415073⟩,
  ⟨3089243,3415037⟩,
  ⟨3089201,3415000⟩,
  ⟨3089158,3414963⟩,
  ⟨3089116,3414927⟩,
  ⟨3089073,3414890⟩,
  ⟨3089031,3414854⟩,
  ⟨3088989,3414817⟩,
  ⟨3088946,3414781⟩,
  ⟨3088904,3414744⟩,
  ⟨3088861,3414708⟩
]

theorem screenA125000Block14880_14912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14880 screenA125000Boundary14912 screenA125000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14880 screenA125000Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14912_14944 : List CellEndpoint := [
  ⟨3088819,3414671⟩,
  ⟨3088776,3414635⟩,
  ⟨3088734,3414598⟩,
  ⟨3088691,3414562⟩,
  ⟨3088649,3414525⟩,
  ⟨3088607,3414488⟩,
  ⟨3088564,3414452⟩,
  ⟨3088522,3414415⟩,
  ⟨3088479,3414379⟩,
  ⟨3088437,3414342⟩,
  ⟨3088394,3414306⟩,
  ⟨3088352,3414269⟩,
  ⟨3088310,3414233⟩,
  ⟨3088267,3414196⟩,
  ⟨3088225,3414160⟩,
  ⟨3088182,3414123⟩,
  ⟨3088140,3414087⟩,
  ⟨3088097,3414050⟩,
  ⟨3088055,3414014⟩,
  ⟨3088013,3413977⟩,
  ⟨3087970,3413941⟩,
  ⟨3087928,3413904⟩,
  ⟨3087885,3413868⟩,
  ⟨3087843,3413831⟩,
  ⟨3087801,3413795⟩,
  ⟨3087758,3413758⟩,
  ⟨3087716,3413722⟩,
  ⟨3087673,3413685⟩,
  ⟨3087631,3413649⟩,
  ⟨3087589,3413612⟩,
  ⟨3087546,3413576⟩,
  ⟨3087504,3413540⟩
]

theorem screenA125000Block14912_14944 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14912 screenA125000Boundary14944 screenA125000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14912 screenA125000Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14944_14976 : List CellEndpoint := [
  ⟨3087461,3413503⟩,
  ⟨3087419,3413467⟩,
  ⟨3087377,3413430⟩,
  ⟨3087334,3413394⟩,
  ⟨3087292,3413357⟩,
  ⟨3087250,3413321⟩,
  ⟨3087207,3413284⟩,
  ⟨3087165,3413248⟩,
  ⟨3087122,3413211⟩,
  ⟨3087080,3413175⟩,
  ⟨3087038,3413138⟩,
  ⟨3086995,3413102⟩,
  ⟨3086953,3413066⟩,
  ⟨3086911,3413029⟩,
  ⟨3086868,3412993⟩,
  ⟨3086826,3412956⟩,
  ⟨3086784,3412920⟩,
  ⟨3086741,3412883⟩,
  ⟨3086699,3412847⟩,
  ⟨3086656,3412811⟩,
  ⟨3086614,3412774⟩,
  ⟨3086572,3412738⟩,
  ⟨3086529,3412701⟩,
  ⟨3086487,3412665⟩,
  ⟨3086445,3412628⟩,
  ⟨3086402,3412592⟩,
  ⟨3086360,3412556⟩,
  ⟨3086318,3412519⟩,
  ⟨3086275,3412483⟩,
  ⟨3086233,3412446⟩,
  ⟨3086191,3412410⟩,
  ⟨3086148,3412374⟩
]

theorem screenA125000Block14944_14976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14944 screenA125000Boundary14976 screenA125000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14944 screenA125000Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14976_15008 : List CellEndpoint := [
  ⟨3086106,3412337⟩,
  ⟨3086064,3412301⟩,
  ⟨3086021,3412264⟩,
  ⟨3085979,3412228⟩,
  ⟨3085937,3412192⟩,
  ⟨3085895,3412155⟩,
  ⟨3085852,3412119⟩,
  ⟨3085810,3412082⟩,
  ⟨3085768,3412046⟩,
  ⟨3085725,3412010⟩,
  ⟨3085683,3411973⟩,
  ⟨3085641,3411937⟩,
  ⟨3085598,3411901⟩,
  ⟨3085556,3411864⟩,
  ⟨3085514,3411828⟩,
  ⟨3085472,3411791⟩,
  ⟨3085429,3411755⟩,
  ⟨3085387,3411719⟩,
  ⟨3085345,3411682⟩,
  ⟨3085302,3411646⟩,
  ⟨3085260,3411610⟩,
  ⟨3085218,3411573⟩,
  ⟨3085175,3411537⟩,
  ⟨3085133,3411501⟩,
  ⟨3085091,3411464⟩,
  ⟨3085049,3411428⟩,
  ⟨3085006,3411391⟩,
  ⟨3084964,3411355⟩,
  ⟨3084922,3411319⟩,
  ⟨3084880,3411282⟩,
  ⟨3084837,3411246⟩,
  ⟨3084795,3411210⟩
]

theorem screenA125000Block14976_15008 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14976 screenA125000Boundary15008 screenA125000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 14976 screenA125000Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15008_15040 : List CellEndpoint := [
  ⟨3084753,3411173⟩,
  ⟨3084711,3411137⟩,
  ⟨3084668,3411101⟩,
  ⟨3084626,3411064⟩,
  ⟨3084584,3411028⟩,
  ⟨3084542,3410992⟩,
  ⟨3084499,3410955⟩,
  ⟨3084457,3410919⟩,
  ⟨3084415,3410883⟩,
  ⟨3084373,3410847⟩,
  ⟨3084330,3410810⟩,
  ⟨3084288,3410774⟩,
  ⟨3084246,3410738⟩,
  ⟨3084204,3410701⟩,
  ⟨3084161,3410665⟩,
  ⟨3084119,3410629⟩,
  ⟨3084077,3410592⟩,
  ⟨3084035,3410556⟩,
  ⟨3083992,3410520⟩,
  ⟨3083950,3410483⟩,
  ⟨3083908,3410447⟩,
  ⟨3083866,3410411⟩,
  ⟨3083824,3410375⟩,
  ⟨3083781,3410338⟩,
  ⟨3083739,3410302⟩,
  ⟨3083697,3410266⟩,
  ⟨3083655,3410229⟩,
  ⟨3083613,3410193⟩,
  ⟨3083570,3410157⟩,
  ⟨3083528,3410121⟩,
  ⟨3083486,3410084⟩,
  ⟨3083444,3410048⟩
]

theorem screenA125000Block15008_15040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15008 screenA125000Boundary15040 screenA125000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15008 screenA125000Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15040_15072 : List CellEndpoint := [
  ⟨3083402,3410012⟩,
  ⟨3083359,3409976⟩,
  ⟨3083317,3409939⟩,
  ⟨3083275,3409903⟩,
  ⟨3083233,3409867⟩,
  ⟨3083191,3409830⟩,
  ⟨3083148,3409794⟩,
  ⟨3083106,3409758⟩,
  ⟨3083064,3409722⟩,
  ⟨3083022,3409685⟩,
  ⟨3082980,3409649⟩,
  ⟨3082938,3409613⟩,
  ⟨3082895,3409577⟩,
  ⟨3082853,3409541⟩,
  ⟨3082811,3409504⟩,
  ⟨3082769,3409468⟩,
  ⟨3082727,3409432⟩,
  ⟨3082685,3409396⟩,
  ⟨3082642,3409359⟩,
  ⟨3082600,3409323⟩,
  ⟨3082558,3409287⟩,
  ⟨3082516,3409251⟩,
  ⟨3082474,3409214⟩,
  ⟨3082432,3409178⟩,
  ⟨3082390,3409142⟩,
  ⟨3082347,3409106⟩,
  ⟨3082305,3409070⟩,
  ⟨3082263,3409033⟩,
  ⟨3082221,3408997⟩,
  ⟨3082179,3408961⟩,
  ⟨3082137,3408925⟩,
  ⟨3082095,3408889⟩
]

theorem screenA125000Block15040_15072 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15040 screenA125000Boundary15072 screenA125000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15040 screenA125000Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15072_15104 : List CellEndpoint := [
  ⟨3082053,3408852⟩,
  ⟨3082010,3408816⟩,
  ⟨3081968,3408780⟩,
  ⟨3081926,3408744⟩,
  ⟨3081884,3408708⟩,
  ⟨3081842,3408671⟩,
  ⟨3081800,3408635⟩,
  ⟨3081758,3408599⟩,
  ⟨3081716,3408563⟩,
  ⟨3081673,3408527⟩,
  ⟨3081631,3408490⟩,
  ⟨3081589,3408454⟩,
  ⟨3081547,3408418⟩,
  ⟨3081505,3408382⟩,
  ⟨3081463,3408346⟩,
  ⟨3081421,3408310⟩,
  ⟨3081379,3408273⟩,
  ⟨3081337,3408237⟩,
  ⟨3081295,3408201⟩,
  ⟨3081252,3408165⟩,
  ⟨3081210,3408129⟩,
  ⟨3081168,3408093⟩,
  ⟨3081126,3408056⟩,
  ⟨3081084,3408020⟩,
  ⟨3081042,3407984⟩,
  ⟨3081000,3407948⟩,
  ⟨3080958,3407912⟩,
  ⟨3080916,3407876⟩,
  ⟨3080874,3407839⟩,
  ⟨3080832,3407803⟩,
  ⟨3080790,3407767⟩,
  ⟨3080748,3407731⟩
]

theorem screenA125000Block15072_15104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15072 screenA125000Boundary15104 screenA125000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15072 screenA125000Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15104_15136 : List CellEndpoint := [
  ⟨3080705,3407695⟩,
  ⟨3080663,3407659⟩,
  ⟨3080621,3407623⟩,
  ⟨3080579,3407587⟩,
  ⟨3080537,3407550⟩,
  ⟨3080495,3407514⟩,
  ⟨3080453,3407478⟩,
  ⟨3080411,3407442⟩,
  ⟨3080369,3407406⟩,
  ⟨3080327,3407370⟩,
  ⟨3080285,3407334⟩,
  ⟨3080243,3407298⟩,
  ⟨3080201,3407261⟩,
  ⟨3080159,3407225⟩,
  ⟨3080117,3407189⟩,
  ⟨3080075,3407153⟩,
  ⟨3080033,3407117⟩,
  ⟨3079990,3407081⟩,
  ⟨3079948,3407045⟩,
  ⟨3079906,3407009⟩,
  ⟨3079864,3406973⟩,
  ⟨3079822,3406937⟩,
  ⟨3079780,3406900⟩,
  ⟨3079738,3406864⟩,
  ⟨3079696,3406828⟩,
  ⟨3079654,3406792⟩,
  ⟨3079612,3406756⟩,
  ⟨3079570,3406720⟩,
  ⟨3079528,3406684⟩,
  ⟨3079486,3406648⟩,
  ⟨3079444,3406612⟩,
  ⟨3079402,3406576⟩
]

theorem screenA125000Block15104_15136 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15104 screenA125000Boundary15136 screenA125000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15104 screenA125000Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15136_15168 : List CellEndpoint := [
  ⟨3079360,3406540⟩,
  ⟨3079318,3406504⟩,
  ⟨3079276,3406468⟩,
  ⟨3079234,3406431⟩,
  ⟨3079192,3406395⟩,
  ⟨3079150,3406359⟩,
  ⟨3079108,3406323⟩,
  ⟨3079066,3406287⟩,
  ⟨3079024,3406251⟩,
  ⟨3078982,3406215⟩,
  ⟨3078940,3406179⟩,
  ⟨3078898,3406143⟩,
  ⟨3078856,3406107⟩,
  ⟨3078814,3406071⟩,
  ⟨3078772,3406035⟩,
  ⟨3078730,3405999⟩,
  ⟨3078688,3405963⟩,
  ⟨3078646,3405927⟩,
  ⟨3078604,3405891⟩,
  ⟨3078562,3405855⟩,
  ⟨3078520,3405819⟩,
  ⟨3078478,3405783⟩,
  ⟨3078436,3405747⟩,
  ⟨3078395,3405711⟩,
  ⟨3078353,3405675⟩,
  ⟨3078311,3405639⟩,
  ⟨3078269,3405603⟩,
  ⟨3078227,3405567⟩,
  ⟨3078185,3405531⟩,
  ⟨3078143,3405495⟩,
  ⟨3078101,3405458⟩,
  ⟨3078059,3405422⟩
]

theorem screenA125000Block15136_15168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15136 screenA125000Boundary15168 screenA125000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15136 screenA125000Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15168_15200 : List CellEndpoint := [
  ⟨3078017,3405386⟩,
  ⟨3077975,3405350⟩,
  ⟨3077933,3405314⟩,
  ⟨3077891,3405278⟩,
  ⟨3077849,3405242⟩,
  ⟨3077807,3405206⟩,
  ⟨3077765,3405170⟩,
  ⟨3077723,3405135⟩,
  ⟨3077682,3405099⟩,
  ⟨3077640,3405063⟩,
  ⟨3077598,3405027⟩,
  ⟨3077556,3404991⟩,
  ⟨3077514,3404955⟩,
  ⟨3077472,3404919⟩,
  ⟨3077430,3404883⟩,
  ⟨3077388,3404847⟩,
  ⟨3077346,3404811⟩,
  ⟨3077304,3404775⟩,
  ⟨3077262,3404739⟩,
  ⟨3077220,3404703⟩,
  ⟨3077179,3404667⟩,
  ⟨3077137,3404631⟩,
  ⟨3077095,3404595⟩,
  ⟨3077053,3404559⟩,
  ⟨3077011,3404523⟩,
  ⟨3076969,3404487⟩,
  ⟨3076927,3404451⟩,
  ⟨3076885,3404415⟩,
  ⟨3076843,3404379⟩,
  ⟨3076802,3404343⟩,
  ⟨3076760,3404307⟩,
  ⟨3076718,3404271⟩
]

theorem screenA125000Block15168_15200 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15168 screenA125000Boundary15200 screenA125000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15168 screenA125000Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15200_15232 : List CellEndpoint := [
  ⟨3076676,3404235⟩,
  ⟨3076634,3404199⟩,
  ⟨3076592,3404164⟩,
  ⟨3076550,3404128⟩,
  ⟨3076508,3404092⟩,
  ⟨3076467,3404056⟩,
  ⟨3076425,3404020⟩,
  ⟨3076383,3403984⟩,
  ⟨3076341,3403948⟩,
  ⟨3076299,3403912⟩,
  ⟨3076257,3403876⟩,
  ⟨3076215,3403840⟩,
  ⟨3076174,3403804⟩,
  ⟨3076132,3403768⟩,
  ⟨3076090,3403732⟩,
  ⟨3076048,3403697⟩,
  ⟨3076006,3403661⟩,
  ⟨3075964,3403625⟩,
  ⟨3075922,3403589⟩,
  ⟨3075881,3403553⟩,
  ⟨3075839,3403517⟩,
  ⟨3075797,3403481⟩,
  ⟨3075755,3403445⟩,
  ⟨3075713,3403409⟩,
  ⟨3075671,3403373⟩,
  ⟨3075630,3403338⟩,
  ⟨3075588,3403302⟩,
  ⟨3075546,3403266⟩,
  ⟨3075504,3403230⟩,
  ⟨3075462,3403194⟩,
  ⟨3075420,3403158⟩,
  ⟨3075379,3403122⟩
]

theorem screenA125000Block15200_15232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15200 screenA125000Boundary15232 screenA125000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15200 screenA125000Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15232_15264 : List CellEndpoint := [
  ⟨3075337,3403086⟩,
  ⟨3075295,3403051⟩,
  ⟨3075253,3403015⟩,
  ⟨3075211,3402979⟩,
  ⟨3075170,3402943⟩,
  ⟨3075128,3402907⟩,
  ⟨3075086,3402871⟩,
  ⟨3075044,3402835⟩,
  ⟨3075002,3402799⟩,
  ⟨3074961,3402764⟩,
  ⟨3074919,3402728⟩,
  ⟨3074877,3402692⟩,
  ⟨3074835,3402656⟩,
  ⟨3074793,3402620⟩,
  ⟨3074752,3402584⟩,
  ⟨3074710,3402549⟩,
  ⟨3074668,3402513⟩,
  ⟨3074626,3402477⟩,
  ⟨3074584,3402441⟩,
  ⟨3074543,3402405⟩,
  ⟨3074501,3402369⟩,
  ⟨3074459,3402333⟩,
  ⟨3074417,3402298⟩,
  ⟨3074376,3402262⟩,
  ⟨3074334,3402226⟩,
  ⟨3074292,3402190⟩,
  ⟨3074250,3402154⟩,
  ⟨3074208,3402119⟩,
  ⟨3074167,3402083⟩,
  ⟨3074125,3402047⟩,
  ⟨3074083,3402011⟩,
  ⟨3074041,3401975⟩
]

theorem screenA125000Block15232_15264 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15232 screenA125000Boundary15264 screenA125000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15232 screenA125000Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15264_15296 : List CellEndpoint := [
  ⟨3074000,3401939⟩,
  ⟨3073958,3401904⟩,
  ⟨3073916,3401868⟩,
  ⟨3073874,3401832⟩,
  ⟨3073833,3401796⟩,
  ⟨3073791,3401760⟩,
  ⟨3073749,3401725⟩,
  ⟨3073707,3401689⟩,
  ⟨3073666,3401653⟩,
  ⟨3073624,3401617⟩,
  ⟨3073582,3401581⟩,
  ⟨3073540,3401546⟩,
  ⟨3073499,3401510⟩,
  ⟨3073457,3401474⟩,
  ⟨3073415,3401438⟩,
  ⟨3073374,3401403⟩,
  ⟨3073332,3401367⟩,
  ⟨3073290,3401331⟩,
  ⟨3073248,3401295⟩,
  ⟨3073207,3401259⟩,
  ⟨3073165,3401224⟩,
  ⟨3073123,3401188⟩,
  ⟨3073081,3401152⟩,
  ⟨3073040,3401116⟩,
  ⟨3072998,3401081⟩,
  ⟨3072956,3401045⟩,
  ⟨3072915,3401009⟩,
  ⟨3072873,3400973⟩,
  ⟨3072831,3400938⟩,
  ⟨3072790,3400902⟩,
  ⟨3072748,3400866⟩,
  ⟨3072706,3400830⟩
]

theorem screenA125000Block15264_15296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15264 screenA125000Boundary15296 screenA125000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15264 screenA125000Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15296_15328 : List CellEndpoint := [
  ⟨3072664,3400795⟩,
  ⟨3072623,3400759⟩,
  ⟨3072581,3400723⟩,
  ⟨3072539,3400687⟩,
  ⟨3072498,3400652⟩,
  ⟨3072456,3400616⟩,
  ⟨3072414,3400580⟩,
  ⟨3072373,3400544⟩,
  ⟨3072331,3400509⟩,
  ⟨3072289,3400473⟩,
  ⟨3072248,3400437⟩,
  ⟨3072206,3400402⟩,
  ⟨3072164,3400366⟩,
  ⟨3072123,3400330⟩,
  ⟨3072081,3400294⟩,
  ⟨3072039,3400259⟩,
  ⟨3071998,3400223⟩,
  ⟨3071956,3400187⟩,
  ⟨3071914,3400152⟩,
  ⟨3071873,3400116⟩,
  ⟨3071831,3400080⟩,
  ⟨3071789,3400044⟩,
  ⟨3071748,3400009⟩,
  ⟨3071706,3399973⟩,
  ⟨3071664,3399937⟩,
  ⟨3071623,3399902⟩,
  ⟨3071581,3399866⟩,
  ⟨3071539,3399830⟩,
  ⟨3071498,3399795⟩,
  ⟨3071456,3399759⟩,
  ⟨3071414,3399723⟩,
  ⟨3071373,3399687⟩
]

theorem screenA125000Block15296_15328 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15296 screenA125000Boundary15328 screenA125000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15296 screenA125000Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows15328_15360 : List CellEndpoint := [
  ⟨3071331,3399652⟩,
  ⟨3071290,3399616⟩,
  ⟨3071248,3399580⟩,
  ⟨3071206,3399545⟩,
  ⟨3071165,3399509⟩,
  ⟨3071123,3399473⟩,
  ⟨3071081,3399438⟩,
  ⟨3071040,3399402⟩,
  ⟨3070998,3399366⟩,
  ⟨3070957,3399331⟩,
  ⟨3070915,3399295⟩,
  ⟨3070873,3399259⟩,
  ⟨3070832,3399224⟩,
  ⟨3070790,3399188⟩,
  ⟨3070749,3399152⟩,
  ⟨3070707,3399117⟩,
  ⟨3070665,3399081⟩,
  ⟨3070624,3399045⟩,
  ⟨3070582,3399010⟩,
  ⟨3070541,3398974⟩,
  ⟨3070499,3398939⟩,
  ⟨3070457,3398903⟩,
  ⟨3070416,3398867⟩,
  ⟨3070374,3398832⟩,
  ⟨3070333,3398796⟩,
  ⟨3070291,3398760⟩,
  ⟨3070249,3398725⟩,
  ⟨3070208,3398689⟩,
  ⟨3070166,3398654⟩,
  ⟨3070125,3398618⟩,
  ⟨3070083,3398582⟩,
  ⟨3070041,3398547⟩
]

theorem screenA125000Block15328_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15328 screenA125000Boundary15360 screenA125000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 15328 screenA125000Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows14848_14912 : List CellEndpoint := screenA125000Rows14848_14880++screenA125000Rows14880_14912
theorem screenA125000Block14848_14912 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14848 screenA125000Boundary14912 screenA125000Rows14848_14912 :=
  screenA125000Block14848_14880.append screenA125000Block14880_14912

def screenA125000Rows14912_14976 : List CellEndpoint := screenA125000Rows14912_14944++screenA125000Rows14944_14976
theorem screenA125000Block14912_14976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14912 screenA125000Boundary14976 screenA125000Rows14912_14976 :=
  screenA125000Block14912_14944.append screenA125000Block14944_14976

def screenA125000Rows14848_14976 : List CellEndpoint := screenA125000Rows14848_14912++screenA125000Rows14912_14976
theorem screenA125000Block14848_14976 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14848 screenA125000Boundary14976 screenA125000Rows14848_14976 :=
  screenA125000Block14848_14912.append screenA125000Block14912_14976

def screenA125000Rows14976_15040 : List CellEndpoint := screenA125000Rows14976_15008++screenA125000Rows15008_15040
theorem screenA125000Block14976_15040 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14976 screenA125000Boundary15040 screenA125000Rows14976_15040 :=
  screenA125000Block14976_15008.append screenA125000Block15008_15040

def screenA125000Rows15040_15104 : List CellEndpoint := screenA125000Rows15040_15072++screenA125000Rows15072_15104
theorem screenA125000Block15040_15104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15040 screenA125000Boundary15104 screenA125000Rows15040_15104 :=
  screenA125000Block15040_15072.append screenA125000Block15072_15104

def screenA125000Rows14976_15104 : List CellEndpoint := screenA125000Rows14976_15040++screenA125000Rows15040_15104
theorem screenA125000Block14976_15104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14976 screenA125000Boundary15104 screenA125000Rows14976_15104 :=
  screenA125000Block14976_15040.append screenA125000Block15040_15104

def screenA125000Rows14848_15104 : List CellEndpoint := screenA125000Rows14848_14976++screenA125000Rows14976_15104
theorem screenA125000Block14848_15104 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14848 screenA125000Boundary15104 screenA125000Rows14848_15104 :=
  screenA125000Block14848_14976.append screenA125000Block14976_15104

def screenA125000Rows15104_15168 : List CellEndpoint := screenA125000Rows15104_15136++screenA125000Rows15136_15168
theorem screenA125000Block15104_15168 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15104 screenA125000Boundary15168 screenA125000Rows15104_15168 :=
  screenA125000Block15104_15136.append screenA125000Block15136_15168

def screenA125000Rows15168_15232 : List CellEndpoint := screenA125000Rows15168_15200++screenA125000Rows15200_15232
theorem screenA125000Block15168_15232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15168 screenA125000Boundary15232 screenA125000Rows15168_15232 :=
  screenA125000Block15168_15200.append screenA125000Block15200_15232

def screenA125000Rows15104_15232 : List CellEndpoint := screenA125000Rows15104_15168++screenA125000Rows15168_15232
theorem screenA125000Block15104_15232 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15104 screenA125000Boundary15232 screenA125000Rows15104_15232 :=
  screenA125000Block15104_15168.append screenA125000Block15168_15232

def screenA125000Rows15232_15296 : List CellEndpoint := screenA125000Rows15232_15264++screenA125000Rows15264_15296
theorem screenA125000Block15232_15296 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15232 screenA125000Boundary15296 screenA125000Rows15232_15296 :=
  screenA125000Block15232_15264.append screenA125000Block15264_15296

def screenA125000Rows15296_15360 : List CellEndpoint := screenA125000Rows15296_15328++screenA125000Rows15328_15360
theorem screenA125000Block15296_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15296 screenA125000Boundary15360 screenA125000Rows15296_15360 :=
  screenA125000Block15296_15328.append screenA125000Block15328_15360

def screenA125000Rows15232_15360 : List CellEndpoint := screenA125000Rows15232_15296++screenA125000Rows15296_15360
theorem screenA125000Block15232_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15232 screenA125000Boundary15360 screenA125000Rows15232_15360 :=
  screenA125000Block15232_15296.append screenA125000Block15296_15360

def screenA125000Rows15104_15360 : List CellEndpoint := screenA125000Rows15104_15232++screenA125000Rows15232_15360
theorem screenA125000Block15104_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary15104 screenA125000Boundary15360 screenA125000Rows15104_15360 :=
  screenA125000Block15104_15232.append screenA125000Block15232_15360

def screenA125000Rows14848_15360 : List CellEndpoint := screenA125000Rows14848_15104++screenA125000Rows15104_15360
theorem screenA125000Block14848_15360 : GridCertificateBlock screenA125000Parameters screenA125000Boundary14848 screenA125000Boundary15360 screenA125000Rows14848_15360 :=
  screenA125000Block14848_15104.append screenA125000Block15104_15360

end V8.RealModel.ScreenGrid
