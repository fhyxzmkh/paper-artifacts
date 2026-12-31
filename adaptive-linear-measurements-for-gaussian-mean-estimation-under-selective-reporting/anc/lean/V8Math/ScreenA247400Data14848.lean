import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows14848_14880 : List CellEndpoint := [
  ⟨3302480,3608174⟩,
  ⟨3302440,3608139⟩,
  ⟨3302401,3608104⟩,
  ⟨3302361,3608069⟩,
  ⟨3302321,3608034⟩,
  ⟨3302281,3608000⟩,
  ⟨3302241,3607965⟩,
  ⟨3302202,3607930⟩,
  ⟨3302162,3607895⟩,
  ⟨3302122,3607860⟩,
  ⟨3302082,3607825⟩,
  ⟨3302043,3607790⟩,
  ⟨3302003,3607755⟩,
  ⟨3301963,3607720⟩,
  ⟨3301923,3607685⟩,
  ⟨3301884,3607650⟩,
  ⟨3301844,3607615⟩,
  ⟨3301804,3607580⟩,
  ⟨3301764,3607545⟩,
  ⟨3301725,3607510⟩,
  ⟨3301685,3607476⟩,
  ⟨3301645,3607441⟩,
  ⟨3301605,3607406⟩,
  ⟨3301566,3607371⟩,
  ⟨3301526,3607336⟩,
  ⟨3301486,3607301⟩,
  ⟨3301447,3607266⟩,
  ⟨3301407,3607231⟩,
  ⟨3301367,3607196⟩,
  ⟨3301327,3607161⟩,
  ⟨3301288,3607127⟩,
  ⟨3301248,3607092⟩
]

theorem screenA247400Block14848_14880 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14848 screenA247400Boundary14880 screenA247400Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14848 screenA247400Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14880_14912 : List CellEndpoint := [
  ⟨3301208,3607057⟩,
  ⟨3301168,3607022⟩,
  ⟨3301129,3606987⟩,
  ⟨3301089,3606952⟩,
  ⟨3301049,3606917⟩,
  ⟨3301010,3606882⟩,
  ⟨3300970,3606847⟩,
  ⟨3300930,3606813⟩,
  ⟨3300891,3606778⟩,
  ⟨3300851,3606743⟩,
  ⟨3300811,3606708⟩,
  ⟨3300771,3606673⟩,
  ⟨3300732,3606638⟩,
  ⟨3300692,3606603⟩,
  ⟨3300652,3606569⟩,
  ⟨3300613,3606534⟩,
  ⟨3300573,3606499⟩,
  ⟨3300533,3606464⟩,
  ⟨3300494,3606429⟩,
  ⟨3300454,3606394⟩,
  ⟨3300414,3606359⟩,
  ⟨3300375,3606325⟩,
  ⟨3300335,3606290⟩,
  ⟨3300295,3606255⟩,
  ⟨3300256,3606220⟩,
  ⟨3300216,3606185⟩,
  ⟨3300176,3606150⟩,
  ⟨3300137,3606116⟩,
  ⟨3300097,3606081⟩,
  ⟨3300057,3606046⟩,
  ⟨3300018,3606011⟩,
  ⟨3299978,3605976⟩
]

theorem screenA247400Block14880_14912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14880 screenA247400Boundary14912 screenA247400Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14880 screenA247400Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14912_14944 : List CellEndpoint := [
  ⟨3299938,3605941⟩,
  ⟨3299899,3605907⟩,
  ⟨3299859,3605872⟩,
  ⟨3299819,3605837⟩,
  ⟨3299780,3605802⟩,
  ⟨3299740,3605767⟩,
  ⟨3299700,3605732⟩,
  ⟨3299661,3605698⟩,
  ⟨3299621,3605663⟩,
  ⟨3299581,3605628⟩,
  ⟨3299542,3605593⟩,
  ⟨3299502,3605558⟩,
  ⟨3299462,3605524⟩,
  ⟨3299423,3605489⟩,
  ⟨3299383,3605454⟩,
  ⟨3299344,3605419⟩,
  ⟨3299304,3605384⟩,
  ⟨3299264,3605350⟩,
  ⟨3299225,3605315⟩,
  ⟨3299185,3605280⟩,
  ⟨3299145,3605245⟩,
  ⟨3299106,3605211⟩,
  ⟨3299066,3605176⟩,
  ⟨3299027,3605141⟩,
  ⟨3298987,3605106⟩,
  ⟨3298947,3605071⟩,
  ⟨3298908,3605037⟩,
  ⟨3298868,3605002⟩,
  ⟨3298829,3604967⟩,
  ⟨3298789,3604932⟩,
  ⟨3298749,3604898⟩,
  ⟨3298710,3604863⟩
]

theorem screenA247400Block14912_14944 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14912 screenA247400Boundary14944 screenA247400Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14912 screenA247400Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14944_14976 : List CellEndpoint := [
  ⟨3298670,3604828⟩,
  ⟨3298631,3604793⟩,
  ⟨3298591,3604759⟩,
  ⟨3298551,3604724⟩,
  ⟨3298512,3604689⟩,
  ⟨3298472,3604654⟩,
  ⟨3298433,3604620⟩,
  ⟨3298393,3604585⟩,
  ⟨3298354,3604550⟩,
  ⟨3298314,3604515⟩,
  ⟨3298274,3604481⟩,
  ⟨3298235,3604446⟩,
  ⟨3298195,3604411⟩,
  ⟨3298156,3604376⟩,
  ⟨3298116,3604342⟩,
  ⟨3298077,3604307⟩,
  ⟨3298037,3604272⟩,
  ⟨3297997,3604237⟩,
  ⟨3297958,3604203⟩,
  ⟨3297918,3604168⟩,
  ⟨3297879,3604133⟩,
  ⟨3297839,3604099⟩,
  ⟨3297800,3604064⟩,
  ⟨3297760,3604029⟩,
  ⟨3297721,3603994⟩,
  ⟨3297681,3603960⟩,
  ⟨3297642,3603925⟩,
  ⟨3297602,3603890⟩,
  ⟨3297562,3603856⟩,
  ⟨3297523,3603821⟩,
  ⟨3297483,3603786⟩,
  ⟨3297444,3603752⟩
]

theorem screenA247400Block14944_14976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14944 screenA247400Boundary14976 screenA247400Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14944 screenA247400Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14976_15008 : List CellEndpoint := [
  ⟨3297404,3603717⟩,
  ⟨3297365,3603682⟩,
  ⟨3297325,3603647⟩,
  ⟨3297286,3603613⟩,
  ⟨3297246,3603578⟩,
  ⟨3297207,3603543⟩,
  ⟨3297167,3603509⟩,
  ⟨3297128,3603474⟩,
  ⟨3297088,3603439⟩,
  ⟨3297049,3603405⟩,
  ⟨3297009,3603370⟩,
  ⟨3296970,3603335⟩,
  ⟨3296930,3603301⟩,
  ⟨3296891,3603266⟩,
  ⟨3296851,3603231⟩,
  ⟨3296812,3603197⟩,
  ⟨3296772,3603162⟩,
  ⟨3296733,3603127⟩,
  ⟨3296693,3603093⟩,
  ⟨3296654,3603058⟩,
  ⟨3296614,3603023⟩,
  ⟨3296575,3602989⟩,
  ⟨3296535,3602954⟩,
  ⟨3296496,3602919⟩,
  ⟨3296456,3602885⟩,
  ⟨3296417,3602850⟩,
  ⟨3296377,3602815⟩,
  ⟨3296338,3602781⟩,
  ⟨3296298,3602746⟩,
  ⟨3296259,3602712⟩,
  ⟨3296219,3602677⟩,
  ⟨3296180,3602642⟩
]

theorem screenA247400Block14976_15008 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14976 screenA247400Boundary15008 screenA247400Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 14976 screenA247400Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15008_15040 : List CellEndpoint := [
  ⟨3296141,3602608⟩,
  ⟨3296101,3602573⟩,
  ⟨3296062,3602538⟩,
  ⟨3296022,3602504⟩,
  ⟨3295983,3602469⟩,
  ⟨3295943,3602435⟩,
  ⟨3295904,3602400⟩,
  ⟨3295864,3602365⟩,
  ⟨3295825,3602331⟩,
  ⟨3295785,3602296⟩,
  ⟨3295746,3602261⟩,
  ⟨3295707,3602227⟩,
  ⟨3295667,3602192⟩,
  ⟨3295628,3602158⟩,
  ⟨3295588,3602123⟩,
  ⟨3295549,3602088⟩,
  ⟨3295509,3602054⟩,
  ⟨3295470,3602019⟩,
  ⟨3295431,3601985⟩,
  ⟨3295391,3601950⟩,
  ⟨3295352,3601915⟩,
  ⟨3295312,3601881⟩,
  ⟨3295273,3601846⟩,
  ⟨3295233,3601812⟩,
  ⟨3295194,3601777⟩,
  ⟨3295155,3601743⟩,
  ⟨3295115,3601708⟩,
  ⟨3295076,3601673⟩,
  ⟨3295036,3601639⟩,
  ⟨3294997,3601604⟩,
  ⟨3294958,3601570⟩,
  ⟨3294918,3601535⟩
]

theorem screenA247400Block15008_15040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15008 screenA247400Boundary15040 screenA247400Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15008 screenA247400Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15040_15072 : List CellEndpoint := [
  ⟨3294879,3601501⟩,
  ⟨3294839,3601466⟩,
  ⟨3294800,3601431⟩,
  ⟨3294761,3601397⟩,
  ⟨3294721,3601362⟩,
  ⟨3294682,3601328⟩,
  ⟨3294642,3601293⟩,
  ⟨3294603,3601259⟩,
  ⟨3294564,3601224⟩,
  ⟨3294524,3601190⟩,
  ⟨3294485,3601155⟩,
  ⟨3294445,3601120⟩,
  ⟨3294406,3601086⟩,
  ⟨3294367,3601051⟩,
  ⟨3294327,3601017⟩,
  ⟨3294288,3600982⟩,
  ⟨3294248,3600948⟩,
  ⟨3294209,3600913⟩,
  ⟨3294170,3600879⟩,
  ⟨3294130,3600844⟩,
  ⟨3294091,3600810⟩,
  ⟨3294052,3600775⟩,
  ⟨3294012,3600741⟩,
  ⟨3293973,3600706⟩,
  ⟨3293934,3600672⟩,
  ⟨3293894,3600637⟩,
  ⟨3293855,3600603⟩,
  ⟨3293815,3600568⟩,
  ⟨3293776,3600534⟩,
  ⟨3293737,3600499⟩,
  ⟨3293697,3600465⟩,
  ⟨3293658,3600430⟩
]

theorem screenA247400Block15040_15072 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15040 screenA247400Boundary15072 screenA247400Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15040 screenA247400Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15072_15104 : List CellEndpoint := [
  ⟨3293619,3600396⟩,
  ⟨3293579,3600361⟩,
  ⟨3293540,3600327⟩,
  ⟨3293501,3600292⟩,
  ⟨3293461,3600258⟩,
  ⟨3293422,3600223⟩,
  ⟨3293383,3600189⟩,
  ⟨3293343,3600154⟩,
  ⟨3293304,3600120⟩,
  ⟨3293265,3600085⟩,
  ⟨3293225,3600051⟩,
  ⟨3293186,3600016⟩,
  ⟨3293147,3599982⟩,
  ⟨3293107,3599947⟩,
  ⟨3293068,3599913⟩,
  ⟨3293029,3599878⟩,
  ⟨3292989,3599844⟩,
  ⟨3292950,3599809⟩,
  ⟨3292911,3599775⟩,
  ⟨3292872,3599740⟩,
  ⟨3292832,3599706⟩,
  ⟨3292793,3599671⟩,
  ⟨3292754,3599637⟩,
  ⟨3292714,3599603⟩,
  ⟨3292675,3599568⟩,
  ⟨3292636,3599534⟩,
  ⟨3292596,3599499⟩,
  ⟨3292557,3599465⟩,
  ⟨3292518,3599430⟩,
  ⟨3292479,3599396⟩,
  ⟨3292439,3599361⟩,
  ⟨3292400,3599327⟩
]

theorem screenA247400Block15072_15104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15072 screenA247400Boundary15104 screenA247400Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15072 screenA247400Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15104_15136 : List CellEndpoint := [
  ⟨3292361,3599293⟩,
  ⟨3292321,3599258⟩,
  ⟨3292282,3599224⟩,
  ⟨3292243,3599189⟩,
  ⟨3292204,3599155⟩,
  ⟨3292164,3599120⟩,
  ⟨3292125,3599086⟩,
  ⟨3292086,3599052⟩,
  ⟨3292047,3599017⟩,
  ⟨3292007,3598983⟩,
  ⟨3291968,3598948⟩,
  ⟨3291929,3598914⟩,
  ⟨3291890,3598879⟩,
  ⟨3291850,3598845⟩,
  ⟨3291811,3598811⟩,
  ⟨3291772,3598776⟩,
  ⟨3291733,3598742⟩,
  ⟨3291693,3598707⟩,
  ⟨3291654,3598673⟩,
  ⟨3291615,3598639⟩,
  ⟨3291576,3598604⟩,
  ⟨3291536,3598570⟩,
  ⟨3291497,3598535⟩,
  ⟨3291458,3598501⟩,
  ⟨3291419,3598467⟩,
  ⟨3291379,3598432⟩,
  ⟨3291340,3598398⟩,
  ⟨3291301,3598363⟩,
  ⟨3291262,3598329⟩,
  ⟨3291223,3598295⟩,
  ⟨3291183,3598260⟩,
  ⟨3291144,3598226⟩
]

theorem screenA247400Block15104_15136 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15104 screenA247400Boundary15136 screenA247400Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15104 screenA247400Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15136_15168 : List CellEndpoint := [
  ⟨3291105,3598192⟩,
  ⟨3291066,3598157⟩,
  ⟨3291026,3598123⟩,
  ⟨3290987,3598088⟩,
  ⟨3290948,3598054⟩,
  ⟨3290909,3598020⟩,
  ⟨3290870,3597985⟩,
  ⟨3290830,3597951⟩,
  ⟨3290791,3597917⟩,
  ⟨3290752,3597882⟩,
  ⟨3290713,3597848⟩,
  ⟨3290674,3597814⟩,
  ⟨3290634,3597779⟩,
  ⟨3290595,3597745⟩,
  ⟨3290556,3597711⟩,
  ⟨3290517,3597676⟩,
  ⟨3290478,3597642⟩,
  ⟨3290439,3597607⟩,
  ⟨3290399,3597573⟩,
  ⟨3290360,3597539⟩,
  ⟨3290321,3597504⟩,
  ⟨3290282,3597470⟩,
  ⟨3290243,3597436⟩,
  ⟨3290203,3597401⟩,
  ⟨3290164,3597367⟩,
  ⟨3290125,3597333⟩,
  ⟨3290086,3597299⟩,
  ⟨3290047,3597264⟩,
  ⟨3290008,3597230⟩,
  ⟨3289968,3597196⟩,
  ⟨3289929,3597161⟩,
  ⟨3289890,3597127⟩
]

theorem screenA247400Block15136_15168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15136 screenA247400Boundary15168 screenA247400Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15136 screenA247400Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15168_15200 : List CellEndpoint := [
  ⟨3289851,3597093⟩,
  ⟨3289812,3597058⟩,
  ⟨3289773,3597024⟩,
  ⟨3289734,3596990⟩,
  ⟨3289694,3596955⟩,
  ⟨3289655,3596921⟩,
  ⟨3289616,3596887⟩,
  ⟨3289577,3596852⟩,
  ⟨3289538,3596818⟩,
  ⟨3289499,3596784⟩,
  ⟨3289460,3596750⟩,
  ⟨3289420,3596715⟩,
  ⟨3289381,3596681⟩,
  ⟨3289342,3596647⟩,
  ⟨3289303,3596612⟩,
  ⟨3289264,3596578⟩,
  ⟨3289225,3596544⟩,
  ⟨3289186,3596510⟩,
  ⟨3289147,3596475⟩,
  ⟨3289107,3596441⟩,
  ⟨3289068,3596407⟩,
  ⟨3289029,3596373⟩,
  ⟨3288990,3596338⟩,
  ⟨3288951,3596304⟩,
  ⟨3288912,3596270⟩,
  ⟨3288873,3596235⟩,
  ⟨3288834,3596201⟩,
  ⟨3288795,3596167⟩,
  ⟨3288756,3596133⟩,
  ⟨3288716,3596098⟩,
  ⟨3288677,3596064⟩,
  ⟨3288638,3596030⟩
]

theorem screenA247400Block15168_15200 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15168 screenA247400Boundary15200 screenA247400Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15168 screenA247400Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15200_15232 : List CellEndpoint := [
  ⟨3288599,3595996⟩,
  ⟨3288560,3595961⟩,
  ⟨3288521,3595927⟩,
  ⟨3288482,3595893⟩,
  ⟨3288443,3595859⟩,
  ⟨3288404,3595824⟩,
  ⟨3288365,3595790⟩,
  ⟨3288326,3595756⟩,
  ⟨3288286,3595722⟩,
  ⟨3288247,3595688⟩,
  ⟨3288208,3595653⟩,
  ⟨3288169,3595619⟩,
  ⟨3288130,3595585⟩,
  ⟨3288091,3595551⟩,
  ⟨3288052,3595516⟩,
  ⟨3288013,3595482⟩,
  ⟨3287974,3595448⟩,
  ⟨3287935,3595414⟩,
  ⟨3287896,3595380⟩,
  ⟨3287857,3595345⟩,
  ⟨3287818,3595311⟩,
  ⟨3287779,3595277⟩,
  ⟨3287740,3595243⟩,
  ⟨3287700,3595209⟩,
  ⟨3287661,3595174⟩,
  ⟨3287622,3595140⟩,
  ⟨3287583,3595106⟩,
  ⟨3287544,3595072⟩,
  ⟨3287505,3595038⟩,
  ⟨3287466,3595003⟩,
  ⟨3287427,3594969⟩,
  ⟨3287388,3594935⟩
]

theorem screenA247400Block15200_15232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15200 screenA247400Boundary15232 screenA247400Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15200 screenA247400Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15232_15264 : List CellEndpoint := [
  ⟨3287349,3594901⟩,
  ⟨3287310,3594867⟩,
  ⟨3287271,3594832⟩,
  ⟨3287232,3594798⟩,
  ⟨3287193,3594764⟩,
  ⟨3287154,3594730⟩,
  ⟨3287115,3594696⟩,
  ⟨3287076,3594662⟩,
  ⟨3287037,3594627⟩,
  ⟨3286998,3594593⟩,
  ⟨3286959,3594559⟩,
  ⟨3286920,3594525⟩,
  ⟨3286881,3594491⟩,
  ⟨3286842,3594457⟩,
  ⟨3286803,3594422⟩,
  ⟨3286764,3594388⟩,
  ⟨3286725,3594354⟩,
  ⟨3286686,3594320⟩,
  ⟨3286647,3594286⟩,
  ⟨3286608,3594252⟩,
  ⟨3286569,3594217⟩,
  ⟨3286530,3594183⟩,
  ⟨3286491,3594149⟩,
  ⟨3286452,3594115⟩,
  ⟨3286413,3594081⟩,
  ⟨3286374,3594047⟩,
  ⟨3286335,3594013⟩,
  ⟨3286296,3593979⟩,
  ⟨3286257,3593944⟩,
  ⟨3286218,3593910⟩,
  ⟨3286179,3593876⟩,
  ⟨3286140,3593842⟩
]

theorem screenA247400Block15232_15264 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15232 screenA247400Boundary15264 screenA247400Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15232 screenA247400Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15264_15296 : List CellEndpoint := [
  ⟨3286101,3593808⟩,
  ⟨3286062,3593774⟩,
  ⟨3286023,3593740⟩,
  ⟨3285984,3593706⟩,
  ⟨3285945,3593671⟩,
  ⟨3285906,3593637⟩,
  ⟨3285867,3593603⟩,
  ⟨3285828,3593569⟩,
  ⟨3285789,3593535⟩,
  ⟨3285750,3593501⟩,
  ⟨3285711,3593467⟩,
  ⟨3285672,3593433⟩,
  ⟨3285633,3593399⟩,
  ⟨3285594,3593364⟩,
  ⟨3285555,3593330⟩,
  ⟨3285517,3593296⟩,
  ⟨3285478,3593262⟩,
  ⟨3285439,3593228⟩,
  ⟨3285400,3593194⟩,
  ⟨3285361,3593160⟩,
  ⟨3285322,3593126⟩,
  ⟨3285283,3593092⟩,
  ⟨3285244,3593058⟩,
  ⟨3285205,3593024⟩,
  ⟨3285166,3592990⟩,
  ⟨3285127,3592955⟩,
  ⟨3285088,3592921⟩,
  ⟨3285049,3592887⟩,
  ⟨3285010,3592853⟩,
  ⟨3284972,3592819⟩,
  ⟨3284933,3592785⟩,
  ⟨3284894,3592751⟩
]

theorem screenA247400Block15264_15296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15264 screenA247400Boundary15296 screenA247400Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15264 screenA247400Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15296_15328 : List CellEndpoint := [
  ⟨3284855,3592717⟩,
  ⟨3284816,3592683⟩,
  ⟨3284777,3592649⟩,
  ⟨3284738,3592615⟩,
  ⟨3284699,3592581⟩,
  ⟨3284660,3592547⟩,
  ⟨3284621,3592513⟩,
  ⟨3284582,3592479⟩,
  ⟨3284544,3592445⟩,
  ⟨3284505,3592411⟩,
  ⟨3284466,3592376⟩,
  ⟨3284427,3592342⟩,
  ⟨3284388,3592308⟩,
  ⟨3284349,3592274⟩,
  ⟨3284310,3592240⟩,
  ⟨3284271,3592206⟩,
  ⟨3284233,3592172⟩,
  ⟨3284194,3592138⟩,
  ⟨3284155,3592104⟩,
  ⟨3284116,3592070⟩,
  ⟨3284077,3592036⟩,
  ⟨3284038,3592002⟩,
  ⟨3283999,3591968⟩,
  ⟨3283960,3591934⟩,
  ⟨3283922,3591900⟩,
  ⟨3283883,3591866⟩,
  ⟨3283844,3591832⟩,
  ⟨3283805,3591798⟩,
  ⟨3283766,3591764⟩,
  ⟨3283727,3591730⟩,
  ⟨3283688,3591696⟩,
  ⟨3283650,3591662⟩
]

theorem screenA247400Block15296_15328 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15296 screenA247400Boundary15328 screenA247400Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15296 screenA247400Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows15328_15360 : List CellEndpoint := [
  ⟨3283611,3591628⟩,
  ⟨3283572,3591594⟩,
  ⟨3283533,3591560⟩,
  ⟨3283494,3591526⟩,
  ⟨3283455,3591492⟩,
  ⟨3283416,3591458⟩,
  ⟨3283378,3591424⟩,
  ⟨3283339,3591390⟩,
  ⟨3283300,3591356⟩,
  ⟨3283261,3591322⟩,
  ⟨3283222,3591288⟩,
  ⟨3283183,3591254⟩,
  ⟨3283145,3591220⟩,
  ⟨3283106,3591186⟩,
  ⟨3283067,3591152⟩,
  ⟨3283028,3591118⟩,
  ⟨3282989,3591084⟩,
  ⟨3282950,3591050⟩,
  ⟨3282912,3591016⟩,
  ⟨3282873,3590982⟩,
  ⟨3282834,3590948⟩,
  ⟨3282795,3590915⟩,
  ⟨3282756,3590881⟩,
  ⟨3282718,3590847⟩,
  ⟨3282679,3590813⟩,
  ⟨3282640,3590779⟩,
  ⟨3282601,3590745⟩,
  ⟨3282562,3590711⟩,
  ⟨3282524,3590677⟩,
  ⟨3282485,3590643⟩,
  ⟨3282446,3590609⟩,
  ⟨3282407,3590575⟩
]

theorem screenA247400Block15328_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15328 screenA247400Boundary15360 screenA247400Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 15328 screenA247400Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows14848_14912 : List CellEndpoint := screenA247400Rows14848_14880++screenA247400Rows14880_14912
theorem screenA247400Block14848_14912 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14848 screenA247400Boundary14912 screenA247400Rows14848_14912 :=
  screenA247400Block14848_14880.append screenA247400Block14880_14912

def screenA247400Rows14912_14976 : List CellEndpoint := screenA247400Rows14912_14944++screenA247400Rows14944_14976
theorem screenA247400Block14912_14976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14912 screenA247400Boundary14976 screenA247400Rows14912_14976 :=
  screenA247400Block14912_14944.append screenA247400Block14944_14976

def screenA247400Rows14848_14976 : List CellEndpoint := screenA247400Rows14848_14912++screenA247400Rows14912_14976
theorem screenA247400Block14848_14976 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14848 screenA247400Boundary14976 screenA247400Rows14848_14976 :=
  screenA247400Block14848_14912.append screenA247400Block14912_14976

def screenA247400Rows14976_15040 : List CellEndpoint := screenA247400Rows14976_15008++screenA247400Rows15008_15040
theorem screenA247400Block14976_15040 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14976 screenA247400Boundary15040 screenA247400Rows14976_15040 :=
  screenA247400Block14976_15008.append screenA247400Block15008_15040

def screenA247400Rows15040_15104 : List CellEndpoint := screenA247400Rows15040_15072++screenA247400Rows15072_15104
theorem screenA247400Block15040_15104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15040 screenA247400Boundary15104 screenA247400Rows15040_15104 :=
  screenA247400Block15040_15072.append screenA247400Block15072_15104

def screenA247400Rows14976_15104 : List CellEndpoint := screenA247400Rows14976_15040++screenA247400Rows15040_15104
theorem screenA247400Block14976_15104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14976 screenA247400Boundary15104 screenA247400Rows14976_15104 :=
  screenA247400Block14976_15040.append screenA247400Block15040_15104

def screenA247400Rows14848_15104 : List CellEndpoint := screenA247400Rows14848_14976++screenA247400Rows14976_15104
theorem screenA247400Block14848_15104 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14848 screenA247400Boundary15104 screenA247400Rows14848_15104 :=
  screenA247400Block14848_14976.append screenA247400Block14976_15104

def screenA247400Rows15104_15168 : List CellEndpoint := screenA247400Rows15104_15136++screenA247400Rows15136_15168
theorem screenA247400Block15104_15168 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15104 screenA247400Boundary15168 screenA247400Rows15104_15168 :=
  screenA247400Block15104_15136.append screenA247400Block15136_15168

def screenA247400Rows15168_15232 : List CellEndpoint := screenA247400Rows15168_15200++screenA247400Rows15200_15232
theorem screenA247400Block15168_15232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15168 screenA247400Boundary15232 screenA247400Rows15168_15232 :=
  screenA247400Block15168_15200.append screenA247400Block15200_15232

def screenA247400Rows15104_15232 : List CellEndpoint := screenA247400Rows15104_15168++screenA247400Rows15168_15232
theorem screenA247400Block15104_15232 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15104 screenA247400Boundary15232 screenA247400Rows15104_15232 :=
  screenA247400Block15104_15168.append screenA247400Block15168_15232

def screenA247400Rows15232_15296 : List CellEndpoint := screenA247400Rows15232_15264++screenA247400Rows15264_15296
theorem screenA247400Block15232_15296 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15232 screenA247400Boundary15296 screenA247400Rows15232_15296 :=
  screenA247400Block15232_15264.append screenA247400Block15264_15296

def screenA247400Rows15296_15360 : List CellEndpoint := screenA247400Rows15296_15328++screenA247400Rows15328_15360
theorem screenA247400Block15296_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15296 screenA247400Boundary15360 screenA247400Rows15296_15360 :=
  screenA247400Block15296_15328.append screenA247400Block15328_15360

def screenA247400Rows15232_15360 : List CellEndpoint := screenA247400Rows15232_15296++screenA247400Rows15296_15360
theorem screenA247400Block15232_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15232 screenA247400Boundary15360 screenA247400Rows15232_15360 :=
  screenA247400Block15232_15296.append screenA247400Block15296_15360

def screenA247400Rows15104_15360 : List CellEndpoint := screenA247400Rows15104_15232++screenA247400Rows15232_15360
theorem screenA247400Block15104_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary15104 screenA247400Boundary15360 screenA247400Rows15104_15360 :=
  screenA247400Block15104_15232.append screenA247400Block15232_15360

def screenA247400Rows14848_15360 : List CellEndpoint := screenA247400Rows14848_15104++screenA247400Rows15104_15360
theorem screenA247400Block14848_15360 : GridCertificateBlock screenA247400Parameters screenA247400Boundary14848 screenA247400Boundary15360 screenA247400Rows14848_15360 :=
  screenA247400Block14848_15104.append screenA247400Block15104_15360

end V8.RealModel.ScreenGrid
