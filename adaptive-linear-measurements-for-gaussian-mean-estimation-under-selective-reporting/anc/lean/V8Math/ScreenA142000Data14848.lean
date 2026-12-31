import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows14848_14880 : List CellEndpoint := [
  ⟨3132112,3452120⟩,
  ⟨3132070,3452084⟩,
  ⟨3132028,3452048⟩,
  ⟨3131986,3452011⟩,
  ⟨3131944,3451975⟩,
  ⟨3131903,3451939⟩,
  ⟨3131861,3451902⟩,
  ⟨3131819,3451866⟩,
  ⟨3131777,3451830⟩,
  ⟨3131735,3451793⟩,
  ⟨3131694,3451757⟩,
  ⟨3131652,3451721⟩,
  ⟨3131610,3451684⟩,
  ⟨3131568,3451648⟩,
  ⟨3131527,3451612⟩,
  ⟨3131485,3451575⟩,
  ⟨3131443,3451539⟩,
  ⟨3131401,3451503⟩,
  ⟨3131359,3451466⟩,
  ⟨3131318,3451430⟩,
  ⟨3131276,3451394⟩,
  ⟨3131234,3451358⟩,
  ⟨3131192,3451321⟩,
  ⟨3131151,3451285⟩,
  ⟨3131109,3451249⟩,
  ⟨3131067,3451212⟩,
  ⟨3131025,3451176⟩,
  ⟨3130984,3451140⟩,
  ⟨3130942,3451103⟩,
  ⟨3130900,3451067⟩,
  ⟨3130858,3451031⟩,
  ⟨3130817,3450995⟩
]

theorem screenA142000Block14848_14880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14848 screenA142000Boundary14880 screenA142000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14848 screenA142000Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14880_14912 : List CellEndpoint := [
  ⟨3130775,3450958⟩,
  ⟨3130733,3450922⟩,
  ⟨3130692,3450886⟩,
  ⟨3130650,3450850⟩,
  ⟨3130608,3450813⟩,
  ⟨3130566,3450777⟩,
  ⟨3130525,3450741⟩,
  ⟨3130483,3450704⟩,
  ⟨3130441,3450668⟩,
  ⟨3130399,3450632⟩,
  ⟨3130358,3450596⟩,
  ⟨3130316,3450559⟩,
  ⟨3130274,3450523⟩,
  ⟨3130233,3450487⟩,
  ⟨3130191,3450451⟩,
  ⟨3130149,3450414⟩,
  ⟨3130107,3450378⟩,
  ⟨3130066,3450342⟩,
  ⟨3130024,3450306⟩,
  ⟨3129982,3450270⟩,
  ⟨3129941,3450233⟩,
  ⟨3129899,3450197⟩,
  ⟨3129857,3450161⟩,
  ⟨3129816,3450125⟩,
  ⟨3129774,3450088⟩,
  ⟨3129732,3450052⟩,
  ⟨3129690,3450016⟩,
  ⟨3129649,3449980⟩,
  ⟨3129607,3449943⟩,
  ⟨3129565,3449907⟩,
  ⟨3129524,3449871⟩,
  ⟨3129482,3449835⟩
]

theorem screenA142000Block14880_14912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14880 screenA142000Boundary14912 screenA142000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14880 screenA142000Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14912_14944 : List CellEndpoint := [
  ⟨3129440,3449799⟩,
  ⟨3129399,3449762⟩,
  ⟨3129357,3449726⟩,
  ⟨3129315,3449690⟩,
  ⟨3129274,3449654⟩,
  ⟨3129232,3449618⟩,
  ⟨3129190,3449581⟩,
  ⟨3129149,3449545⟩,
  ⟨3129107,3449509⟩,
  ⟨3129065,3449473⟩,
  ⟨3129024,3449437⟩,
  ⟨3128982,3449400⟩,
  ⟨3128940,3449364⟩,
  ⟨3128899,3449328⟩,
  ⟨3128857,3449292⟩,
  ⟨3128816,3449256⟩,
  ⟨3128774,3449220⟩,
  ⟨3128732,3449183⟩,
  ⟨3128691,3449147⟩,
  ⟨3128649,3449111⟩,
  ⟨3128607,3449075⟩,
  ⟨3128566,3449039⟩,
  ⟨3128524,3449003⟩,
  ⟨3128482,3448966⟩,
  ⟨3128441,3448930⟩,
  ⟨3128399,3448894⟩,
  ⟨3128358,3448858⟩,
  ⟨3128316,3448822⟩,
  ⟨3128274,3448786⟩,
  ⟨3128233,3448749⟩,
  ⟨3128191,3448713⟩,
  ⟨3128150,3448677⟩
]

theorem screenA142000Block14912_14944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14912 screenA142000Boundary14944 screenA142000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14912 screenA142000Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14944_14976 : List CellEndpoint := [
  ⟨3128108,3448641⟩,
  ⟨3128066,3448605⟩,
  ⟨3128025,3448569⟩,
  ⟨3127983,3448533⟩,
  ⟨3127941,3448496⟩,
  ⟨3127900,3448460⟩,
  ⟨3127858,3448424⟩,
  ⟨3127817,3448388⟩,
  ⟨3127775,3448352⟩,
  ⟨3127734,3448316⟩,
  ⟨3127692,3448280⟩,
  ⟨3127650,3448244⟩,
  ⟨3127609,3448207⟩,
  ⟨3127567,3448171⟩,
  ⟨3127526,3448135⟩,
  ⟨3127484,3448099⟩,
  ⟨3127442,3448063⟩,
  ⟨3127401,3448027⟩,
  ⟨3127359,3447991⟩,
  ⟨3127318,3447955⟩,
  ⟨3127276,3447919⟩,
  ⟨3127235,3447882⟩,
  ⟨3127193,3447846⟩,
  ⟨3127151,3447810⟩,
  ⟨3127110,3447774⟩,
  ⟨3127068,3447738⟩,
  ⟨3127027,3447702⟩,
  ⟨3126985,3447666⟩,
  ⟨3126944,3447630⟩,
  ⟨3126902,3447594⟩,
  ⟨3126861,3447558⟩,
  ⟨3126819,3447522⟩
]

theorem screenA142000Block14944_14976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14944 screenA142000Boundary14976 screenA142000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14944 screenA142000Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14976_15008 : List CellEndpoint := [
  ⟨3126777,3447486⟩,
  ⟨3126736,3447449⟩,
  ⟨3126694,3447413⟩,
  ⟨3126653,3447377⟩,
  ⟨3126611,3447341⟩,
  ⟨3126570,3447305⟩,
  ⟨3126528,3447269⟩,
  ⟨3126487,3447233⟩,
  ⟨3126445,3447197⟩,
  ⟨3126404,3447161⟩,
  ⟨3126362,3447125⟩,
  ⟨3126321,3447089⟩,
  ⟨3126279,3447053⟩,
  ⟨3126238,3447017⟩,
  ⟨3126196,3446981⟩,
  ⟨3126154,3446945⟩,
  ⟨3126113,3446909⟩,
  ⟨3126071,3446873⟩,
  ⟨3126030,3446837⟩,
  ⟨3125988,3446800⟩,
  ⟨3125947,3446764⟩,
  ⟨3125905,3446728⟩,
  ⟨3125864,3446692⟩,
  ⟨3125822,3446656⟩,
  ⟨3125781,3446620⟩,
  ⟨3125739,3446584⟩,
  ⟨3125698,3446548⟩,
  ⟨3125656,3446512⟩,
  ⟨3125615,3446476⟩,
  ⟨3125573,3446440⟩,
  ⟨3125532,3446404⟩,
  ⟨3125491,3446368⟩
]

theorem screenA142000Block14976_15008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14976 screenA142000Boundary15008 screenA142000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 14976 screenA142000Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15008_15040 : List CellEndpoint := [
  ⟨3125449,3446332⟩,
  ⟨3125408,3446296⟩,
  ⟨3125366,3446260⟩,
  ⟨3125325,3446224⟩,
  ⟨3125283,3446188⟩,
  ⟨3125242,3446152⟩,
  ⟨3125200,3446116⟩,
  ⟨3125159,3446080⟩,
  ⟨3125117,3446044⟩,
  ⟨3125076,3446008⟩,
  ⟨3125034,3445972⟩,
  ⟨3124993,3445936⟩,
  ⟨3124951,3445900⟩,
  ⟨3124910,3445864⟩,
  ⟨3124869,3445828⟩,
  ⟨3124827,3445792⟩,
  ⟨3124786,3445756⟩,
  ⟨3124744,3445720⟩,
  ⟨3124703,3445684⟩,
  ⟨3124661,3445648⟩,
  ⟨3124620,3445612⟩,
  ⟨3124578,3445576⟩,
  ⟨3124537,3445540⟩,
  ⟨3124496,3445505⟩,
  ⟨3124454,3445469⟩,
  ⟨3124413,3445433⟩,
  ⟨3124371,3445397⟩,
  ⟨3124330,3445361⟩,
  ⟨3124288,3445325⟩,
  ⟨3124247,3445289⟩,
  ⟨3124206,3445253⟩,
  ⟨3124164,3445217⟩
]

theorem screenA142000Block15008_15040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15008 screenA142000Boundary15040 screenA142000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15008 screenA142000Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15040_15072 : List CellEndpoint := [
  ⟨3124123,3445181⟩,
  ⟨3124081,3445145⟩,
  ⟨3124040,3445109⟩,
  ⟨3123999,3445073⟩,
  ⟨3123957,3445037⟩,
  ⟨3123916,3445001⟩,
  ⟨3123874,3444965⟩,
  ⟨3123833,3444929⟩,
  ⟨3123792,3444893⟩,
  ⟨3123750,3444858⟩,
  ⟨3123709,3444822⟩,
  ⟨3123667,3444786⟩,
  ⟨3123626,3444750⟩,
  ⟨3123585,3444714⟩,
  ⟨3123543,3444678⟩,
  ⟨3123502,3444642⟩,
  ⟨3123460,3444606⟩,
  ⟨3123419,3444570⟩,
  ⟨3123378,3444534⟩,
  ⟨3123336,3444498⟩,
  ⟨3123295,3444463⟩,
  ⟨3123254,3444427⟩,
  ⟨3123212,3444391⟩,
  ⟨3123171,3444355⟩,
  ⟨3123129,3444319⟩,
  ⟨3123088,3444283⟩,
  ⟨3123047,3444247⟩,
  ⟨3123005,3444211⟩,
  ⟨3122964,3444175⟩,
  ⟨3122923,3444139⟩,
  ⟨3122881,3444104⟩,
  ⟨3122840,3444068⟩
]

theorem screenA142000Block15040_15072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15040 screenA142000Boundary15072 screenA142000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15040 screenA142000Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15072_15104 : List CellEndpoint := [
  ⟨3122799,3444032⟩,
  ⟨3122757,3443996⟩,
  ⟨3122716,3443960⟩,
  ⟨3122674,3443924⟩,
  ⟨3122633,3443888⟩,
  ⟨3122592,3443852⟩,
  ⟨3122550,3443817⟩,
  ⟨3122509,3443781⟩,
  ⟨3122468,3443745⟩,
  ⟨3122426,3443709⟩,
  ⟨3122385,3443673⟩,
  ⟨3122344,3443637⟩,
  ⟨3122302,3443601⟩,
  ⟨3122261,3443566⟩,
  ⟨3122220,3443530⟩,
  ⟨3122178,3443494⟩,
  ⟨3122137,3443458⟩,
  ⟨3122096,3443422⟩,
  ⟨3122054,3443386⟩,
  ⟨3122013,3443351⟩,
  ⟨3121972,3443315⟩,
  ⟨3121930,3443279⟩,
  ⟨3121889,3443243⟩,
  ⟨3121848,3443207⟩,
  ⟨3121807,3443171⟩,
  ⟨3121765,3443136⟩,
  ⟨3121724,3443100⟩,
  ⟨3121683,3443064⟩,
  ⟨3121641,3443028⟩,
  ⟨3121600,3442992⟩,
  ⟨3121559,3442956⟩,
  ⟨3121517,3442921⟩
]

theorem screenA142000Block15072_15104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15072 screenA142000Boundary15104 screenA142000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15072 screenA142000Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15104_15136 : List CellEndpoint := [
  ⟨3121476,3442885⟩,
  ⟨3121435,3442849⟩,
  ⟨3121394,3442813⟩,
  ⟨3121352,3442777⟩,
  ⟨3121311,3442742⟩,
  ⟨3121270,3442706⟩,
  ⟨3121228,3442670⟩,
  ⟨3121187,3442634⟩,
  ⟨3121146,3442598⟩,
  ⟨3121105,3442563⟩,
  ⟨3121063,3442527⟩,
  ⟨3121022,3442491⟩,
  ⟨3120981,3442455⟩,
  ⟨3120939,3442419⟩,
  ⟨3120898,3442384⟩,
  ⟨3120857,3442348⟩,
  ⟨3120816,3442312⟩,
  ⟨3120774,3442276⟩,
  ⟨3120733,3442241⟩,
  ⟨3120692,3442205⟩,
  ⟨3120651,3442169⟩,
  ⟨3120609,3442133⟩,
  ⟨3120568,3442097⟩,
  ⟨3120527,3442062⟩,
  ⟨3120486,3442026⟩,
  ⟨3120444,3441990⟩,
  ⟨3120403,3441954⟩,
  ⟨3120362,3441919⟩,
  ⟨3120321,3441883⟩,
  ⟨3120279,3441847⟩,
  ⟨3120238,3441811⟩,
  ⟨3120197,3441776⟩
]

theorem screenA142000Block15104_15136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15104 screenA142000Boundary15136 screenA142000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15104 screenA142000Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15136_15168 : List CellEndpoint := [
  ⟨3120156,3441740⟩,
  ⟨3120114,3441704⟩,
  ⟨3120073,3441668⟩,
  ⟨3120032,3441633⟩,
  ⟨3119991,3441597⟩,
  ⟨3119950,3441561⟩,
  ⟨3119908,3441525⟩,
  ⟨3119867,3441490⟩,
  ⟨3119826,3441454⟩,
  ⟨3119785,3441418⟩,
  ⟨3119744,3441383⟩,
  ⟨3119702,3441347⟩,
  ⟨3119661,3441311⟩,
  ⟨3119620,3441275⟩,
  ⟨3119579,3441240⟩,
  ⟨3119538,3441204⟩,
  ⟨3119496,3441168⟩,
  ⟨3119455,3441133⟩,
  ⟨3119414,3441097⟩,
  ⟨3119373,3441061⟩,
  ⟨3119332,3441025⟩,
  ⟨3119290,3440990⟩,
  ⟨3119249,3440954⟩,
  ⟨3119208,3440918⟩,
  ⟨3119167,3440883⟩,
  ⟨3119126,3440847⟩,
  ⟨3119084,3440811⟩,
  ⟨3119043,3440776⟩,
  ⟨3119002,3440740⟩,
  ⟨3118961,3440704⟩,
  ⟨3118920,3440668⟩,
  ⟨3118879,3440633⟩
]

theorem screenA142000Block15136_15168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15136 screenA142000Boundary15168 screenA142000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15136 screenA142000Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15168_15200 : List CellEndpoint := [
  ⟨3118837,3440597⟩,
  ⟨3118796,3440561⟩,
  ⟨3118755,3440526⟩,
  ⟨3118714,3440490⟩,
  ⟨3118673,3440454⟩,
  ⟨3118632,3440419⟩,
  ⟨3118591,3440383⟩,
  ⟨3118549,3440347⟩,
  ⟨3118508,3440312⟩,
  ⟨3118467,3440276⟩,
  ⟨3118426,3440240⟩,
  ⟨3118385,3440205⟩,
  ⟨3118344,3440169⟩,
  ⟨3118303,3440133⟩,
  ⟨3118261,3440098⟩,
  ⟨3118220,3440062⟩,
  ⟨3118179,3440026⟩,
  ⟨3118138,3439991⟩,
  ⟨3118097,3439955⟩,
  ⟨3118056,3439919⟩,
  ⟨3118015,3439884⟩,
  ⟨3117974,3439848⟩,
  ⟨3117932,3439813⟩,
  ⟨3117891,3439777⟩,
  ⟨3117850,3439741⟩,
  ⟨3117809,3439706⟩,
  ⟨3117768,3439670⟩,
  ⟨3117727,3439634⟩,
  ⟨3117686,3439599⟩,
  ⟨3117645,3439563⟩,
  ⟨3117604,3439528⟩,
  ⟨3117562,3439492⟩
]

theorem screenA142000Block15168_15200 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15168 screenA142000Boundary15200 screenA142000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15168 screenA142000Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15200_15232 : List CellEndpoint := [
  ⟨3117521,3439456⟩,
  ⟨3117480,3439421⟩,
  ⟨3117439,3439385⟩,
  ⟨3117398,3439349⟩,
  ⟨3117357,3439314⟩,
  ⟨3117316,3439278⟩,
  ⟨3117275,3439243⟩,
  ⟨3117234,3439207⟩,
  ⟨3117193,3439171⟩,
  ⟨3117151,3439136⟩,
  ⟨3117110,3439100⟩,
  ⟨3117069,3439065⟩,
  ⟨3117028,3439029⟩,
  ⟨3116987,3438993⟩,
  ⟨3116946,3438958⟩,
  ⟨3116905,3438922⟩,
  ⟨3116864,3438887⟩,
  ⟨3116823,3438851⟩,
  ⟨3116782,3438816⟩,
  ⟨3116741,3438780⟩,
  ⟨3116700,3438744⟩,
  ⟨3116659,3438709⟩,
  ⟨3116617,3438673⟩,
  ⟨3116576,3438638⟩,
  ⟨3116535,3438602⟩,
  ⟨3116494,3438567⟩,
  ⟨3116453,3438531⟩,
  ⟨3116412,3438495⟩,
  ⟨3116371,3438460⟩,
  ⟨3116330,3438424⟩,
  ⟨3116289,3438389⟩,
  ⟨3116248,3438353⟩
]

theorem screenA142000Block15200_15232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15200 screenA142000Boundary15232 screenA142000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15200 screenA142000Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15232_15264 : List CellEndpoint := [
  ⟨3116207,3438318⟩,
  ⟨3116166,3438282⟩,
  ⟨3116125,3438247⟩,
  ⟨3116084,3438211⟩,
  ⟨3116043,3438175⟩,
  ⟨3116002,3438140⟩,
  ⟨3115961,3438104⟩,
  ⟨3115920,3438069⟩,
  ⟨3115879,3438033⟩,
  ⟨3115838,3437998⟩,
  ⟨3115797,3437962⟩,
  ⟨3115756,3437927⟩,
  ⟨3115715,3437891⟩,
  ⟨3115674,3437856⟩,
  ⟨3115633,3437820⟩,
  ⟨3115592,3437785⟩,
  ⟨3115551,3437749⟩,
  ⟨3115510,3437714⟩,
  ⟨3115468,3437678⟩,
  ⟨3115427,3437642⟩,
  ⟨3115386,3437607⟩,
  ⟨3115345,3437571⟩,
  ⟨3115304,3437536⟩,
  ⟨3115263,3437500⟩,
  ⟨3115222,3437465⟩,
  ⟨3115181,3437429⟩,
  ⟨3115140,3437394⟩,
  ⟨3115099,3437358⟩,
  ⟨3115058,3437323⟩,
  ⟨3115018,3437287⟩,
  ⟨3114977,3437252⟩,
  ⟨3114936,3437216⟩
]

theorem screenA142000Block15232_15264 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15232 screenA142000Boundary15264 screenA142000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15232 screenA142000Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15264_15296 : List CellEndpoint := [
  ⟨3114895,3437181⟩,
  ⟨3114854,3437146⟩,
  ⟨3114813,3437110⟩,
  ⟨3114772,3437075⟩,
  ⟨3114731,3437039⟩,
  ⟨3114690,3437004⟩,
  ⟨3114649,3436968⟩,
  ⟨3114608,3436933⟩,
  ⟨3114567,3436897⟩,
  ⟨3114526,3436862⟩,
  ⟨3114485,3436826⟩,
  ⟨3114444,3436791⟩,
  ⟨3114403,3436755⟩,
  ⟨3114362,3436720⟩,
  ⟨3114321,3436684⟩,
  ⟨3114280,3436649⟩,
  ⟨3114239,3436613⟩,
  ⟨3114198,3436578⟩,
  ⟨3114157,3436543⟩,
  ⟨3114116,3436507⟩,
  ⟨3114075,3436472⟩,
  ⟨3114034,3436436⟩,
  ⟨3113993,3436401⟩,
  ⟨3113953,3436365⟩,
  ⟨3113912,3436330⟩,
  ⟨3113871,3436294⟩,
  ⟨3113830,3436259⟩,
  ⟨3113789,3436224⟩,
  ⟨3113748,3436188⟩,
  ⟨3113707,3436153⟩,
  ⟨3113666,3436117⟩,
  ⟨3113625,3436082⟩
]

theorem screenA142000Block15264_15296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15264 screenA142000Boundary15296 screenA142000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15264 screenA142000Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15296_15328 : List CellEndpoint := [
  ⟨3113584,3436046⟩,
  ⟨3113543,3436011⟩,
  ⟨3113502,3435976⟩,
  ⟨3113461,3435940⟩,
  ⟨3113421,3435905⟩,
  ⟨3113380,3435869⟩,
  ⟨3113339,3435834⟩,
  ⟨3113298,3435798⟩,
  ⟨3113257,3435763⟩,
  ⟨3113216,3435728⟩,
  ⟨3113175,3435692⟩,
  ⟨3113134,3435657⟩,
  ⟨3113093,3435621⟩,
  ⟨3113052,3435586⟩,
  ⟨3113012,3435551⟩,
  ⟨3112971,3435515⟩,
  ⟨3112930,3435480⟩,
  ⟨3112889,3435444⟩,
  ⟨3112848,3435409⟩,
  ⟨3112807,3435374⟩,
  ⟨3112766,3435338⟩,
  ⟨3112725,3435303⟩,
  ⟨3112684,3435268⟩,
  ⟨3112644,3435232⟩,
  ⟨3112603,3435197⟩,
  ⟨3112562,3435161⟩,
  ⟨3112521,3435126⟩,
  ⟨3112480,3435091⟩,
  ⟨3112439,3435055⟩,
  ⟨3112398,3435020⟩,
  ⟨3112358,3434985⟩,
  ⟨3112317,3434949⟩
]

theorem screenA142000Block15296_15328 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15296 screenA142000Boundary15328 screenA142000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15296 screenA142000Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows15328_15360 : List CellEndpoint := [
  ⟨3112276,3434914⟩,
  ⟨3112235,3434879⟩,
  ⟨3112194,3434843⟩,
  ⟨3112153,3434808⟩,
  ⟨3112112,3434772⟩,
  ⟨3112072,3434737⟩,
  ⟨3112031,3434702⟩,
  ⟨3111990,3434666⟩,
  ⟨3111949,3434631⟩,
  ⟨3111908,3434596⟩,
  ⟨3111867,3434560⟩,
  ⟨3111826,3434525⟩,
  ⟨3111786,3434490⟩,
  ⟨3111745,3434454⟩,
  ⟨3111704,3434419⟩,
  ⟨3111663,3434384⟩,
  ⟨3111622,3434348⟩,
  ⟨3111581,3434313⟩,
  ⟨3111541,3434278⟩,
  ⟨3111500,3434242⟩,
  ⟨3111459,3434207⟩,
  ⟨3111418,3434172⟩,
  ⟨3111377,3434136⟩,
  ⟨3111337,3434101⟩,
  ⟨3111296,3434066⟩,
  ⟨3111255,3434030⟩,
  ⟨3111214,3433995⟩,
  ⟨3111173,3433960⟩,
  ⟨3111133,3433925⟩,
  ⟨3111092,3433889⟩,
  ⟨3111051,3433854⟩,
  ⟨3111010,3433819⟩
]

theorem screenA142000Block15328_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15328 screenA142000Boundary15360 screenA142000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 15328 screenA142000Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows14848_14912 : List CellEndpoint := screenA142000Rows14848_14880++screenA142000Rows14880_14912
theorem screenA142000Block14848_14912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14848 screenA142000Boundary14912 screenA142000Rows14848_14912 :=
  screenA142000Block14848_14880.append screenA142000Block14880_14912

def screenA142000Rows14912_14976 : List CellEndpoint := screenA142000Rows14912_14944++screenA142000Rows14944_14976
theorem screenA142000Block14912_14976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14912 screenA142000Boundary14976 screenA142000Rows14912_14976 :=
  screenA142000Block14912_14944.append screenA142000Block14944_14976

def screenA142000Rows14848_14976 : List CellEndpoint := screenA142000Rows14848_14912++screenA142000Rows14912_14976
theorem screenA142000Block14848_14976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14848 screenA142000Boundary14976 screenA142000Rows14848_14976 :=
  screenA142000Block14848_14912.append screenA142000Block14912_14976

def screenA142000Rows14976_15040 : List CellEndpoint := screenA142000Rows14976_15008++screenA142000Rows15008_15040
theorem screenA142000Block14976_15040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14976 screenA142000Boundary15040 screenA142000Rows14976_15040 :=
  screenA142000Block14976_15008.append screenA142000Block15008_15040

def screenA142000Rows15040_15104 : List CellEndpoint := screenA142000Rows15040_15072++screenA142000Rows15072_15104
theorem screenA142000Block15040_15104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15040 screenA142000Boundary15104 screenA142000Rows15040_15104 :=
  screenA142000Block15040_15072.append screenA142000Block15072_15104

def screenA142000Rows14976_15104 : List CellEndpoint := screenA142000Rows14976_15040++screenA142000Rows15040_15104
theorem screenA142000Block14976_15104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14976 screenA142000Boundary15104 screenA142000Rows14976_15104 :=
  screenA142000Block14976_15040.append screenA142000Block15040_15104

def screenA142000Rows14848_15104 : List CellEndpoint := screenA142000Rows14848_14976++screenA142000Rows14976_15104
theorem screenA142000Block14848_15104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14848 screenA142000Boundary15104 screenA142000Rows14848_15104 :=
  screenA142000Block14848_14976.append screenA142000Block14976_15104

def screenA142000Rows15104_15168 : List CellEndpoint := screenA142000Rows15104_15136++screenA142000Rows15136_15168
theorem screenA142000Block15104_15168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15104 screenA142000Boundary15168 screenA142000Rows15104_15168 :=
  screenA142000Block15104_15136.append screenA142000Block15136_15168

def screenA142000Rows15168_15232 : List CellEndpoint := screenA142000Rows15168_15200++screenA142000Rows15200_15232
theorem screenA142000Block15168_15232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15168 screenA142000Boundary15232 screenA142000Rows15168_15232 :=
  screenA142000Block15168_15200.append screenA142000Block15200_15232

def screenA142000Rows15104_15232 : List CellEndpoint := screenA142000Rows15104_15168++screenA142000Rows15168_15232
theorem screenA142000Block15104_15232 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15104 screenA142000Boundary15232 screenA142000Rows15104_15232 :=
  screenA142000Block15104_15168.append screenA142000Block15168_15232

def screenA142000Rows15232_15296 : List CellEndpoint := screenA142000Rows15232_15264++screenA142000Rows15264_15296
theorem screenA142000Block15232_15296 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15232 screenA142000Boundary15296 screenA142000Rows15232_15296 :=
  screenA142000Block15232_15264.append screenA142000Block15264_15296

def screenA142000Rows15296_15360 : List CellEndpoint := screenA142000Rows15296_15328++screenA142000Rows15328_15360
theorem screenA142000Block15296_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15296 screenA142000Boundary15360 screenA142000Rows15296_15360 :=
  screenA142000Block15296_15328.append screenA142000Block15328_15360

def screenA142000Rows15232_15360 : List CellEndpoint := screenA142000Rows15232_15296++screenA142000Rows15296_15360
theorem screenA142000Block15232_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15232 screenA142000Boundary15360 screenA142000Rows15232_15360 :=
  screenA142000Block15232_15296.append screenA142000Block15296_15360

def screenA142000Rows15104_15360 : List CellEndpoint := screenA142000Rows15104_15232++screenA142000Rows15232_15360
theorem screenA142000Block15104_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary15104 screenA142000Boundary15360 screenA142000Rows15104_15360 :=
  screenA142000Block15104_15232.append screenA142000Block15232_15360

def screenA142000Rows14848_15360 : List CellEndpoint := screenA142000Rows14848_15104++screenA142000Rows15104_15360
theorem screenA142000Block14848_15360 : GridCertificateBlock screenA142000Parameters screenA142000Boundary14848 screenA142000Boundary15360 screenA142000Rows14848_15360 :=
  screenA142000Block14848_15104.append screenA142000Block15104_15360

end V8.RealModel.ScreenGrid
