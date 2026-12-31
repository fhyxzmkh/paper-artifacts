import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows14848_14880 : List CellEndpoint := [
  ⟨3281036,3587125⟩,
  ⟨3280996,3587089⟩,
  ⟨3280956,3587054⟩,
  ⟨3280916,3587019⟩,
  ⟨3280876,3586984⟩,
  ⟨3280836,3586949⟩,
  ⟨3280797,3586914⟩,
  ⟨3280757,3586879⟩,
  ⟨3280717,3586843⟩,
  ⟨3280677,3586808⟩,
  ⟨3280637,3586773⟩,
  ⟨3280598,3586738⟩,
  ⟨3280558,3586703⟩,
  ⟨3280518,3586668⟩,
  ⟨3280478,3586633⟩,
  ⟨3280438,3586598⟩,
  ⟨3280399,3586563⟩,
  ⟨3280359,3586527⟩,
  ⟨3280319,3586492⟩,
  ⟨3280279,3586457⟩,
  ⟨3280240,3586422⟩,
  ⟨3280200,3586387⟩,
  ⟨3280160,3586352⟩,
  ⟨3280120,3586317⟩,
  ⟨3280080,3586282⟩,
  ⟨3280041,3586247⟩,
  ⟨3280001,3586212⟩,
  ⟨3279961,3586177⟩,
  ⟨3279921,3586142⟩,
  ⟨3279882,3586106⟩,
  ⟨3279842,3586071⟩,
  ⟨3279802,3586036⟩
]

theorem screenA230300Block14848_14880 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14848 screenA230300Boundary14880 screenA230300Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14848 screenA230300Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14880_14912 : List CellEndpoint := [
  ⟨3279762,3586001⟩,
  ⟨3279723,3585966⟩,
  ⟨3279683,3585931⟩,
  ⟨3279643,3585896⟩,
  ⟨3279603,3585861⟩,
  ⟨3279564,3585826⟩,
  ⟨3279524,3585791⟩,
  ⟨3279484,3585756⟩,
  ⟨3279444,3585721⟩,
  ⟨3279405,3585686⟩,
  ⟨3279365,3585651⟩,
  ⟨3279325,3585616⟩,
  ⟨3279286,3585581⟩,
  ⟨3279246,3585545⟩,
  ⟨3279206,3585510⟩,
  ⟨3279166,3585475⟩,
  ⟨3279127,3585440⟩,
  ⟨3279087,3585405⟩,
  ⟨3279047,3585370⟩,
  ⟨3279007,3585335⟩,
  ⟨3278968,3585300⟩,
  ⟨3278928,3585265⟩,
  ⟨3278888,3585230⟩,
  ⟨3278849,3585195⟩,
  ⟨3278809,3585160⟩,
  ⟨3278769,3585125⟩,
  ⟨3278729,3585090⟩,
  ⟨3278690,3585055⟩,
  ⟨3278650,3585020⟩,
  ⟨3278610,3584985⟩,
  ⟨3278571,3584950⟩,
  ⟨3278531,3584915⟩
]

theorem screenA230300Block14880_14912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14880 screenA230300Boundary14912 screenA230300Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14880 screenA230300Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14912_14944 : List CellEndpoint := [
  ⟨3278491,3584880⟩,
  ⟨3278452,3584845⟩,
  ⟨3278412,3584810⟩,
  ⟨3278372,3584775⟩,
  ⟨3278333,3584740⟩,
  ⟨3278293,3584705⟩,
  ⟨3278253,3584670⟩,
  ⟨3278213,3584635⟩,
  ⟨3278174,3584600⟩,
  ⟨3278134,3584565⟩,
  ⟨3278094,3584530⟩,
  ⟨3278055,3584495⟩,
  ⟨3278015,3584460⟩,
  ⟨3277975,3584425⟩,
  ⟨3277936,3584390⟩,
  ⟨3277896,3584355⟩,
  ⟨3277856,3584320⟩,
  ⟨3277817,3584285⟩,
  ⟨3277777,3584250⟩,
  ⟨3277738,3584215⟩,
  ⟨3277698,3584180⟩,
  ⟨3277658,3584145⟩,
  ⟨3277619,3584110⟩,
  ⟨3277579,3584075⟩,
  ⟨3277539,3584041⟩,
  ⟨3277500,3584006⟩,
  ⟨3277460,3583971⟩,
  ⟨3277420,3583936⟩,
  ⟨3277381,3583901⟩,
  ⟨3277341,3583866⟩,
  ⟨3277301,3583831⟩,
  ⟨3277262,3583796⟩
]

theorem screenA230300Block14912_14944 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14912 screenA230300Boundary14944 screenA230300Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14912 screenA230300Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14944_14976 : List CellEndpoint := [
  ⟨3277222,3583761⟩,
  ⟨3277183,3583726⟩,
  ⟨3277143,3583691⟩,
  ⟨3277103,3583656⟩,
  ⟨3277064,3583621⟩,
  ⟨3277024,3583586⟩,
  ⟨3276984,3583551⟩,
  ⟨3276945,3583516⟩,
  ⟨3276905,3583481⟩,
  ⟨3276866,3583447⟩,
  ⟨3276826,3583412⟩,
  ⟨3276786,3583377⟩,
  ⟨3276747,3583342⟩,
  ⟨3276707,3583307⟩,
  ⟨3276668,3583272⟩,
  ⟨3276628,3583237⟩,
  ⟨3276588,3583202⟩,
  ⟨3276549,3583167⟩,
  ⟨3276509,3583132⟩,
  ⟨3276470,3583097⟩,
  ⟨3276430,3583063⟩,
  ⟨3276391,3583028⟩,
  ⟨3276351,3582993⟩,
  ⟨3276311,3582958⟩,
  ⟨3276272,3582923⟩,
  ⟨3276232,3582888⟩,
  ⟨3276193,3582853⟩,
  ⟨3276153,3582818⟩,
  ⟨3276113,3582783⟩,
  ⟨3276074,3582749⟩,
  ⟨3276034,3582714⟩,
  ⟨3275995,3582679⟩
]

theorem screenA230300Block14944_14976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14944 screenA230300Boundary14976 screenA230300Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14944 screenA230300Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14976_15008 : List CellEndpoint := [
  ⟨3275955,3582644⟩,
  ⟨3275916,3582609⟩,
  ⟨3275876,3582574⟩,
  ⟨3275837,3582539⟩,
  ⟨3275797,3582504⟩,
  ⟨3275757,3582470⟩,
  ⟨3275718,3582435⟩,
  ⟨3275678,3582400⟩,
  ⟨3275639,3582365⟩,
  ⟨3275599,3582330⟩,
  ⟨3275560,3582295⟩,
  ⟨3275520,3582260⟩,
  ⟨3275481,3582226⟩,
  ⟨3275441,3582191⟩,
  ⟨3275401,3582156⟩,
  ⟨3275362,3582121⟩,
  ⟨3275322,3582086⟩,
  ⟨3275283,3582051⟩,
  ⟨3275243,3582017⟩,
  ⟨3275204,3581982⟩,
  ⟨3275164,3581947⟩,
  ⟨3275125,3581912⟩,
  ⟨3275085,3581877⟩,
  ⟨3275046,3581842⟩,
  ⟨3275006,3581808⟩,
  ⟨3274967,3581773⟩,
  ⟨3274927,3581738⟩,
  ⟨3274888,3581703⟩,
  ⟨3274848,3581668⟩,
  ⟨3274809,3581633⟩,
  ⟨3274769,3581599⟩,
  ⟨3274730,3581564⟩
]

theorem screenA230300Block14976_15008 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14976 screenA230300Boundary15008 screenA230300Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 14976 screenA230300Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15008_15040 : List CellEndpoint := [
  ⟨3274690,3581529⟩,
  ⟨3274651,3581494⟩,
  ⟨3274611,3581459⟩,
  ⟨3274572,3581425⟩,
  ⟨3274532,3581390⟩,
  ⟨3274493,3581355⟩,
  ⟨3274453,3581320⟩,
  ⟨3274414,3581285⟩,
  ⟨3274374,3581251⟩,
  ⟨3274335,3581216⟩,
  ⟨3274295,3581181⟩,
  ⟨3274256,3581146⟩,
  ⟨3274216,3581111⟩,
  ⟨3274177,3581077⟩,
  ⟨3274137,3581042⟩,
  ⟨3274098,3581007⟩,
  ⟨3274058,3580972⟩,
  ⟨3274019,3580938⟩,
  ⟨3273979,3580903⟩,
  ⟨3273940,3580868⟩,
  ⟨3273901,3580833⟩,
  ⟨3273861,3580798⟩,
  ⟨3273822,3580764⟩,
  ⟨3273782,3580729⟩,
  ⟨3273743,3580694⟩,
  ⟨3273703,3580659⟩,
  ⟨3273664,3580625⟩,
  ⟨3273624,3580590⟩,
  ⟨3273585,3580555⟩,
  ⟨3273545,3580520⟩,
  ⟨3273506,3580486⟩,
  ⟨3273467,3580451⟩
]

theorem screenA230300Block15008_15040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15008 screenA230300Boundary15040 screenA230300Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15008 screenA230300Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15040_15072 : List CellEndpoint := [
  ⟨3273427,3580416⟩,
  ⟨3273388,3580381⟩,
  ⟨3273348,3580347⟩,
  ⟨3273309,3580312⟩,
  ⟨3273269,3580277⟩,
  ⟨3273230,3580242⟩,
  ⟨3273191,3580208⟩,
  ⟨3273151,3580173⟩,
  ⟨3273112,3580138⟩,
  ⟨3273072,3580103⟩,
  ⟨3273033,3580069⟩,
  ⟨3272993,3580034⟩,
  ⟨3272954,3579999⟩,
  ⟨3272915,3579965⟩,
  ⟨3272875,3579930⟩,
  ⟨3272836,3579895⟩,
  ⟨3272796,3579860⟩,
  ⟨3272757,3579826⟩,
  ⟨3272718,3579791⟩,
  ⟨3272678,3579756⟩,
  ⟨3272639,3579722⟩,
  ⟨3272599,3579687⟩,
  ⟨3272560,3579652⟩,
  ⟨3272521,3579618⟩,
  ⟨3272481,3579583⟩,
  ⟨3272442,3579548⟩,
  ⟨3272402,3579513⟩,
  ⟨3272363,3579479⟩,
  ⟨3272324,3579444⟩,
  ⟨3272284,3579409⟩,
  ⟨3272245,3579375⟩,
  ⟨3272205,3579340⟩
]

theorem screenA230300Block15040_15072 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15040 screenA230300Boundary15072 screenA230300Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15040 screenA230300Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15072_15104 : List CellEndpoint := [
  ⟨3272166,3579305⟩,
  ⟨3272127,3579271⟩,
  ⟨3272087,3579236⟩,
  ⟨3272048,3579201⟩,
  ⟨3272009,3579167⟩,
  ⟨3271969,3579132⟩,
  ⟨3271930,3579097⟩,
  ⟨3271890,3579063⟩,
  ⟨3271851,3579028⟩,
  ⟨3271812,3578993⟩,
  ⟨3271772,3578959⟩,
  ⟨3271733,3578924⟩,
  ⟨3271694,3578889⟩,
  ⟨3271654,3578855⟩,
  ⟨3271615,3578820⟩,
  ⟨3271576,3578785⟩,
  ⟨3271536,3578751⟩,
  ⟨3271497,3578716⟩,
  ⟨3271458,3578681⟩,
  ⟨3271418,3578647⟩,
  ⟨3271379,3578612⟩,
  ⟨3271340,3578577⟩,
  ⟨3271300,3578543⟩,
  ⟨3271261,3578508⟩,
  ⟨3271222,3578474⟩,
  ⟨3271182,3578439⟩,
  ⟨3271143,3578404⟩,
  ⟨3271104,3578370⟩,
  ⟨3271064,3578335⟩,
  ⟨3271025,3578300⟩,
  ⟨3270986,3578266⟩,
  ⟨3270946,3578231⟩
]

theorem screenA230300Block15072_15104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15072 screenA230300Boundary15104 screenA230300Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15072 screenA230300Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15104_15136 : List CellEndpoint := [
  ⟨3270907,3578197⟩,
  ⟨3270868,3578162⟩,
  ⟨3270828,3578127⟩,
  ⟨3270789,3578093⟩,
  ⟨3270750,3578058⟩,
  ⟨3270710,3578024⟩,
  ⟨3270671,3577989⟩,
  ⟨3270632,3577954⟩,
  ⟨3270593,3577920⟩,
  ⟨3270553,3577885⟩,
  ⟨3270514,3577850⟩,
  ⟨3270475,3577816⟩,
  ⟨3270435,3577781⟩,
  ⟨3270396,3577747⟩,
  ⟨3270357,3577712⟩,
  ⟨3270318,3577678⟩,
  ⟨3270278,3577643⟩,
  ⟨3270239,3577608⟩,
  ⟨3270200,3577574⟩,
  ⟨3270160,3577539⟩,
  ⟨3270121,3577505⟩,
  ⟨3270082,3577470⟩,
  ⟨3270043,3577435⟩,
  ⟨3270003,3577401⟩,
  ⟨3269964,3577366⟩,
  ⟨3269925,3577332⟩,
  ⟨3269886,3577297⟩,
  ⟨3269846,3577263⟩,
  ⟨3269807,3577228⟩,
  ⟨3269768,3577194⟩,
  ⟨3269729,3577159⟩,
  ⟨3269689,3577124⟩
]

theorem screenA230300Block15104_15136 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15104 screenA230300Boundary15136 screenA230300Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15104 screenA230300Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15136_15168 : List CellEndpoint := [
  ⟨3269650,3577090⟩,
  ⟨3269611,3577055⟩,
  ⟨3269572,3577021⟩,
  ⟨3269532,3576986⟩,
  ⟨3269493,3576952⟩,
  ⟨3269454,3576917⟩,
  ⟨3269415,3576883⟩,
  ⟨3269375,3576848⟩,
  ⟨3269336,3576813⟩,
  ⟨3269297,3576779⟩,
  ⟨3269258,3576744⟩,
  ⟨3269218,3576710⟩,
  ⟨3269179,3576675⟩,
  ⟨3269140,3576641⟩,
  ⟨3269101,3576606⟩,
  ⟨3269061,3576572⟩,
  ⟨3269022,3576537⟩,
  ⟨3268983,3576503⟩,
  ⟨3268944,3576468⟩,
  ⟨3268905,3576434⟩,
  ⟨3268865,3576399⟩,
  ⟨3268826,3576365⟩,
  ⟨3268787,3576330⟩,
  ⟨3268748,3576296⟩,
  ⟨3268709,3576261⟩,
  ⟨3268669,3576227⟩,
  ⟨3268630,3576192⟩,
  ⟨3268591,3576158⟩,
  ⟨3268552,3576123⟩,
  ⟨3268513,3576089⟩,
  ⟨3268473,3576054⟩,
  ⟨3268434,3576020⟩
]

theorem screenA230300Block15136_15168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15136 screenA230300Boundary15168 screenA230300Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15136 screenA230300Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15168_15200 : List CellEndpoint := [
  ⟨3268395,3575985⟩,
  ⟨3268356,3575951⟩,
  ⟨3268317,3575916⟩,
  ⟨3268277,3575882⟩,
  ⟨3268238,3575847⟩,
  ⟨3268199,3575813⟩,
  ⟨3268160,3575778⟩,
  ⟨3268121,3575744⟩,
  ⟨3268082,3575709⟩,
  ⟨3268042,3575675⟩,
  ⟨3268003,3575640⟩,
  ⟨3267964,3575606⟩,
  ⟨3267925,3575571⟩,
  ⟨3267886,3575537⟩,
  ⟨3267847,3575503⟩,
  ⟨3267807,3575468⟩,
  ⟨3267768,3575434⟩,
  ⟨3267729,3575399⟩,
  ⟨3267690,3575365⟩,
  ⟨3267651,3575330⟩,
  ⟨3267612,3575296⟩,
  ⟨3267572,3575261⟩,
  ⟨3267533,3575227⟩,
  ⟨3267494,3575192⟩,
  ⟨3267455,3575158⟩,
  ⟨3267416,3575124⟩,
  ⟨3267377,3575089⟩,
  ⟨3267338,3575055⟩,
  ⟨3267298,3575020⟩,
  ⟨3267259,3574986⟩,
  ⟨3267220,3574951⟩,
  ⟨3267181,3574917⟩
]

theorem screenA230300Block15168_15200 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15168 screenA230300Boundary15200 screenA230300Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15168 screenA230300Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15200_15232 : List CellEndpoint := [
  ⟨3267142,3574883⟩,
  ⟨3267103,3574848⟩,
  ⟨3267064,3574814⟩,
  ⟨3267024,3574779⟩,
  ⟨3266985,3574745⟩,
  ⟨3266946,3574710⟩,
  ⟨3266907,3574676⟩,
  ⟨3266868,3574642⟩,
  ⟨3266829,3574607⟩,
  ⟨3266790,3574573⟩,
  ⟨3266751,3574538⟩,
  ⟨3266712,3574504⟩,
  ⟨3266672,3574470⟩,
  ⟨3266633,3574435⟩,
  ⟨3266594,3574401⟩,
  ⟨3266555,3574366⟩,
  ⟨3266516,3574332⟩,
  ⟨3266477,3574298⟩,
  ⟨3266438,3574263⟩,
  ⟨3266399,3574229⟩,
  ⟨3266360,3574194⟩,
  ⟨3266321,3574160⟩,
  ⟨3266281,3574126⟩,
  ⟨3266242,3574091⟩,
  ⟨3266203,3574057⟩,
  ⟨3266164,3574022⟩,
  ⟨3266125,3573988⟩,
  ⟨3266086,3573954⟩,
  ⟨3266047,3573919⟩,
  ⟨3266008,3573885⟩,
  ⟨3265969,3573851⟩,
  ⟨3265930,3573816⟩
]

theorem screenA230300Block15200_15232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15200 screenA230300Boundary15232 screenA230300Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15200 screenA230300Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15232_15264 : List CellEndpoint := [
  ⟨3265891,3573782⟩,
  ⟨3265852,3573748⟩,
  ⟨3265813,3573713⟩,
  ⟨3265773,3573679⟩,
  ⟨3265734,3573644⟩,
  ⟨3265695,3573610⟩,
  ⟨3265656,3573576⟩,
  ⟨3265617,3573541⟩,
  ⟨3265578,3573507⟩,
  ⟨3265539,3573473⟩,
  ⟨3265500,3573438⟩,
  ⟨3265461,3573404⟩,
  ⟨3265422,3573370⟩,
  ⟨3265383,3573335⟩,
  ⟨3265344,3573301⟩,
  ⟨3265305,3573267⟩,
  ⟨3265266,3573232⟩,
  ⟨3265227,3573198⟩,
  ⟨3265188,3573164⟩,
  ⟨3265149,3573129⟩,
  ⟨3265110,3573095⟩,
  ⟨3265071,3573061⟩,
  ⟨3265032,3573026⟩,
  ⟨3264993,3572992⟩,
  ⟨3264954,3572958⟩,
  ⟨3264915,3572923⟩,
  ⟨3264875,3572889⟩,
  ⟨3264836,3572855⟩,
  ⟨3264797,3572821⟩,
  ⟨3264758,3572786⟩,
  ⟨3264719,3572752⟩,
  ⟨3264680,3572718⟩
]

theorem screenA230300Block15232_15264 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15232 screenA230300Boundary15264 screenA230300Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15232 screenA230300Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15264_15296 : List CellEndpoint := [
  ⟨3264641,3572683⟩,
  ⟨3264602,3572649⟩,
  ⟨3264563,3572615⟩,
  ⟨3264524,3572580⟩,
  ⟨3264485,3572546⟩,
  ⟨3264446,3572512⟩,
  ⟨3264407,3572478⟩,
  ⟨3264368,3572443⟩,
  ⟨3264329,3572409⟩,
  ⟨3264290,3572375⟩,
  ⟨3264251,3572340⟩,
  ⟨3264212,3572306⟩,
  ⟨3264173,3572272⟩,
  ⟨3264134,3572238⟩,
  ⟨3264095,3572203⟩,
  ⟨3264057,3572169⟩,
  ⟨3264018,3572135⟩,
  ⟨3263979,3572100⟩,
  ⟨3263940,3572066⟩,
  ⟨3263901,3572032⟩,
  ⟨3263862,3571998⟩,
  ⟨3263823,3571963⟩,
  ⟨3263784,3571929⟩,
  ⟨3263745,3571895⟩,
  ⟨3263706,3571861⟩,
  ⟨3263667,3571826⟩,
  ⟨3263628,3571792⟩,
  ⟨3263589,3571758⟩,
  ⟨3263550,3571724⟩,
  ⟨3263511,3571689⟩,
  ⟨3263472,3571655⟩,
  ⟨3263433,3571621⟩
]

theorem screenA230300Block15264_15296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15264 screenA230300Boundary15296 screenA230300Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15264 screenA230300Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15296_15328 : List CellEndpoint := [
  ⟨3263394,3571587⟩,
  ⟨3263355,3571552⟩,
  ⟨3263316,3571518⟩,
  ⟨3263277,3571484⟩,
  ⟨3263238,3571450⟩,
  ⟨3263199,3571416⟩,
  ⟨3263161,3571381⟩,
  ⟨3263122,3571347⟩,
  ⟨3263083,3571313⟩,
  ⟨3263044,3571279⟩,
  ⟨3263005,3571244⟩,
  ⟨3262966,3571210⟩,
  ⟨3262927,3571176⟩,
  ⟨3262888,3571142⟩,
  ⟨3262849,3571108⟩,
  ⟨3262810,3571073⟩,
  ⟨3262771,3571039⟩,
  ⟨3262732,3571005⟩,
  ⟨3262693,3570971⟩,
  ⟨3262655,3570937⟩,
  ⟨3262616,3570902⟩,
  ⟨3262577,3570868⟩,
  ⟨3262538,3570834⟩,
  ⟨3262499,3570800⟩,
  ⟨3262460,3570766⟩,
  ⟨3262421,3570731⟩,
  ⟨3262382,3570697⟩,
  ⟨3262343,3570663⟩,
  ⟨3262304,3570629⟩,
  ⟨3262266,3570595⟩,
  ⟨3262227,3570560⟩,
  ⟨3262188,3570526⟩
]

theorem screenA230300Block15296_15328 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15296 screenA230300Boundary15328 screenA230300Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15296 screenA230300Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows15328_15360 : List CellEndpoint := [
  ⟨3262149,3570492⟩,
  ⟨3262110,3570458⟩,
  ⟨3262071,3570424⟩,
  ⟨3262032,3570390⟩,
  ⟨3261993,3570355⟩,
  ⟨3261955,3570321⟩,
  ⟨3261916,3570287⟩,
  ⟨3261877,3570253⟩,
  ⟨3261838,3570219⟩,
  ⟨3261799,3570185⟩,
  ⟨3261760,3570150⟩,
  ⟨3261721,3570116⟩,
  ⟨3261683,3570082⟩,
  ⟨3261644,3570048⟩,
  ⟨3261605,3570014⟩,
  ⟨3261566,3569980⟩,
  ⟨3261527,3569946⟩,
  ⟨3261488,3569911⟩,
  ⟨3261449,3569877⟩,
  ⟨3261411,3569843⟩,
  ⟨3261372,3569809⟩,
  ⟨3261333,3569775⟩,
  ⟨3261294,3569741⟩,
  ⟨3261255,3569707⟩,
  ⟨3261216,3569672⟩,
  ⟨3261177,3569638⟩,
  ⟨3261139,3569604⟩,
  ⟨3261100,3569570⟩,
  ⟨3261061,3569536⟩,
  ⟨3261022,3569502⟩,
  ⟨3260983,3569468⟩,
  ⟨3260944,3569434⟩
]

theorem screenA230300Block15328_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15328 screenA230300Boundary15360 screenA230300Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 15328 screenA230300Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows14848_14912 : List CellEndpoint := screenA230300Rows14848_14880++screenA230300Rows14880_14912
theorem screenA230300Block14848_14912 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14848 screenA230300Boundary14912 screenA230300Rows14848_14912 :=
  screenA230300Block14848_14880.append screenA230300Block14880_14912

def screenA230300Rows14912_14976 : List CellEndpoint := screenA230300Rows14912_14944++screenA230300Rows14944_14976
theorem screenA230300Block14912_14976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14912 screenA230300Boundary14976 screenA230300Rows14912_14976 :=
  screenA230300Block14912_14944.append screenA230300Block14944_14976

def screenA230300Rows14848_14976 : List CellEndpoint := screenA230300Rows14848_14912++screenA230300Rows14912_14976
theorem screenA230300Block14848_14976 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14848 screenA230300Boundary14976 screenA230300Rows14848_14976 :=
  screenA230300Block14848_14912.append screenA230300Block14912_14976

def screenA230300Rows14976_15040 : List CellEndpoint := screenA230300Rows14976_15008++screenA230300Rows15008_15040
theorem screenA230300Block14976_15040 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14976 screenA230300Boundary15040 screenA230300Rows14976_15040 :=
  screenA230300Block14976_15008.append screenA230300Block15008_15040

def screenA230300Rows15040_15104 : List CellEndpoint := screenA230300Rows15040_15072++screenA230300Rows15072_15104
theorem screenA230300Block15040_15104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15040 screenA230300Boundary15104 screenA230300Rows15040_15104 :=
  screenA230300Block15040_15072.append screenA230300Block15072_15104

def screenA230300Rows14976_15104 : List CellEndpoint := screenA230300Rows14976_15040++screenA230300Rows15040_15104
theorem screenA230300Block14976_15104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14976 screenA230300Boundary15104 screenA230300Rows14976_15104 :=
  screenA230300Block14976_15040.append screenA230300Block15040_15104

def screenA230300Rows14848_15104 : List CellEndpoint := screenA230300Rows14848_14976++screenA230300Rows14976_15104
theorem screenA230300Block14848_15104 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14848 screenA230300Boundary15104 screenA230300Rows14848_15104 :=
  screenA230300Block14848_14976.append screenA230300Block14976_15104

def screenA230300Rows15104_15168 : List CellEndpoint := screenA230300Rows15104_15136++screenA230300Rows15136_15168
theorem screenA230300Block15104_15168 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15104 screenA230300Boundary15168 screenA230300Rows15104_15168 :=
  screenA230300Block15104_15136.append screenA230300Block15136_15168

def screenA230300Rows15168_15232 : List CellEndpoint := screenA230300Rows15168_15200++screenA230300Rows15200_15232
theorem screenA230300Block15168_15232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15168 screenA230300Boundary15232 screenA230300Rows15168_15232 :=
  screenA230300Block15168_15200.append screenA230300Block15200_15232

def screenA230300Rows15104_15232 : List CellEndpoint := screenA230300Rows15104_15168++screenA230300Rows15168_15232
theorem screenA230300Block15104_15232 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15104 screenA230300Boundary15232 screenA230300Rows15104_15232 :=
  screenA230300Block15104_15168.append screenA230300Block15168_15232

def screenA230300Rows15232_15296 : List CellEndpoint := screenA230300Rows15232_15264++screenA230300Rows15264_15296
theorem screenA230300Block15232_15296 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15232 screenA230300Boundary15296 screenA230300Rows15232_15296 :=
  screenA230300Block15232_15264.append screenA230300Block15264_15296

def screenA230300Rows15296_15360 : List CellEndpoint := screenA230300Rows15296_15328++screenA230300Rows15328_15360
theorem screenA230300Block15296_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15296 screenA230300Boundary15360 screenA230300Rows15296_15360 :=
  screenA230300Block15296_15328.append screenA230300Block15328_15360

def screenA230300Rows15232_15360 : List CellEndpoint := screenA230300Rows15232_15296++screenA230300Rows15296_15360
theorem screenA230300Block15232_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15232 screenA230300Boundary15360 screenA230300Rows15232_15360 :=
  screenA230300Block15232_15296.append screenA230300Block15296_15360

def screenA230300Rows15104_15360 : List CellEndpoint := screenA230300Rows15104_15232++screenA230300Rows15232_15360
theorem screenA230300Block15104_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary15104 screenA230300Boundary15360 screenA230300Rows15104_15360 :=
  screenA230300Block15104_15232.append screenA230300Block15232_15360

def screenA230300Rows14848_15360 : List CellEndpoint := screenA230300Rows14848_15104++screenA230300Rows15104_15360
theorem screenA230300Block14848_15360 : GridCertificateBlock screenA230300Parameters screenA230300Boundary14848 screenA230300Boundary15360 screenA230300Rows14848_15360 :=
  screenA230300Block14848_15104.append screenA230300Block15104_15360

end V8.RealModel.ScreenGrid
