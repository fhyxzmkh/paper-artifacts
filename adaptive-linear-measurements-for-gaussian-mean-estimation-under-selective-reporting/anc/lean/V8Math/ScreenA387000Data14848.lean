import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows14848_14880 : List CellEndpoint := [
  ⟨3434506,3729345⟩,
  ⟨3434468,3729311⟩,
  ⟨3434430,3729277⟩,
  ⟨3434391,3729243⟩,
  ⟨3434353,3729209⟩,
  ⟨3434315,3729175⟩,
  ⟨3434277,3729141⟩,
  ⟨3434239,3729107⟩,
  ⟨3434200,3729073⟩,
  ⟨3434162,3729039⟩,
  ⟨3434124,3729005⟩,
  ⟨3434086,3728971⟩,
  ⟨3434047,3728937⟩,
  ⟨3434009,3728903⟩,
  ⟨3433971,3728869⟩,
  ⟨3433933,3728836⟩,
  ⟨3433895,3728802⟩,
  ⟨3433857,3728768⟩,
  ⟨3433818,3728734⟩,
  ⟨3433780,3728700⟩,
  ⟨3433742,3728666⟩,
  ⟨3433704,3728632⟩,
  ⟨3433666,3728598⟩,
  ⟨3433627,3728564⟩,
  ⟨3433589,3728530⟩,
  ⟨3433551,3728497⟩,
  ⟨3433513,3728463⟩,
  ⟨3433475,3728429⟩,
  ⟨3433437,3728395⟩,
  ⟨3433398,3728361⟩,
  ⟨3433360,3728327⟩,
  ⟨3433322,3728293⟩
]

theorem screenA387000Block14848_14880 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14848 screenA387000Boundary14880 screenA387000Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14848 screenA387000Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14880_14912 : List CellEndpoint := [
  ⟨3433284,3728259⟩,
  ⟨3433246,3728225⟩,
  ⟨3433208,3728192⟩,
  ⟨3433169,3728158⟩,
  ⟨3433131,3728124⟩,
  ⟨3433093,3728090⟩,
  ⟨3433055,3728056⟩,
  ⟨3433017,3728022⟩,
  ⟨3432979,3727988⟩,
  ⟨3432941,3727954⟩,
  ⟨3432902,3727921⟩,
  ⟨3432864,3727887⟩,
  ⟨3432826,3727853⟩,
  ⟨3432788,3727819⟩,
  ⟨3432750,3727785⟩,
  ⟨3432712,3727751⟩,
  ⟨3432674,3727718⟩,
  ⟨3432636,3727684⟩,
  ⟨3432597,3727650⟩,
  ⟨3432559,3727616⟩,
  ⟨3432521,3727582⟩,
  ⟨3432483,3727548⟩,
  ⟨3432445,3727514⟩,
  ⟨3432407,3727481⟩,
  ⟨3432369,3727447⟩,
  ⟨3432331,3727413⟩,
  ⟨3432292,3727379⟩,
  ⟨3432254,3727345⟩,
  ⟨3432216,3727311⟩,
  ⟨3432178,3727278⟩,
  ⟨3432140,3727244⟩,
  ⟨3432102,3727210⟩
]

theorem screenA387000Block14880_14912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14880 screenA387000Boundary14912 screenA387000Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14880 screenA387000Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14912_14944 : List CellEndpoint := [
  ⟨3432064,3727176⟩,
  ⟨3432026,3727142⟩,
  ⟨3431988,3727109⟩,
  ⟨3431950,3727075⟩,
  ⟨3431912,3727041⟩,
  ⟨3431873,3727007⟩,
  ⟨3431835,3726973⟩,
  ⟨3431797,3726940⟩,
  ⟨3431759,3726906⟩,
  ⟨3431721,3726872⟩,
  ⟨3431683,3726838⟩,
  ⟨3431645,3726804⟩,
  ⟨3431607,3726771⟩,
  ⟨3431569,3726737⟩,
  ⟨3431531,3726703⟩,
  ⟨3431493,3726669⟩,
  ⟨3431455,3726635⟩,
  ⟨3431417,3726602⟩,
  ⟨3431379,3726568⟩,
  ⟨3431340,3726534⟩,
  ⟨3431302,3726500⟩,
  ⟨3431264,3726467⟩,
  ⟨3431226,3726433⟩,
  ⟨3431188,3726399⟩,
  ⟨3431150,3726365⟩,
  ⟨3431112,3726331⟩,
  ⟨3431074,3726298⟩,
  ⟨3431036,3726264⟩,
  ⟨3430998,3726230⟩,
  ⟨3430960,3726196⟩,
  ⟨3430922,3726163⟩,
  ⟨3430884,3726129⟩
]

theorem screenA387000Block14912_14944 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14912 screenA387000Boundary14944 screenA387000Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14912 screenA387000Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14944_14976 : List CellEndpoint := [
  ⟨3430846,3726095⟩,
  ⟨3430808,3726061⟩,
  ⟨3430770,3726028⟩,
  ⟨3430732,3725994⟩,
  ⟨3430694,3725960⟩,
  ⟨3430656,3725926⟩,
  ⟨3430618,3725893⟩,
  ⟨3430580,3725859⟩,
  ⟨3430542,3725825⟩,
  ⟨3430504,3725791⟩,
  ⟨3430466,3725758⟩,
  ⟨3430428,3725724⟩,
  ⟨3430390,3725690⟩,
  ⟨3430352,3725657⟩,
  ⟨3430314,3725623⟩,
  ⟨3430276,3725589⟩,
  ⟨3430238,3725555⟩,
  ⟨3430200,3725522⟩,
  ⟨3430162,3725488⟩,
  ⟨3430124,3725454⟩,
  ⟨3430086,3725420⟩,
  ⟨3430048,3725387⟩,
  ⟨3430010,3725353⟩,
  ⟨3429972,3725319⟩,
  ⟨3429934,3725286⟩,
  ⟨3429896,3725252⟩,
  ⟨3429858,3725218⟩,
  ⟨3429820,3725185⟩,
  ⟨3429782,3725151⟩,
  ⟨3429744,3725117⟩,
  ⟨3429706,3725083⟩,
  ⟨3429668,3725050⟩
]

theorem screenA387000Block14944_14976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14944 screenA387000Boundary14976 screenA387000Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14944 screenA387000Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14976_15008 : List CellEndpoint := [
  ⟨3429630,3725016⟩,
  ⟨3429592,3724982⟩,
  ⟨3429554,3724949⟩,
  ⟨3429516,3724915⟩,
  ⟨3429478,3724881⟩,
  ⟨3429440,3724848⟩,
  ⟨3429402,3724814⟩,
  ⟨3429364,3724780⟩,
  ⟨3429326,3724747⟩,
  ⟨3429288,3724713⟩,
  ⟨3429250,3724679⟩,
  ⟨3429212,3724646⟩,
  ⟨3429175,3724612⟩,
  ⟨3429137,3724578⟩,
  ⟨3429099,3724545⟩,
  ⟨3429061,3724511⟩,
  ⟨3429023,3724477⟩,
  ⟨3428985,3724444⟩,
  ⟨3428947,3724410⟩,
  ⟨3428909,3724376⟩,
  ⟨3428871,3724343⟩,
  ⟨3428833,3724309⟩,
  ⟨3428795,3724275⟩,
  ⟨3428757,3724242⟩,
  ⟨3428719,3724208⟩,
  ⟨3428681,3724174⟩,
  ⟨3428643,3724141⟩,
  ⟨3428606,3724107⟩,
  ⟨3428568,3724074⟩,
  ⟨3428530,3724040⟩,
  ⟨3428492,3724006⟩,
  ⟨3428454,3723973⟩
]

theorem screenA387000Block14976_15008 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14976 screenA387000Boundary15008 screenA387000Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 14976 screenA387000Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15008_15040 : List CellEndpoint := [
  ⟨3428416,3723939⟩,
  ⟨3428378,3723905⟩,
  ⟨3428340,3723872⟩,
  ⟨3428302,3723838⟩,
  ⟨3428264,3723805⟩,
  ⟨3428226,3723771⟩,
  ⟨3428189,3723737⟩,
  ⟨3428151,3723704⟩,
  ⟨3428113,3723670⟩,
  ⟨3428075,3723637⟩,
  ⟨3428037,3723603⟩,
  ⟨3427999,3723569⟩,
  ⟨3427961,3723536⟩,
  ⟨3427923,3723502⟩,
  ⟨3427885,3723468⟩,
  ⟨3427848,3723435⟩,
  ⟨3427810,3723401⟩,
  ⟨3427772,3723368⟩,
  ⟨3427734,3723334⟩,
  ⟨3427696,3723301⟩,
  ⟨3427658,3723267⟩,
  ⟨3427620,3723233⟩,
  ⟨3427582,3723200⟩,
  ⟨3427545,3723166⟩,
  ⟨3427507,3723133⟩,
  ⟨3427469,3723099⟩,
  ⟨3427431,3723065⟩,
  ⟨3427393,3723032⟩,
  ⟨3427355,3722998⟩,
  ⟨3427317,3722965⟩,
  ⟨3427280,3722931⟩,
  ⟨3427242,3722898⟩
]

theorem screenA387000Block15008_15040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15008 screenA387000Boundary15040 screenA387000Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15008 screenA387000Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15040_15072 : List CellEndpoint := [
  ⟨3427204,3722864⟩,
  ⟨3427166,3722830⟩,
  ⟨3427128,3722797⟩,
  ⟨3427090,3722763⟩,
  ⟨3427053,3722730⟩,
  ⟨3427015,3722696⟩,
  ⟨3426977,3722663⟩,
  ⟨3426939,3722629⟩,
  ⟨3426901,3722596⟩,
  ⟨3426863,3722562⟩,
  ⟨3426826,3722529⟩,
  ⟨3426788,3722495⟩,
  ⟨3426750,3722461⟩,
  ⟨3426712,3722428⟩,
  ⟨3426674,3722394⟩,
  ⟨3426636,3722361⟩,
  ⟨3426599,3722327⟩,
  ⟨3426561,3722294⟩,
  ⟨3426523,3722260⟩,
  ⟨3426485,3722227⟩,
  ⟨3426447,3722193⟩,
  ⟨3426410,3722160⟩,
  ⟨3426372,3722126⟩,
  ⟨3426334,3722093⟩,
  ⟨3426296,3722059⟩,
  ⟨3426258,3722026⟩,
  ⟨3426221,3721992⟩,
  ⟨3426183,3721959⟩,
  ⟨3426145,3721925⟩,
  ⟨3426107,3721892⟩,
  ⟨3426069,3721858⟩,
  ⟨3426032,3721825⟩
]

theorem screenA387000Block15040_15072 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15040 screenA387000Boundary15072 screenA387000Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15040 screenA387000Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15072_15104 : List CellEndpoint := [
  ⟨3425994,3721791⟩,
  ⟨3425956,3721758⟩,
  ⟨3425918,3721724⟩,
  ⟨3425881,3721691⟩,
  ⟨3425843,3721657⟩,
  ⟨3425805,3721624⟩,
  ⟨3425767,3721590⟩,
  ⟨3425729,3721557⟩,
  ⟨3425692,3721523⟩,
  ⟨3425654,3721490⟩,
  ⟨3425616,3721456⟩,
  ⟨3425578,3721423⟩,
  ⟨3425541,3721389⟩,
  ⟨3425503,3721356⟩,
  ⟨3425465,3721322⟩,
  ⟨3425427,3721289⟩,
  ⟨3425390,3721255⟩,
  ⟨3425352,3721222⟩,
  ⟨3425314,3721188⟩,
  ⟨3425276,3721155⟩,
  ⟨3425239,3721121⟩,
  ⟨3425201,3721088⟩,
  ⟨3425163,3721055⟩,
  ⟨3425125,3721021⟩,
  ⟨3425088,3720988⟩,
  ⟨3425050,3720954⟩,
  ⟨3425012,3720921⟩,
  ⟨3424974,3720887⟩,
  ⟨3424937,3720854⟩,
  ⟨3424899,3720820⟩,
  ⟨3424861,3720787⟩,
  ⟨3424823,3720753⟩
]

theorem screenA387000Block15072_15104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15072 screenA387000Boundary15104 screenA387000Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15072 screenA387000Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15104_15136 : List CellEndpoint := [
  ⟨3424786,3720720⟩,
  ⟨3424748,3720687⟩,
  ⟨3424710,3720653⟩,
  ⟨3424673,3720620⟩,
  ⟨3424635,3720586⟩,
  ⟨3424597,3720553⟩,
  ⟨3424559,3720519⟩,
  ⟨3424522,3720486⟩,
  ⟨3424484,3720453⟩,
  ⟨3424446,3720419⟩,
  ⟨3424409,3720386⟩,
  ⟨3424371,3720352⟩,
  ⟨3424333,3720319⟩,
  ⟨3424296,3720286⟩,
  ⟨3424258,3720252⟩,
  ⟨3424220,3720219⟩,
  ⟨3424182,3720185⟩,
  ⟨3424145,3720152⟩,
  ⟨3424107,3720118⟩,
  ⟨3424069,3720085⟩,
  ⟨3424032,3720052⟩,
  ⟨3423994,3720018⟩,
  ⟨3423956,3719985⟩,
  ⟨3423919,3719952⟩,
  ⟨3423881,3719918⟩,
  ⟨3423843,3719885⟩,
  ⟨3423806,3719851⟩,
  ⟨3423768,3719818⟩,
  ⟨3423730,3719785⟩,
  ⟨3423693,3719751⟩,
  ⟨3423655,3719718⟩,
  ⟨3423617,3719684⟩
]

theorem screenA387000Block15104_15136 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15104 screenA387000Boundary15136 screenA387000Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15104 screenA387000Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15136_15168 : List CellEndpoint := [
  ⟨3423580,3719651⟩,
  ⟨3423542,3719618⟩,
  ⟨3423504,3719584⟩,
  ⟨3423467,3719551⟩,
  ⟨3423429,3719518⟩,
  ⟨3423391,3719484⟩,
  ⟨3423354,3719451⟩,
  ⟨3423316,3719417⟩,
  ⟨3423278,3719384⟩,
  ⟨3423241,3719351⟩,
  ⟨3423203,3719317⟩,
  ⟨3423165,3719284⟩,
  ⟨3423128,3719251⟩,
  ⟨3423090,3719217⟩,
  ⟨3423053,3719184⟩,
  ⟨3423015,3719151⟩,
  ⟨3422977,3719117⟩,
  ⟨3422940,3719084⟩,
  ⟨3422902,3719051⟩,
  ⟨3422864,3719017⟩,
  ⟨3422827,3718984⟩,
  ⟨3422789,3718951⟩,
  ⟨3422751,3718917⟩,
  ⟨3422714,3718884⟩,
  ⟨3422676,3718851⟩,
  ⟨3422639,3718817⟩,
  ⟨3422601,3718784⟩,
  ⟨3422563,3718751⟩,
  ⟨3422526,3718717⟩,
  ⟨3422488,3718684⟩,
  ⟨3422451,3718651⟩,
  ⟨3422413,3718617⟩
]

theorem screenA387000Block15136_15168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15136 screenA387000Boundary15168 screenA387000Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15136 screenA387000Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15168_15200 : List CellEndpoint := [
  ⟨3422375,3718584⟩,
  ⟨3422338,3718551⟩,
  ⟨3422300,3718517⟩,
  ⟨3422263,3718484⟩,
  ⟨3422225,3718451⟩,
  ⟨3422187,3718417⟩,
  ⟨3422150,3718384⟩,
  ⟨3422112,3718351⟩,
  ⟨3422075,3718318⟩,
  ⟨3422037,3718284⟩,
  ⟨3421999,3718251⟩,
  ⟨3421962,3718218⟩,
  ⟨3421924,3718184⟩,
  ⟨3421887,3718151⟩,
  ⟨3421849,3718118⟩,
  ⟨3421812,3718085⟩,
  ⟨3421774,3718051⟩,
  ⟨3421736,3718018⟩,
  ⟨3421699,3717985⟩,
  ⟨3421661,3717951⟩,
  ⟨3421624,3717918⟩,
  ⟨3421586,3717885⟩,
  ⟨3421549,3717852⟩,
  ⟨3421511,3717818⟩,
  ⟨3421473,3717785⟩,
  ⟨3421436,3717752⟩,
  ⟨3421398,3717719⟩,
  ⟨3421361,3717685⟩,
  ⟨3421323,3717652⟩,
  ⟨3421286,3717619⟩,
  ⟨3421248,3717586⟩,
  ⟨3421211,3717552⟩
]

theorem screenA387000Block15168_15200 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15168 screenA387000Boundary15200 screenA387000Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15168 screenA387000Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15200_15232 : List CellEndpoint := [
  ⟨3421173,3717519⟩,
  ⟨3421136,3717486⟩,
  ⟨3421098,3717452⟩,
  ⟨3421060,3717419⟩,
  ⟨3421023,3717386⟩,
  ⟨3420985,3717353⟩,
  ⟨3420948,3717320⟩,
  ⟨3420910,3717286⟩,
  ⟨3420873,3717253⟩,
  ⟨3420835,3717220⟩,
  ⟨3420798,3717187⟩,
  ⟨3420760,3717153⟩,
  ⟨3420723,3717120⟩,
  ⟨3420685,3717087⟩,
  ⟨3420648,3717054⟩,
  ⟨3420610,3717020⟩,
  ⟨3420573,3716987⟩,
  ⟨3420535,3716954⟩,
  ⟨3420498,3716921⟩,
  ⟨3420460,3716888⟩,
  ⟨3420423,3716854⟩,
  ⟨3420385,3716821⟩,
  ⟨3420348,3716788⟩,
  ⟨3420310,3716755⟩,
  ⟨3420273,3716722⟩,
  ⟨3420235,3716688⟩,
  ⟨3420198,3716655⟩,
  ⟨3420160,3716622⟩,
  ⟨3420123,3716589⟩,
  ⟨3420085,3716556⟩,
  ⟨3420048,3716522⟩,
  ⟨3420010,3716489⟩
]

theorem screenA387000Block15200_15232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15200 screenA387000Boundary15232 screenA387000Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15200 screenA387000Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15232_15264 : List CellEndpoint := [
  ⟨3419973,3716456⟩,
  ⟨3419935,3716423⟩,
  ⟨3419898,3716390⟩,
  ⟨3419860,3716356⟩,
  ⟨3419823,3716323⟩,
  ⟨3419785,3716290⟩,
  ⟨3419748,3716257⟩,
  ⟨3419710,3716224⟩,
  ⟨3419673,3716190⟩,
  ⟨3419635,3716157⟩,
  ⟨3419598,3716124⟩,
  ⟨3419561,3716091⟩,
  ⟨3419523,3716058⟩,
  ⟨3419486,3716025⟩,
  ⟨3419448,3715991⟩,
  ⟨3419411,3715958⟩,
  ⟨3419373,3715925⟩,
  ⟨3419336,3715892⟩,
  ⟨3419298,3715859⟩,
  ⟨3419261,3715826⟩,
  ⟨3419224,3715792⟩,
  ⟨3419186,3715759⟩,
  ⟨3419149,3715726⟩,
  ⟨3419111,3715693⟩,
  ⟨3419074,3715660⟩,
  ⟨3419036,3715627⟩,
  ⟨3418999,3715594⟩,
  ⟨3418961,3715560⟩,
  ⟨3418924,3715527⟩,
  ⟨3418887,3715494⟩,
  ⟨3418849,3715461⟩,
  ⟨3418812,3715428⟩
]

theorem screenA387000Block15232_15264 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15232 screenA387000Boundary15264 screenA387000Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15232 screenA387000Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15264_15296 : List CellEndpoint := [
  ⟨3418774,3715395⟩,
  ⟨3418737,3715362⟩,
  ⟨3418700,3715329⟩,
  ⟨3418662,3715295⟩,
  ⟨3418625,3715262⟩,
  ⟨3418587,3715229⟩,
  ⟨3418550,3715196⟩,
  ⟨3418512,3715163⟩,
  ⟨3418475,3715130⟩,
  ⟨3418438,3715097⟩,
  ⟨3418400,3715064⟩,
  ⟨3418363,3715031⟩,
  ⟨3418325,3714997⟩,
  ⟨3418288,3714964⟩,
  ⟨3418251,3714931⟩,
  ⟨3418213,3714898⟩,
  ⟨3418176,3714865⟩,
  ⟨3418139,3714832⟩,
  ⟨3418101,3714799⟩,
  ⟨3418064,3714766⟩,
  ⟨3418026,3714733⟩,
  ⟨3417989,3714700⟩,
  ⟨3417952,3714666⟩,
  ⟨3417914,3714633⟩,
  ⟨3417877,3714600⟩,
  ⟨3417839,3714567⟩,
  ⟨3417802,3714534⟩,
  ⟨3417765,3714501⟩,
  ⟨3417727,3714468⟩,
  ⟨3417690,3714435⟩,
  ⟨3417653,3714402⟩,
  ⟨3417615,3714369⟩
]

theorem screenA387000Block15264_15296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15264 screenA387000Boundary15296 screenA387000Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15264 screenA387000Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15296_15328 : List CellEndpoint := [
  ⟨3417578,3714336⟩,
  ⟨3417541,3714303⟩,
  ⟨3417503,3714270⟩,
  ⟨3417466,3714236⟩,
  ⟨3417428,3714203⟩,
  ⟨3417391,3714170⟩,
  ⟨3417354,3714137⟩,
  ⟨3417316,3714104⟩,
  ⟨3417279,3714071⟩,
  ⟨3417242,3714038⟩,
  ⟨3417204,3714005⟩,
  ⟨3417167,3713972⟩,
  ⟨3417130,3713939⟩,
  ⟨3417092,3713906⟩,
  ⟨3417055,3713873⟩,
  ⟨3417018,3713840⟩,
  ⟨3416980,3713807⟩,
  ⟨3416943,3713774⟩,
  ⟨3416906,3713741⟩,
  ⟨3416868,3713708⟩,
  ⟨3416831,3713675⟩,
  ⟨3416794,3713642⟩,
  ⟨3416756,3713609⟩,
  ⟨3416719,3713576⟩,
  ⟨3416682,3713543⟩,
  ⟨3416644,3713510⟩,
  ⟨3416607,3713477⟩,
  ⟨3416570,3713444⟩,
  ⟨3416532,3713410⟩,
  ⟨3416495,3713377⟩,
  ⟨3416458,3713344⟩,
  ⟨3416421,3713311⟩
]

theorem screenA387000Block15296_15328 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15296 screenA387000Boundary15328 screenA387000Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15296 screenA387000Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows15328_15360 : List CellEndpoint := [
  ⟨3416383,3713278⟩,
  ⟨3416346,3713245⟩,
  ⟨3416309,3713212⟩,
  ⟨3416271,3713179⟩,
  ⟨3416234,3713146⟩,
  ⟨3416197,3713113⟩,
  ⟨3416159,3713080⟩,
  ⟨3416122,3713047⟩,
  ⟨3416085,3713014⟩,
  ⟨3416048,3712981⟩,
  ⟨3416010,3712948⟩,
  ⟨3415973,3712915⟩,
  ⟨3415936,3712882⟩,
  ⟨3415898,3712850⟩,
  ⟨3415861,3712817⟩,
  ⟨3415824,3712784⟩,
  ⟨3415787,3712751⟩,
  ⟨3415749,3712718⟩,
  ⟨3415712,3712685⟩,
  ⟨3415675,3712652⟩,
  ⟨3415638,3712619⟩,
  ⟨3415600,3712586⟩,
  ⟨3415563,3712553⟩,
  ⟨3415526,3712520⟩,
  ⟨3415488,3712487⟩,
  ⟨3415451,3712454⟩,
  ⟨3415414,3712421⟩,
  ⟨3415377,3712388⟩,
  ⟨3415339,3712355⟩,
  ⟨3415302,3712322⟩,
  ⟨3415265,3712289⟩,
  ⟨3415228,3712256⟩
]

theorem screenA387000Block15328_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15328 screenA387000Boundary15360 screenA387000Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 15328 screenA387000Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows14848_14912 : List CellEndpoint := screenA387000Rows14848_14880++screenA387000Rows14880_14912
theorem screenA387000Block14848_14912 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14848 screenA387000Boundary14912 screenA387000Rows14848_14912 :=
  screenA387000Block14848_14880.append screenA387000Block14880_14912

def screenA387000Rows14912_14976 : List CellEndpoint := screenA387000Rows14912_14944++screenA387000Rows14944_14976
theorem screenA387000Block14912_14976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14912 screenA387000Boundary14976 screenA387000Rows14912_14976 :=
  screenA387000Block14912_14944.append screenA387000Block14944_14976

def screenA387000Rows14848_14976 : List CellEndpoint := screenA387000Rows14848_14912++screenA387000Rows14912_14976
theorem screenA387000Block14848_14976 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14848 screenA387000Boundary14976 screenA387000Rows14848_14976 :=
  screenA387000Block14848_14912.append screenA387000Block14912_14976

def screenA387000Rows14976_15040 : List CellEndpoint := screenA387000Rows14976_15008++screenA387000Rows15008_15040
theorem screenA387000Block14976_15040 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14976 screenA387000Boundary15040 screenA387000Rows14976_15040 :=
  screenA387000Block14976_15008.append screenA387000Block15008_15040

def screenA387000Rows15040_15104 : List CellEndpoint := screenA387000Rows15040_15072++screenA387000Rows15072_15104
theorem screenA387000Block15040_15104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15040 screenA387000Boundary15104 screenA387000Rows15040_15104 :=
  screenA387000Block15040_15072.append screenA387000Block15072_15104

def screenA387000Rows14976_15104 : List CellEndpoint := screenA387000Rows14976_15040++screenA387000Rows15040_15104
theorem screenA387000Block14976_15104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14976 screenA387000Boundary15104 screenA387000Rows14976_15104 :=
  screenA387000Block14976_15040.append screenA387000Block15040_15104

def screenA387000Rows14848_15104 : List CellEndpoint := screenA387000Rows14848_14976++screenA387000Rows14976_15104
theorem screenA387000Block14848_15104 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14848 screenA387000Boundary15104 screenA387000Rows14848_15104 :=
  screenA387000Block14848_14976.append screenA387000Block14976_15104

def screenA387000Rows15104_15168 : List CellEndpoint := screenA387000Rows15104_15136++screenA387000Rows15136_15168
theorem screenA387000Block15104_15168 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15104 screenA387000Boundary15168 screenA387000Rows15104_15168 :=
  screenA387000Block15104_15136.append screenA387000Block15136_15168

def screenA387000Rows15168_15232 : List CellEndpoint := screenA387000Rows15168_15200++screenA387000Rows15200_15232
theorem screenA387000Block15168_15232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15168 screenA387000Boundary15232 screenA387000Rows15168_15232 :=
  screenA387000Block15168_15200.append screenA387000Block15200_15232

def screenA387000Rows15104_15232 : List CellEndpoint := screenA387000Rows15104_15168++screenA387000Rows15168_15232
theorem screenA387000Block15104_15232 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15104 screenA387000Boundary15232 screenA387000Rows15104_15232 :=
  screenA387000Block15104_15168.append screenA387000Block15168_15232

def screenA387000Rows15232_15296 : List CellEndpoint := screenA387000Rows15232_15264++screenA387000Rows15264_15296
theorem screenA387000Block15232_15296 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15232 screenA387000Boundary15296 screenA387000Rows15232_15296 :=
  screenA387000Block15232_15264.append screenA387000Block15264_15296

def screenA387000Rows15296_15360 : List CellEndpoint := screenA387000Rows15296_15328++screenA387000Rows15328_15360
theorem screenA387000Block15296_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15296 screenA387000Boundary15360 screenA387000Rows15296_15360 :=
  screenA387000Block15296_15328.append screenA387000Block15328_15360

def screenA387000Rows15232_15360 : List CellEndpoint := screenA387000Rows15232_15296++screenA387000Rows15296_15360
theorem screenA387000Block15232_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15232 screenA387000Boundary15360 screenA387000Rows15232_15360 :=
  screenA387000Block15232_15296.append screenA387000Block15296_15360

def screenA387000Rows15104_15360 : List CellEndpoint := screenA387000Rows15104_15232++screenA387000Rows15232_15360
theorem screenA387000Block15104_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary15104 screenA387000Boundary15360 screenA387000Rows15104_15360 :=
  screenA387000Block15104_15232.append screenA387000Block15232_15360

def screenA387000Rows14848_15360 : List CellEndpoint := screenA387000Rows14848_15104++screenA387000Rows15104_15360
theorem screenA387000Block14848_15360 : GridCertificateBlock screenA387000Parameters screenA387000Boundary14848 screenA387000Boundary15360 screenA387000Rows14848_15360 :=
  screenA387000Block14848_15104.append screenA387000Block15104_15360

end V8.RealModel.ScreenGrid
