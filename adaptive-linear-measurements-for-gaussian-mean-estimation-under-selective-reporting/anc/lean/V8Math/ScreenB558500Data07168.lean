import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows07168_07200 : List CellEndpoint := [
  ⟨3913060,4170825⟩,
  ⟨3912993,4170761⟩,
  ⟨3912925,4170697⟩,
  ⟨3912858,4170634⟩,
  ⟨3912790,4170570⟩,
  ⟨3912723,4170507⟩,
  ⟨3912655,4170443⟩,
  ⟨3912588,4170380⟩,
  ⟨3912520,4170316⟩,
  ⟨3912453,4170253⟩,
  ⟨3912385,4170189⟩,
  ⟨3912318,4170126⟩,
  ⟨3912251,4170062⟩,
  ⟨3912183,4169999⟩,
  ⟨3912116,4169935⟩,
  ⟨3912048,4169872⟩,
  ⟨3911981,4169808⟩,
  ⟨3911914,4169745⟩,
  ⟨3911846,4169681⟩,
  ⟨3911779,4169618⟩,
  ⟨3911712,4169555⟩,
  ⟨3911644,4169491⟩,
  ⟨3911577,4169428⟩,
  ⟨3911510,4169364⟩,
  ⟨3911442,4169301⟩,
  ⟨3911375,4169238⟩,
  ⟨3911308,4169174⟩,
  ⟨3911240,4169111⟩,
  ⟨3911173,4169048⟩,
  ⟨3911106,4168984⟩,
  ⟨3911039,4168921⟩,
  ⟨3910971,4168857⟩
]

theorem screenB558500Block07168_07200 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary07200 screenB558500Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7168 screenB558500Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07200_07232 : List CellEndpoint := [
  ⟨3910904,4168794⟩,
  ⟨3910837,4168731⟩,
  ⟨3910770,4168668⟩,
  ⟨3910702,4168604⟩,
  ⟨3910635,4168541⟩,
  ⟨3910568,4168478⟩,
  ⟨3910501,4168414⟩,
  ⟨3910434,4168351⟩,
  ⟨3910366,4168288⟩,
  ⟨3910299,4168225⟩,
  ⟨3910232,4168161⟩,
  ⟨3910165,4168098⟩,
  ⟨3910098,4168035⟩,
  ⟨3910031,4167972⟩,
  ⟨3909963,4167908⟩,
  ⟨3909896,4167845⟩,
  ⟨3909829,4167782⟩,
  ⟨3909762,4167719⟩,
  ⟨3909695,4167656⟩,
  ⟨3909628,4167592⟩,
  ⟨3909561,4167529⟩,
  ⟨3909494,4167466⟩,
  ⟨3909427,4167403⟩,
  ⟨3909359,4167340⟩,
  ⟨3909292,4167277⟩,
  ⟨3909225,4167214⟩,
  ⟨3909158,4167150⟩,
  ⟨3909091,4167087⟩,
  ⟨3909024,4167024⟩,
  ⟨3908957,4166961⟩,
  ⟨3908890,4166898⟩,
  ⟨3908823,4166835⟩
]

theorem screenB558500Block07200_07232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07200 screenB558500Boundary07232 screenB558500Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7200 screenB558500Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07232_07264 : List CellEndpoint := [
  ⟨3908756,4166772⟩,
  ⟨3908689,4166709⟩,
  ⟨3908622,4166646⟩,
  ⟨3908555,4166583⟩,
  ⟨3908488,4166520⟩,
  ⟨3908421,4166457⟩,
  ⟨3908354,4166394⟩,
  ⟨3908288,4166331⟩,
  ⟨3908221,4166268⟩,
  ⟨3908154,4166205⟩,
  ⟨3908087,4166142⟩,
  ⟨3908020,4166079⟩,
  ⟨3907953,4166016⟩,
  ⟨3907886,4165953⟩,
  ⟨3907819,4165890⟩,
  ⟨3907752,4165827⟩,
  ⟨3907685,4165764⟩,
  ⟨3907619,4165701⟩,
  ⟨3907552,4165638⟩,
  ⟨3907485,4165575⟩,
  ⟨3907418,4165512⟩,
  ⟨3907351,4165449⟩,
  ⟨3907284,4165386⟩,
  ⟨3907218,4165323⟩,
  ⟨3907151,4165261⟩,
  ⟨3907084,4165198⟩,
  ⟨3907017,4165135⟩,
  ⟨3906951,4165072⟩,
  ⟨3906884,4165009⟩,
  ⟨3906817,4164946⟩,
  ⟨3906750,4164883⟩,
  ⟨3906683,4164821⟩
]

theorem screenB558500Block07232_07264 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07232 screenB558500Boundary07264 screenB558500Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7232 screenB558500Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07264_07296 : List CellEndpoint := [
  ⟨3906617,4164758⟩,
  ⟨3906550,4164695⟩,
  ⟨3906483,4164632⟩,
  ⟨3906417,4164569⟩,
  ⟨3906350,4164506⟩,
  ⟨3906283,4164444⟩,
  ⟨3906217,4164381⟩,
  ⟨3906150,4164318⟩,
  ⟨3906083,4164255⟩,
  ⟨3906017,4164193⟩,
  ⟨3905950,4164130⟩,
  ⟨3905883,4164067⟩,
  ⟨3905817,4164004⟩,
  ⟨3905750,4163942⟩,
  ⟨3905683,4163879⟩,
  ⟨3905617,4163816⟩,
  ⟨3905550,4163754⟩,
  ⟨3905483,4163691⟩,
  ⟨3905417,4163628⟩,
  ⟨3905350,4163566⟩,
  ⟨3905284,4163503⟩,
  ⟨3905217,4163440⟩,
  ⟨3905151,4163378⟩,
  ⟨3905084,4163315⟩,
  ⟨3905018,4163252⟩,
  ⟨3904951,4163190⟩,
  ⟨3904884,4163127⟩,
  ⟨3904818,4163064⟩,
  ⟨3904751,4163002⟩,
  ⟨3904685,4162939⟩,
  ⟨3904618,4162877⟩,
  ⟨3904552,4162814⟩
]

theorem screenB558500Block07264_07296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07264 screenB558500Boundary07296 screenB558500Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7264 screenB558500Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07296_07328 : List CellEndpoint := [
  ⟨3904485,4162751⟩,
  ⟨3904419,4162689⟩,
  ⟨3904353,4162626⟩,
  ⟨3904286,4162564⟩,
  ⟨3904220,4162501⟩,
  ⟨3904153,4162439⟩,
  ⟨3904087,4162376⟩,
  ⟨3904020,4162314⟩,
  ⟨3903954,4162251⟩,
  ⟨3903887,4162189⟩,
  ⟨3903821,4162126⟩,
  ⟨3903755,4162064⟩,
  ⟨3903688,4162001⟩,
  ⟨3903622,4161939⟩,
  ⟨3903556,4161876⟩,
  ⟨3903489,4161814⟩,
  ⟨3903423,4161751⟩,
  ⟨3903357,4161689⟩,
  ⟨3903290,4161626⟩,
  ⟨3903224,4161564⟩,
  ⟨3903158,4161502⟩,
  ⟨3903091,4161439⟩,
  ⟨3903025,4161377⟩,
  ⟨3902959,4161314⟩,
  ⟨3902892,4161252⟩,
  ⟨3902826,4161190⟩,
  ⟨3902760,4161127⟩,
  ⟨3902693,4161065⟩,
  ⟨3902627,4161003⟩,
  ⟨3902561,4160940⟩,
  ⟨3902495,4160878⟩,
  ⟨3902429,4160815⟩
]

theorem screenB558500Block07296_07328 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07296 screenB558500Boundary07328 screenB558500Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7296 screenB558500Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07328_07360 : List CellEndpoint := [
  ⟨3902362,4160753⟩,
  ⟨3902296,4160691⟩,
  ⟨3902230,4160629⟩,
  ⟨3902164,4160566⟩,
  ⟨3902097,4160504⟩,
  ⟨3902031,4160442⟩,
  ⟨3901965,4160379⟩,
  ⟨3901899,4160317⟩,
  ⟨3901833,4160255⟩,
  ⟨3901767,4160193⟩,
  ⟨3901700,4160130⟩,
  ⟨3901634,4160068⟩,
  ⟨3901568,4160006⟩,
  ⟨3901502,4159944⟩,
  ⟨3901436,4159881⟩,
  ⟨3901370,4159819⟩,
  ⟨3901304,4159757⟩,
  ⟨3901238,4159695⟩,
  ⟨3901172,4159633⟩,
  ⟨3901105,4159570⟩,
  ⟨3901039,4159508⟩,
  ⟨3900973,4159446⟩,
  ⟨3900907,4159384⟩,
  ⟨3900841,4159322⟩,
  ⟨3900775,4159260⟩,
  ⟨3900709,4159197⟩,
  ⟨3900643,4159135⟩,
  ⟨3900577,4159073⟩,
  ⟨3900511,4159011⟩,
  ⟨3900445,4158949⟩,
  ⟨3900379,4158887⟩,
  ⟨3900313,4158825⟩
]

theorem screenB558500Block07328_07360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07328 screenB558500Boundary07360 screenB558500Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7328 screenB558500Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07360_07392 : List CellEndpoint := [
  ⟨3900247,4158763⟩,
  ⟨3900181,4158701⟩,
  ⟨3900115,4158639⟩,
  ⟨3900049,4158576⟩,
  ⟨3899983,4158514⟩,
  ⟨3899917,4158452⟩,
  ⟨3899851,4158390⟩,
  ⟨3899785,4158328⟩,
  ⟨3899720,4158266⟩,
  ⟨3899654,4158204⟩,
  ⟨3899588,4158142⟩,
  ⟨3899522,4158080⟩,
  ⟨3899456,4158018⟩,
  ⟨3899390,4157956⟩,
  ⟨3899324,4157894⟩,
  ⟨3899258,4157832⟩,
  ⟨3899193,4157770⟩,
  ⟨3899127,4157708⟩,
  ⟨3899061,4157646⟩,
  ⟨3898995,4157584⟩,
  ⟨3898929,4157523⟩,
  ⟨3898863,4157461⟩,
  ⟨3898798,4157399⟩,
  ⟨3898732,4157337⟩,
  ⟨3898666,4157275⟩,
  ⟨3898600,4157213⟩,
  ⟨3898534,4157151⟩,
  ⟨3898469,4157089⟩,
  ⟨3898403,4157027⟩,
  ⟨3898337,4156965⟩,
  ⟨3898271,4156904⟩,
  ⟨3898206,4156842⟩
]

theorem screenB558500Block07360_07392 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07360 screenB558500Boundary07392 screenB558500Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7360 screenB558500Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07392_07424 : List CellEndpoint := [
  ⟨3898140,4156780⟩,
  ⟨3898074,4156718⟩,
  ⟨3898008,4156656⟩,
  ⟨3897943,4156594⟩,
  ⟨3897877,4156533⟩,
  ⟨3897811,4156471⟩,
  ⟨3897746,4156409⟩,
  ⟨3897680,4156347⟩,
  ⟨3897614,4156285⟩,
  ⟨3897549,4156224⟩,
  ⟨3897483,4156162⟩,
  ⟨3897417,4156100⟩,
  ⟨3897352,4156038⟩,
  ⟨3897286,4155977⟩,
  ⟨3897220,4155915⟩,
  ⟨3897155,4155853⟩,
  ⟨3897089,4155791⟩,
  ⟨3897024,4155730⟩,
  ⟨3896958,4155668⟩,
  ⟨3896892,4155606⟩,
  ⟨3896827,4155545⟩,
  ⟨3896761,4155483⟩,
  ⟨3896696,4155421⟩,
  ⟨3896630,4155360⟩,
  ⟨3896565,4155298⟩,
  ⟨3896499,4155236⟩,
  ⟨3896434,4155175⟩,
  ⟨3896368,4155113⟩,
  ⟨3896303,4155051⟩,
  ⟨3896237,4154990⟩,
  ⟨3896172,4154928⟩,
  ⟨3896106,4154867⟩
]

theorem screenB558500Block07392_07424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07392 screenB558500Boundary07424 screenB558500Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7392 screenB558500Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07424_07456 : List CellEndpoint := [
  ⟨3896041,4154805⟩,
  ⟨3895975,4154743⟩,
  ⟨3895910,4154682⟩,
  ⟨3895844,4154620⟩,
  ⟨3895779,4154559⟩,
  ⟨3895713,4154497⟩,
  ⟨3895648,4154435⟩,
  ⟨3895582,4154374⟩,
  ⟨3895517,4154312⟩,
  ⟨3895452,4154251⟩,
  ⟨3895386,4154189⟩,
  ⟨3895321,4154128⟩,
  ⟨3895255,4154066⟩,
  ⟨3895190,4154005⟩,
  ⟨3895125,4153943⟩,
  ⟨3895059,4153882⟩,
  ⟨3894994,4153820⟩,
  ⟨3894929,4153759⟩,
  ⟨3894863,4153697⟩,
  ⟨3894798,4153636⟩,
  ⟨3894733,4153574⟩,
  ⟨3894667,4153513⟩,
  ⟨3894602,4153452⟩,
  ⟨3894537,4153390⟩,
  ⟨3894471,4153329⟩,
  ⟨3894406,4153267⟩,
  ⟨3894341,4153206⟩,
  ⟨3894275,4153144⟩,
  ⟨3894210,4153083⟩,
  ⟨3894145,4153022⟩,
  ⟨3894080,4152960⟩,
  ⟨3894014,4152899⟩
]

theorem screenB558500Block07424_07456 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07424 screenB558500Boundary07456 screenB558500Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7424 screenB558500Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07456_07488 : List CellEndpoint := [
  ⟨3893949,4152838⟩,
  ⟨3893884,4152776⟩,
  ⟨3893819,4152715⟩,
  ⟨3893754,4152654⟩,
  ⟨3893688,4152592⟩,
  ⟨3893623,4152531⟩,
  ⟨3893558,4152470⟩,
  ⟨3893493,4152408⟩,
  ⟨3893428,4152347⟩,
  ⟨3893362,4152286⟩,
  ⟨3893297,4152224⟩,
  ⟨3893232,4152163⟩,
  ⟨3893167,4152102⟩,
  ⟨3893102,4152041⟩,
  ⟨3893037,4151979⟩,
  ⟨3892972,4151918⟩,
  ⟨3892906,4151857⟩,
  ⟨3892841,4151796⟩,
  ⟨3892776,4151734⟩,
  ⟨3892711,4151673⟩,
  ⟨3892646,4151612⟩,
  ⟨3892581,4151551⟩,
  ⟨3892516,4151489⟩,
  ⟨3892451,4151428⟩,
  ⟨3892386,4151367⟩,
  ⟨3892321,4151306⟩,
  ⟨3892256,4151245⟩,
  ⟨3892191,4151184⟩,
  ⟨3892126,4151122⟩,
  ⟨3892061,4151061⟩,
  ⟨3891996,4151000⟩,
  ⟨3891931,4150939⟩
]

theorem screenB558500Block07456_07488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07456 screenB558500Boundary07488 screenB558500Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7456 screenB558500Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07488_07520 : List CellEndpoint := [
  ⟨3891866,4150878⟩,
  ⟨3891801,4150817⟩,
  ⟨3891736,4150756⟩,
  ⟨3891671,4150694⟩,
  ⟨3891606,4150633⟩,
  ⟨3891541,4150572⟩,
  ⟨3891476,4150511⟩,
  ⟨3891411,4150450⟩,
  ⟨3891346,4150389⟩,
  ⟨3891281,4150328⟩,
  ⟨3891216,4150267⟩,
  ⟨3891151,4150206⟩,
  ⟨3891086,4150145⟩,
  ⟨3891021,4150084⟩,
  ⟨3890956,4150023⟩,
  ⟨3890891,4149962⟩,
  ⟨3890827,4149901⟩,
  ⟨3890762,4149840⟩,
  ⟨3890697,4149779⟩,
  ⟨3890632,4149718⟩,
  ⟨3890567,4149657⟩,
  ⟨3890502,4149596⟩,
  ⟨3890437,4149535⟩,
  ⟨3890373,4149474⟩,
  ⟨3890308,4149413⟩,
  ⟨3890243,4149352⟩,
  ⟨3890178,4149291⟩,
  ⟨3890113,4149230⟩,
  ⟨3890049,4149169⟩,
  ⟨3889984,4149108⟩,
  ⟨3889919,4149047⟩,
  ⟨3889854,4148986⟩
]

theorem screenB558500Block07488_07520 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07488 screenB558500Boundary07520 screenB558500Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7488 screenB558500Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07520_07552 : List CellEndpoint := [
  ⟨3889789,4148926⟩,
  ⟨3889725,4148865⟩,
  ⟨3889660,4148804⟩,
  ⟨3889595,4148743⟩,
  ⟨3889530,4148682⟩,
  ⟨3889466,4148621⟩,
  ⟨3889401,4148560⟩,
  ⟨3889336,4148500⟩,
  ⟨3889272,4148439⟩,
  ⟨3889207,4148378⟩,
  ⟨3889142,4148317⟩,
  ⟨3889078,4148256⟩,
  ⟨3889013,4148195⟩,
  ⟨3888948,4148135⟩,
  ⟨3888884,4148074⟩,
  ⟨3888819,4148013⟩,
  ⟨3888754,4147952⟩,
  ⟨3888690,4147891⟩,
  ⟨3888625,4147831⟩,
  ⟨3888560,4147770⟩,
  ⟨3888496,4147709⟩,
  ⟨3888431,4147648⟩,
  ⟨3888367,4147588⟩,
  ⟨3888302,4147527⟩,
  ⟨3888237,4147466⟩,
  ⟨3888173,4147406⟩,
  ⟨3888108,4147345⟩,
  ⟨3888044,4147284⟩,
  ⟨3887979,4147223⟩,
  ⟨3887915,4147163⟩,
  ⟨3887850,4147102⟩,
  ⟨3887786,4147041⟩
]

theorem screenB558500Block07520_07552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07520 screenB558500Boundary07552 screenB558500Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7520 screenB558500Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07552_07584 : List CellEndpoint := [
  ⟨3887721,4146981⟩,
  ⟨3887657,4146920⟩,
  ⟨3887592,4146859⟩,
  ⟨3887528,4146799⟩,
  ⟨3887463,4146738⟩,
  ⟨3887399,4146678⟩,
  ⟨3887334,4146617⟩,
  ⟨3887270,4146556⟩,
  ⟨3887205,4146496⟩,
  ⟨3887141,4146435⟩,
  ⟨3887076,4146375⟩,
  ⟨3887012,4146314⟩,
  ⟨3886947,4146253⟩,
  ⟨3886883,4146193⟩,
  ⟨3886819,4146132⟩,
  ⟨3886754,4146072⟩,
  ⟨3886690,4146011⟩,
  ⟨3886625,4145951⟩,
  ⟨3886561,4145890⟩,
  ⟨3886497,4145830⟩,
  ⟨3886432,4145769⟩,
  ⟨3886368,4145709⟩,
  ⟨3886304,4145648⟩,
  ⟨3886239,4145588⟩,
  ⟨3886175,4145527⟩,
  ⟨3886110,4145467⟩,
  ⟨3886046,4145406⟩,
  ⟨3885982,4145346⟩,
  ⟨3885918,4145285⟩,
  ⟨3885853,4145225⟩,
  ⟨3885789,4145164⟩,
  ⟨3885725,4145104⟩
]

theorem screenB558500Block07552_07584 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07552 screenB558500Boundary07584 screenB558500Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7552 screenB558500Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07584_07616 : List CellEndpoint := [
  ⟨3885660,4145043⟩,
  ⟨3885596,4144983⟩,
  ⟨3885532,4144923⟩,
  ⟨3885468,4144862⟩,
  ⟨3885403,4144802⟩,
  ⟨3885339,4144741⟩,
  ⟨3885275,4144681⟩,
  ⟨3885211,4144621⟩,
  ⟨3885146,4144560⟩,
  ⟨3885082,4144500⟩,
  ⟨3885018,4144439⟩,
  ⟨3884954,4144379⟩,
  ⟨3884890,4144319⟩,
  ⟨3884825,4144258⟩,
  ⟨3884761,4144198⟩,
  ⟨3884697,4144138⟩,
  ⟨3884633,4144077⟩,
  ⟨3884569,4144017⟩,
  ⟨3884504,4143957⟩,
  ⟨3884440,4143897⟩,
  ⟨3884376,4143836⟩,
  ⟨3884312,4143776⟩,
  ⟨3884248,4143716⟩,
  ⟨3884184,4143655⟩,
  ⟨3884120,4143595⟩,
  ⟨3884056,4143535⟩,
  ⟨3883991,4143475⟩,
  ⟨3883927,4143414⟩,
  ⟨3883863,4143354⟩,
  ⟨3883799,4143294⟩,
  ⟨3883735,4143234⟩,
  ⟨3883671,4143174⟩
]

theorem screenB558500Block07584_07616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07584 screenB558500Boundary07616 screenB558500Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7584 screenB558500Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07616_07648 : List CellEndpoint := [
  ⟨3883607,4143113⟩,
  ⟨3883543,4143053⟩,
  ⟨3883479,4142993⟩,
  ⟨3883415,4142933⟩,
  ⟨3883351,4142873⟩,
  ⟨3883287,4142812⟩,
  ⟨3883223,4142752⟩,
  ⟨3883159,4142692⟩,
  ⟨3883095,4142632⟩,
  ⟨3883031,4142572⟩,
  ⟨3882967,4142512⟩,
  ⟨3882903,4142452⟩,
  ⟨3882839,4142391⟩,
  ⟨3882775,4142331⟩,
  ⟨3882711,4142271⟩,
  ⟨3882647,4142211⟩,
  ⟨3882583,4142151⟩,
  ⟨3882519,4142091⟩,
  ⟨3882455,4142031⟩,
  ⟨3882391,4141971⟩,
  ⟨3882327,4141911⟩,
  ⟨3882264,4141851⟩,
  ⟨3882200,4141791⟩,
  ⟨3882136,4141731⟩,
  ⟨3882072,4141671⟩,
  ⟨3882008,4141611⟩,
  ⟨3881944,4141551⟩,
  ⟨3881880,4141491⟩,
  ⟨3881816,4141431⟩,
  ⟨3881753,4141371⟩,
  ⟨3881689,4141311⟩,
  ⟨3881625,4141251⟩
]

theorem screenB558500Block07616_07648 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07616 screenB558500Boundary07648 screenB558500Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7616 screenB558500Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07648_07680 : List CellEndpoint := [
  ⟨3881561,4141191⟩,
  ⟨3881497,4141131⟩,
  ⟨3881434,4141071⟩,
  ⟨3881370,4141011⟩,
  ⟨3881306,4140951⟩,
  ⟨3881242,4140891⟩,
  ⟨3881178,4140831⟩,
  ⟨3881115,4140771⟩,
  ⟨3881051,4140711⟩,
  ⟨3880987,4140651⟩,
  ⟨3880923,4140591⟩,
  ⟨3880860,4140531⟩,
  ⟨3880796,4140471⟩,
  ⟨3880732,4140412⟩,
  ⟨3880668,4140352⟩,
  ⟨3880605,4140292⟩,
  ⟨3880541,4140232⟩,
  ⟨3880477,4140172⟩,
  ⟨3880414,4140112⟩,
  ⟨3880350,4140052⟩,
  ⟨3880286,4139993⟩,
  ⟨3880223,4139933⟩,
  ⟨3880159,4139873⟩,
  ⟨3880095,4139813⟩,
  ⟨3880032,4139753⟩,
  ⟨3879968,4139693⟩,
  ⟨3879904,4139634⟩,
  ⟨3879841,4139574⟩,
  ⟨3879777,4139514⟩,
  ⟨3879713,4139454⟩,
  ⟨3879650,4139395⟩,
  ⟨3879586,4139335⟩
]

theorem screenB558500Block07648_07680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07648 screenB558500Boundary07680 screenB558500Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7648 screenB558500Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07680_07712 : List CellEndpoint := [
  ⟨3879523,4139275⟩,
  ⟨3879459,4139215⟩,
  ⟨3879395,4139156⟩,
  ⟨3879332,4139096⟩,
  ⟨3879268,4139036⟩,
  ⟨3879205,4138976⟩,
  ⟨3879141,4138917⟩,
  ⟨3879078,4138857⟩,
  ⟨3879014,4138797⟩,
  ⟨3878951,4138738⟩,
  ⟨3878887,4138678⟩,
  ⟨3878824,4138618⟩,
  ⟨3878760,4138559⟩,
  ⟨3878697,4138499⟩,
  ⟨3878633,4138439⟩,
  ⟨3878570,4138380⟩,
  ⟨3878506,4138320⟩,
  ⟨3878443,4138260⟩,
  ⟨3878379,4138201⟩,
  ⟨3878316,4138141⟩,
  ⟨3878252,4138081⟩,
  ⟨3878189,4138022⟩,
  ⟨3878125,4137962⟩,
  ⟨3878062,4137903⟩,
  ⟨3877999,4137843⟩,
  ⟨3877935,4137784⟩,
  ⟨3877872,4137724⟩,
  ⟨3877808,4137664⟩,
  ⟨3877745,4137605⟩,
  ⟨3877682,4137545⟩,
  ⟨3877618,4137486⟩,
  ⟨3877555,4137426⟩
]

theorem screenB558500Block07680_07712 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07680 screenB558500Boundary07712 screenB558500Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7680 screenB558500Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07712_07744 : List CellEndpoint := [
  ⟨3877491,4137367⟩,
  ⟨3877428,4137307⟩,
  ⟨3877365,4137248⟩,
  ⟨3877301,4137188⟩,
  ⟨3877238,4137129⟩,
  ⟨3877175,4137069⟩,
  ⟨3877111,4137010⟩,
  ⟨3877048,4136950⟩,
  ⟨3876985,4136891⟩,
  ⟨3876922,4136831⟩,
  ⟨3876858,4136772⟩,
  ⟨3876795,4136712⟩,
  ⟨3876732,4136653⟩,
  ⟨3876668,4136593⟩,
  ⟨3876605,4136534⟩,
  ⟨3876542,4136475⟩,
  ⟨3876479,4136415⟩,
  ⟨3876415,4136356⟩,
  ⟨3876352,4136296⟩,
  ⟨3876289,4136237⟩,
  ⟨3876226,4136178⟩,
  ⟨3876162,4136118⟩,
  ⟨3876099,4136059⟩,
  ⟨3876036,4135999⟩,
  ⟨3875973,4135940⟩,
  ⟨3875910,4135881⟩,
  ⟨3875846,4135821⟩,
  ⟨3875783,4135762⟩,
  ⟨3875720,4135703⟩,
  ⟨3875657,4135643⟩,
  ⟨3875594,4135584⟩,
  ⟨3875531,4135525⟩
]

theorem screenB558500Block07712_07744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07712 screenB558500Boundary07744 screenB558500Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7712 screenB558500Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07744_07776 : List CellEndpoint := [
  ⟨3875468,4135465⟩,
  ⟨3875404,4135406⟩,
  ⟨3875341,4135347⟩,
  ⟨3875278,4135288⟩,
  ⟨3875215,4135228⟩,
  ⟨3875152,4135169⟩,
  ⟨3875089,4135110⟩,
  ⟨3875026,4135050⟩,
  ⟨3874963,4134991⟩,
  ⟨3874900,4134932⟩,
  ⟨3874837,4134873⟩,
  ⟨3874773,4134813⟩,
  ⟨3874710,4134754⟩,
  ⟨3874647,4134695⟩,
  ⟨3874584,4134636⟩,
  ⟨3874521,4134577⟩,
  ⟨3874458,4134517⟩,
  ⟨3874395,4134458⟩,
  ⟨3874332,4134399⟩,
  ⟨3874269,4134340⟩,
  ⟨3874206,4134281⟩,
  ⟨3874143,4134222⟩,
  ⟨3874080,4134162⟩,
  ⟨3874017,4134103⟩,
  ⟨3873954,4134044⟩,
  ⟨3873891,4133985⟩,
  ⟨3873828,4133926⟩,
  ⟨3873765,4133867⟩,
  ⟨3873703,4133808⟩,
  ⟨3873640,4133748⟩,
  ⟨3873577,4133689⟩,
  ⟨3873514,4133630⟩
]

theorem screenB558500Block07744_07776 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07744 screenB558500Boundary07776 screenB558500Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7744 screenB558500Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07776_07808 : List CellEndpoint := [
  ⟨3873451,4133571⟩,
  ⟨3873388,4133512⟩,
  ⟨3873325,4133453⟩,
  ⟨3873262,4133394⟩,
  ⟨3873199,4133335⟩,
  ⟨3873136,4133276⟩,
  ⟨3873074,4133217⟩,
  ⟨3873011,4133158⟩,
  ⟨3872948,4133099⟩,
  ⟨3872885,4133040⟩,
  ⟨3872822,4132981⟩,
  ⟨3872759,4132922⟩,
  ⟨3872696,4132863⟩,
  ⟨3872634,4132804⟩,
  ⟨3872571,4132745⟩,
  ⟨3872508,4132686⟩,
  ⟨3872445,4132627⟩,
  ⟨3872382,4132568⟩,
  ⟨3872320,4132509⟩,
  ⟨3872257,4132450⟩,
  ⟨3872194,4132391⟩,
  ⟨3872131,4132332⟩,
  ⟨3872068,4132273⟩,
  ⟨3872006,4132214⟩,
  ⟨3871943,4132155⟩,
  ⟨3871880,4132096⟩,
  ⟨3871817,4132037⟩,
  ⟨3871755,4131978⟩,
  ⟨3871692,4131919⟩,
  ⟨3871629,4131861⟩,
  ⟨3871567,4131802⟩,
  ⟨3871504,4131743⟩
]

theorem screenB558500Block07776_07808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07776 screenB558500Boundary07808 screenB558500Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7776 screenB558500Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07808_07840 : List CellEndpoint := [
  ⟨3871441,4131684⟩,
  ⟨3871379,4131625⟩,
  ⟨3871316,4131566⟩,
  ⟨3871253,4131507⟩,
  ⟨3871191,4131449⟩,
  ⟨3871128,4131390⟩,
  ⟨3871065,4131331⟩,
  ⟨3871003,4131272⟩,
  ⟨3870940,4131213⟩,
  ⟨3870877,4131154⟩,
  ⟨3870815,4131096⟩,
  ⟨3870752,4131037⟩,
  ⟨3870689,4130978⟩,
  ⟨3870627,4130919⟩,
  ⟨3870564,4130860⟩,
  ⟨3870502,4130802⟩,
  ⟨3870439,4130743⟩,
  ⟨3870376,4130684⟩,
  ⟨3870314,4130625⟩,
  ⟨3870251,4130567⟩,
  ⟨3870189,4130508⟩,
  ⟨3870126,4130449⟩,
  ⟨3870064,4130391⟩,
  ⟨3870001,4130332⟩,
  ⟨3869939,4130273⟩,
  ⟨3869876,4130214⟩,
  ⟨3869814,4130156⟩,
  ⟨3869751,4130097⟩,
  ⟨3869689,4130038⟩,
  ⟨3869626,4129980⟩,
  ⟨3869564,4129921⟩,
  ⟨3869501,4129862⟩
]

theorem screenB558500Block07808_07840 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07808 screenB558500Boundary07840 screenB558500Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7808 screenB558500Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07840_07872 : List CellEndpoint := [
  ⟨3869439,4129804⟩,
  ⟨3869376,4129745⟩,
  ⟨3869314,4129686⟩,
  ⟨3869251,4129628⟩,
  ⟨3869189,4129569⟩,
  ⟨3869126,4129511⟩,
  ⟨3869064,4129452⟩,
  ⟨3869002,4129393⟩,
  ⟨3868939,4129335⟩,
  ⟨3868877,4129276⟩,
  ⟨3868814,4129218⟩,
  ⟨3868752,4129159⟩,
  ⟨3868689,4129100⟩,
  ⟨3868627,4129042⟩,
  ⟨3868565,4128983⟩,
  ⟨3868502,4128925⟩,
  ⟨3868440,4128866⟩,
  ⟨3868378,4128808⟩,
  ⟨3868315,4128749⟩,
  ⟨3868253,4128691⟩,
  ⟨3868191,4128632⟩,
  ⟨3868128,4128573⟩,
  ⟨3868066,4128515⟩,
  ⟨3868004,4128456⟩,
  ⟨3867941,4128398⟩,
  ⟨3867879,4128339⟩,
  ⟨3867817,4128281⟩,
  ⟨3867754,4128223⟩,
  ⟨3867692,4128164⟩,
  ⟨3867630,4128106⟩,
  ⟨3867568,4128047⟩,
  ⟨3867505,4127989⟩
]

theorem screenB558500Block07840_07872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07840 screenB558500Boundary07872 screenB558500Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7840 screenB558500Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07872_07904 : List CellEndpoint := [
  ⟨3867443,4127930⟩,
  ⟨3867381,4127872⟩,
  ⟨3867319,4127813⟩,
  ⟨3867256,4127755⟩,
  ⟨3867194,4127697⟩,
  ⟨3867132,4127638⟩,
  ⟨3867070,4127580⟩,
  ⟨3867008,4127521⟩,
  ⟨3866945,4127463⟩,
  ⟨3866883,4127405⟩,
  ⟨3866821,4127346⟩,
  ⟨3866759,4127288⟩,
  ⟨3866697,4127230⟩,
  ⟨3866634,4127171⟩,
  ⟨3866572,4127113⟩,
  ⟨3866510,4127054⟩,
  ⟨3866448,4126996⟩,
  ⟨3866386,4126938⟩,
  ⟨3866324,4126880⟩,
  ⟨3866262,4126821⟩,
  ⟨3866199,4126763⟩,
  ⟨3866137,4126705⟩,
  ⟨3866075,4126646⟩,
  ⟨3866013,4126588⟩,
  ⟨3865951,4126530⟩,
  ⟨3865889,4126471⟩,
  ⟨3865827,4126413⟩,
  ⟨3865765,4126355⟩,
  ⟨3865703,4126297⟩,
  ⟨3865641,4126238⟩,
  ⟨3865579,4126180⟩,
  ⟨3865517,4126122⟩
]

theorem screenB558500Block07872_07904 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07872 screenB558500Boundary07904 screenB558500Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7872 screenB558500Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07904_07936 : List CellEndpoint := [
  ⟨3865455,4126064⟩,
  ⟨3865393,4126005⟩,
  ⟨3865331,4125947⟩,
  ⟨3865269,4125889⟩,
  ⟨3865207,4125831⟩,
  ⟨3865145,4125773⟩,
  ⟨3865083,4125714⟩,
  ⟨3865021,4125656⟩,
  ⟨3864959,4125598⟩,
  ⟨3864897,4125540⟩,
  ⟨3864835,4125482⟩,
  ⟨3864773,4125424⟩,
  ⟨3864711,4125366⟩,
  ⟨3864649,4125307⟩,
  ⟨3864587,4125249⟩,
  ⟨3864525,4125191⟩,
  ⟨3864463,4125133⟩,
  ⟨3864401,4125075⟩,
  ⟨3864339,4125017⟩,
  ⟨3864277,4124959⟩,
  ⟨3864215,4124901⟩,
  ⟨3864153,4124842⟩,
  ⟨3864091,4124784⟩,
  ⟨3864030,4124726⟩,
  ⟨3863968,4124668⟩,
  ⟨3863906,4124610⟩,
  ⟨3863844,4124552⟩,
  ⟨3863782,4124494⟩,
  ⟨3863720,4124436⟩,
  ⟨3863658,4124378⟩,
  ⟨3863596,4124320⟩,
  ⟨3863535,4124262⟩
]

theorem screenB558500Block07904_07936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07904 screenB558500Boundary07936 screenB558500Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7904 screenB558500Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07936_07968 : List CellEndpoint := [
  ⟨3863473,4124204⟩,
  ⟨3863411,4124146⟩,
  ⟨3863349,4124088⟩,
  ⟨3863287,4124030⟩,
  ⟨3863226,4123972⟩,
  ⟨3863164,4123914⟩,
  ⟨3863102,4123856⟩,
  ⟨3863040,4123798⟩,
  ⟨3862978,4123740⟩,
  ⟨3862917,4123682⟩,
  ⟨3862855,4123624⟩,
  ⟨3862793,4123566⟩,
  ⟨3862731,4123508⟩,
  ⟨3862670,4123450⟩,
  ⟨3862608,4123392⟩,
  ⟨3862546,4123334⟩,
  ⟨3862485,4123277⟩,
  ⟨3862423,4123219⟩,
  ⟨3862361,4123161⟩,
  ⟨3862299,4123103⟩,
  ⟨3862238,4123045⟩,
  ⟨3862176,4122987⟩,
  ⟨3862114,4122929⟩,
  ⟨3862053,4122871⟩,
  ⟨3861991,4122814⟩,
  ⟨3861929,4122756⟩,
  ⟨3861868,4122698⟩,
  ⟨3861806,4122640⟩,
  ⟨3861744,4122582⟩,
  ⟨3861683,4122524⟩,
  ⟨3861621,4122467⟩,
  ⟨3861560,4122409⟩
]

theorem screenB558500Block07936_07968 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07936 screenB558500Boundary07968 screenB558500Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7936 screenB558500Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07968_08000 : List CellEndpoint := [
  ⟨3861498,4122351⟩,
  ⟨3861436,4122293⟩,
  ⟨3861375,4122235⟩,
  ⟨3861313,4122177⟩,
  ⟨3861252,4122120⟩,
  ⟨3861190,4122062⟩,
  ⟨3861128,4122004⟩,
  ⟨3861067,4121946⟩,
  ⟨3861005,4121889⟩,
  ⟨3860944,4121831⟩,
  ⟨3860882,4121773⟩,
  ⟨3860821,4121715⟩,
  ⟨3860759,4121658⟩,
  ⟨3860698,4121600⟩,
  ⟨3860636,4121542⟩,
  ⟨3860575,4121485⟩,
  ⟨3860513,4121427⟩,
  ⟨3860452,4121369⟩,
  ⟨3860390,4121311⟩,
  ⟨3860329,4121254⟩,
  ⟨3860267,4121196⟩,
  ⟨3860206,4121138⟩,
  ⟨3860144,4121081⟩,
  ⟨3860083,4121023⟩,
  ⟨3860021,4120965⟩,
  ⟨3859960,4120908⟩,
  ⟨3859898,4120850⟩,
  ⟨3859837,4120793⟩,
  ⟨3859776,4120735⟩,
  ⟨3859714,4120677⟩,
  ⟨3859653,4120620⟩,
  ⟨3859591,4120562⟩
]

theorem screenB558500Block07968_08000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07968 screenB558500Boundary08000 screenB558500Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 7968 screenB558500Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08000_08032 : List CellEndpoint := [
  ⟨3859530,4120505⟩,
  ⟨3859469,4120447⟩,
  ⟨3859407,4120389⟩,
  ⟨3859346,4120332⟩,
  ⟨3859284,4120274⟩,
  ⟨3859223,4120217⟩,
  ⟨3859162,4120159⟩,
  ⟨3859100,4120101⟩,
  ⟨3859039,4120044⟩,
  ⟨3858978,4119986⟩,
  ⟨3858916,4119929⟩,
  ⟨3858855,4119871⟩,
  ⟨3858794,4119814⟩,
  ⟨3858732,4119756⟩,
  ⟨3858671,4119699⟩,
  ⟨3858610,4119641⟩,
  ⟨3858549,4119584⟩,
  ⟨3858487,4119526⟩,
  ⟨3858426,4119469⟩,
  ⟨3858365,4119411⟩,
  ⟨3858303,4119354⟩,
  ⟨3858242,4119296⟩,
  ⟨3858181,4119239⟩,
  ⟨3858120,4119182⟩,
  ⟨3858058,4119124⟩,
  ⟨3857997,4119067⟩,
  ⟨3857936,4119009⟩,
  ⟨3857875,4118952⟩,
  ⟨3857813,4118894⟩,
  ⟨3857752,4118837⟩,
  ⟨3857691,4118780⟩,
  ⟨3857630,4118722⟩
]

theorem screenB558500Block08000_08032 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08000 screenB558500Boundary08032 screenB558500Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8000 screenB558500Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08032_08064 : List CellEndpoint := [
  ⟨3857569,4118665⟩,
  ⟨3857507,4118607⟩,
  ⟨3857446,4118550⟩,
  ⟨3857385,4118493⟩,
  ⟨3857324,4118435⟩,
  ⟨3857263,4118378⟩,
  ⟨3857202,4118321⟩,
  ⟨3857140,4118263⟩,
  ⟨3857079,4118206⟩,
  ⟨3857018,4118149⟩,
  ⟨3856957,4118091⟩,
  ⟨3856896,4118034⟩,
  ⟨3856835,4117977⟩,
  ⟨3856774,4117919⟩,
  ⟨3856713,4117862⟩,
  ⟨3856652,4117805⟩,
  ⟨3856590,4117747⟩,
  ⟨3856529,4117690⟩,
  ⟨3856468,4117633⟩,
  ⟨3856407,4117576⟩,
  ⟨3856346,4117518⟩,
  ⟨3856285,4117461⟩,
  ⟨3856224,4117404⟩,
  ⟨3856163,4117346⟩,
  ⟨3856102,4117289⟩,
  ⟨3856041,4117232⟩,
  ⟨3855980,4117175⟩,
  ⟨3855919,4117118⟩,
  ⟨3855858,4117060⟩,
  ⟨3855797,4117003⟩,
  ⟨3855736,4116946⟩,
  ⟨3855675,4116889⟩
]

theorem screenB558500Block08032_08064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08032 screenB558500Boundary08064 screenB558500Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8032 screenB558500Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08064_08096 : List CellEndpoint := [
  ⟨3855614,4116832⟩,
  ⟨3855553,4116774⟩,
  ⟨3855492,4116717⟩,
  ⟨3855431,4116660⟩,
  ⟨3855370,4116603⟩,
  ⟨3855309,4116546⟩,
  ⟨3855248,4116489⟩,
  ⟨3855187,4116431⟩,
  ⟨3855126,4116374⟩,
  ⟨3855065,4116317⟩,
  ⟨3855004,4116260⟩,
  ⟨3854944,4116203⟩,
  ⟨3854883,4116146⟩,
  ⟨3854822,4116089⟩,
  ⟨3854761,4116032⟩,
  ⟨3854700,4115975⟩,
  ⟨3854639,4115917⟩,
  ⟨3854578,4115860⟩,
  ⟨3854517,4115803⟩,
  ⟨3854456,4115746⟩,
  ⟨3854396,4115689⟩,
  ⟨3854335,4115632⟩,
  ⟨3854274,4115575⟩,
  ⟨3854213,4115518⟩,
  ⟨3854152,4115461⟩,
  ⟨3854091,4115404⟩,
  ⟨3854031,4115347⟩,
  ⟨3853970,4115290⟩,
  ⟨3853909,4115233⟩,
  ⟨3853848,4115176⟩,
  ⟨3853787,4115119⟩,
  ⟨3853727,4115062⟩
]

theorem screenB558500Block08064_08096 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08064 screenB558500Boundary08096 screenB558500Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8064 screenB558500Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08096_08128 : List CellEndpoint := [
  ⟨3853666,4115005⟩,
  ⟨3853605,4114948⟩,
  ⟨3853544,4114891⟩,
  ⟨3853484,4114834⟩,
  ⟨3853423,4114777⟩,
  ⟨3853362,4114720⟩,
  ⟨3853301,4114663⟩,
  ⟨3853241,4114606⟩,
  ⟨3853180,4114549⟩,
  ⟨3853119,4114492⟩,
  ⟨3853059,4114435⟩,
  ⟨3852998,4114378⟩,
  ⟨3852937,4114322⟩,
  ⟨3852876,4114265⟩,
  ⟨3852816,4114208⟩,
  ⟨3852755,4114151⟩,
  ⟨3852694,4114094⟩,
  ⟨3852634,4114037⟩,
  ⟨3852573,4113980⟩,
  ⟨3852512,4113923⟩,
  ⟨3852452,4113867⟩,
  ⟨3852391,4113810⟩,
  ⟨3852331,4113753⟩,
  ⟨3852270,4113696⟩,
  ⟨3852209,4113639⟩,
  ⟨3852149,4113582⟩,
  ⟨3852088,4113526⟩,
  ⟨3852027,4113469⟩,
  ⟨3851967,4113412⟩,
  ⟨3851906,4113355⟩,
  ⟨3851846,4113298⟩,
  ⟨3851785,4113242⟩
]

theorem screenB558500Block08096_08128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08096 screenB558500Boundary08128 screenB558500Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8096 screenB558500Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08128_08160 : List CellEndpoint := [
  ⟨3851725,4113185⟩,
  ⟨3851664,4113128⟩,
  ⟨3851603,4113071⟩,
  ⟨3851543,4113014⟩,
  ⟨3851482,4112958⟩,
  ⟨3851422,4112901⟩,
  ⟨3851361,4112844⟩,
  ⟨3851301,4112787⟩,
  ⟨3851240,4112731⟩,
  ⟨3851180,4112674⟩,
  ⟨3851119,4112617⟩,
  ⟨3851059,4112561⟩,
  ⟨3850998,4112504⟩,
  ⟨3850938,4112447⟩,
  ⟨3850877,4112390⟩,
  ⟨3850817,4112334⟩,
  ⟨3850756,4112277⟩,
  ⟨3850696,4112220⟩,
  ⟨3850635,4112164⟩,
  ⟨3850575,4112107⟩,
  ⟨3850514,4112050⟩,
  ⟨3850454,4111994⟩,
  ⟨3850393,4111937⟩,
  ⟨3850333,4111880⟩,
  ⟨3850273,4111824⟩,
  ⟨3850212,4111767⟩,
  ⟨3850152,4111711⟩,
  ⟨3850091,4111654⟩,
  ⟨3850031,4111597⟩,
  ⟨3849971,4111541⟩,
  ⟨3849910,4111484⟩,
  ⟨3849850,4111428⟩
]

theorem screenB558500Block08128_08160 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08128 screenB558500Boundary08160 screenB558500Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8128 screenB558500Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08160_08192 : List CellEndpoint := [
  ⟨3849789,4111371⟩,
  ⟨3849729,4111314⟩,
  ⟨3849669,4111258⟩,
  ⟨3849608,4111201⟩,
  ⟨3849548,4111145⟩,
  ⟨3849488,4111088⟩,
  ⟨3849427,4111032⟩,
  ⟨3849367,4110975⟩,
  ⟨3849307,4110919⟩,
  ⟨3849246,4110862⟩,
  ⟨3849186,4110805⟩,
  ⟨3849126,4110749⟩,
  ⟨3849065,4110692⟩,
  ⟨3849005,4110636⟩,
  ⟨3848945,4110579⟩,
  ⟨3848885,4110523⟩,
  ⟨3848824,4110466⟩,
  ⟨3848764,4110410⟩,
  ⟨3848704,4110354⟩,
  ⟨3848644,4110297⟩,
  ⟨3848583,4110241⟩,
  ⟨3848523,4110184⟩,
  ⟨3848463,4110128⟩,
  ⟨3848403,4110071⟩,
  ⟨3848342,4110015⟩,
  ⟨3848282,4109958⟩,
  ⟨3848222,4109902⟩,
  ⟨3848162,4109846⟩,
  ⟨3848102,4109789⟩,
  ⟨3848041,4109733⟩,
  ⟨3847981,4109676⟩,
  ⟨3847921,4109620⟩
]

theorem screenB558500Block08160_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08160 screenB558500Boundary08192 screenB558500Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8160 screenB558500Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows07168_07232 : List CellEndpoint := screenB558500Rows07168_07200++screenB558500Rows07200_07232
theorem screenB558500Block07168_07232 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary07232 screenB558500Rows07168_07232 :=
  screenB558500Block07168_07200.append screenB558500Block07200_07232

def screenB558500Rows07232_07296 : List CellEndpoint := screenB558500Rows07232_07264++screenB558500Rows07264_07296
theorem screenB558500Block07232_07296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07232 screenB558500Boundary07296 screenB558500Rows07232_07296 :=
  screenB558500Block07232_07264.append screenB558500Block07264_07296

def screenB558500Rows07168_07296 : List CellEndpoint := screenB558500Rows07168_07232++screenB558500Rows07232_07296
theorem screenB558500Block07168_07296 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary07296 screenB558500Rows07168_07296 :=
  screenB558500Block07168_07232.append screenB558500Block07232_07296

def screenB558500Rows07296_07360 : List CellEndpoint := screenB558500Rows07296_07328++screenB558500Rows07328_07360
theorem screenB558500Block07296_07360 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07296 screenB558500Boundary07360 screenB558500Rows07296_07360 :=
  screenB558500Block07296_07328.append screenB558500Block07328_07360

def screenB558500Rows07360_07424 : List CellEndpoint := screenB558500Rows07360_07392++screenB558500Rows07392_07424
theorem screenB558500Block07360_07424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07360 screenB558500Boundary07424 screenB558500Rows07360_07424 :=
  screenB558500Block07360_07392.append screenB558500Block07392_07424

def screenB558500Rows07296_07424 : List CellEndpoint := screenB558500Rows07296_07360++screenB558500Rows07360_07424
theorem screenB558500Block07296_07424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07296 screenB558500Boundary07424 screenB558500Rows07296_07424 :=
  screenB558500Block07296_07360.append screenB558500Block07360_07424

def screenB558500Rows07168_07424 : List CellEndpoint := screenB558500Rows07168_07296++screenB558500Rows07296_07424
theorem screenB558500Block07168_07424 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary07424 screenB558500Rows07168_07424 :=
  screenB558500Block07168_07296.append screenB558500Block07296_07424

def screenB558500Rows07424_07488 : List CellEndpoint := screenB558500Rows07424_07456++screenB558500Rows07456_07488
theorem screenB558500Block07424_07488 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07424 screenB558500Boundary07488 screenB558500Rows07424_07488 :=
  screenB558500Block07424_07456.append screenB558500Block07456_07488

def screenB558500Rows07488_07552 : List CellEndpoint := screenB558500Rows07488_07520++screenB558500Rows07520_07552
theorem screenB558500Block07488_07552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07488 screenB558500Boundary07552 screenB558500Rows07488_07552 :=
  screenB558500Block07488_07520.append screenB558500Block07520_07552

def screenB558500Rows07424_07552 : List CellEndpoint := screenB558500Rows07424_07488++screenB558500Rows07488_07552
theorem screenB558500Block07424_07552 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07424 screenB558500Boundary07552 screenB558500Rows07424_07552 :=
  screenB558500Block07424_07488.append screenB558500Block07488_07552

def screenB558500Rows07552_07616 : List CellEndpoint := screenB558500Rows07552_07584++screenB558500Rows07584_07616
theorem screenB558500Block07552_07616 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07552 screenB558500Boundary07616 screenB558500Rows07552_07616 :=
  screenB558500Block07552_07584.append screenB558500Block07584_07616

def screenB558500Rows07616_07680 : List CellEndpoint := screenB558500Rows07616_07648++screenB558500Rows07648_07680
theorem screenB558500Block07616_07680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07616 screenB558500Boundary07680 screenB558500Rows07616_07680 :=
  screenB558500Block07616_07648.append screenB558500Block07648_07680

def screenB558500Rows07552_07680 : List CellEndpoint := screenB558500Rows07552_07616++screenB558500Rows07616_07680
theorem screenB558500Block07552_07680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07552 screenB558500Boundary07680 screenB558500Rows07552_07680 :=
  screenB558500Block07552_07616.append screenB558500Block07616_07680

def screenB558500Rows07424_07680 : List CellEndpoint := screenB558500Rows07424_07552++screenB558500Rows07552_07680
theorem screenB558500Block07424_07680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07424 screenB558500Boundary07680 screenB558500Rows07424_07680 :=
  screenB558500Block07424_07552.append screenB558500Block07552_07680

def screenB558500Rows07168_07680 : List CellEndpoint := screenB558500Rows07168_07424++screenB558500Rows07424_07680
theorem screenB558500Block07168_07680 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary07680 screenB558500Rows07168_07680 :=
  screenB558500Block07168_07424.append screenB558500Block07424_07680

def screenB558500Rows07680_07744 : List CellEndpoint := screenB558500Rows07680_07712++screenB558500Rows07712_07744
theorem screenB558500Block07680_07744 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07680 screenB558500Boundary07744 screenB558500Rows07680_07744 :=
  screenB558500Block07680_07712.append screenB558500Block07712_07744

def screenB558500Rows07744_07808 : List CellEndpoint := screenB558500Rows07744_07776++screenB558500Rows07776_07808
theorem screenB558500Block07744_07808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07744 screenB558500Boundary07808 screenB558500Rows07744_07808 :=
  screenB558500Block07744_07776.append screenB558500Block07776_07808

def screenB558500Rows07680_07808 : List CellEndpoint := screenB558500Rows07680_07744++screenB558500Rows07744_07808
theorem screenB558500Block07680_07808 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07680 screenB558500Boundary07808 screenB558500Rows07680_07808 :=
  screenB558500Block07680_07744.append screenB558500Block07744_07808

def screenB558500Rows07808_07872 : List CellEndpoint := screenB558500Rows07808_07840++screenB558500Rows07840_07872
theorem screenB558500Block07808_07872 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07808 screenB558500Boundary07872 screenB558500Rows07808_07872 :=
  screenB558500Block07808_07840.append screenB558500Block07840_07872

def screenB558500Rows07872_07936 : List CellEndpoint := screenB558500Rows07872_07904++screenB558500Rows07904_07936
theorem screenB558500Block07872_07936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07872 screenB558500Boundary07936 screenB558500Rows07872_07936 :=
  screenB558500Block07872_07904.append screenB558500Block07904_07936

def screenB558500Rows07808_07936 : List CellEndpoint := screenB558500Rows07808_07872++screenB558500Rows07872_07936
theorem screenB558500Block07808_07936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07808 screenB558500Boundary07936 screenB558500Rows07808_07936 :=
  screenB558500Block07808_07872.append screenB558500Block07872_07936

def screenB558500Rows07680_07936 : List CellEndpoint := screenB558500Rows07680_07808++screenB558500Rows07808_07936
theorem screenB558500Block07680_07936 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07680 screenB558500Boundary07936 screenB558500Rows07680_07936 :=
  screenB558500Block07680_07808.append screenB558500Block07808_07936

def screenB558500Rows07936_08000 : List CellEndpoint := screenB558500Rows07936_07968++screenB558500Rows07968_08000
theorem screenB558500Block07936_08000 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07936 screenB558500Boundary08000 screenB558500Rows07936_08000 :=
  screenB558500Block07936_07968.append screenB558500Block07968_08000

def screenB558500Rows08000_08064 : List CellEndpoint := screenB558500Rows08000_08032++screenB558500Rows08032_08064
theorem screenB558500Block08000_08064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08000 screenB558500Boundary08064 screenB558500Rows08000_08064 :=
  screenB558500Block08000_08032.append screenB558500Block08032_08064

def screenB558500Rows07936_08064 : List CellEndpoint := screenB558500Rows07936_08000++screenB558500Rows08000_08064
theorem screenB558500Block07936_08064 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07936 screenB558500Boundary08064 screenB558500Rows07936_08064 :=
  screenB558500Block07936_08000.append screenB558500Block08000_08064

def screenB558500Rows08064_08128 : List CellEndpoint := screenB558500Rows08064_08096++screenB558500Rows08096_08128
theorem screenB558500Block08064_08128 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08064 screenB558500Boundary08128 screenB558500Rows08064_08128 :=
  screenB558500Block08064_08096.append screenB558500Block08096_08128

def screenB558500Rows08128_08192 : List CellEndpoint := screenB558500Rows08128_08160++screenB558500Rows08160_08192
theorem screenB558500Block08128_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08128 screenB558500Boundary08192 screenB558500Rows08128_08192 :=
  screenB558500Block08128_08160.append screenB558500Block08160_08192

def screenB558500Rows08064_08192 : List CellEndpoint := screenB558500Rows08064_08128++screenB558500Rows08128_08192
theorem screenB558500Block08064_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08064 screenB558500Boundary08192 screenB558500Rows08064_08192 :=
  screenB558500Block08064_08128.append screenB558500Block08128_08192

def screenB558500Rows07936_08192 : List CellEndpoint := screenB558500Rows07936_08064++screenB558500Rows08064_08192
theorem screenB558500Block07936_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07936 screenB558500Boundary08192 screenB558500Rows07936_08192 :=
  screenB558500Block07936_08064.append screenB558500Block08064_08192

def screenB558500Rows07680_08192 : List CellEndpoint := screenB558500Rows07680_07936++screenB558500Rows07936_08192
theorem screenB558500Block07680_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07680 screenB558500Boundary08192 screenB558500Rows07680_08192 :=
  screenB558500Block07680_07936.append screenB558500Block07936_08192

def screenB558500Rows07168_08192 : List CellEndpoint := screenB558500Rows07168_07680++screenB558500Rows07680_08192
theorem screenB558500Block07168_08192 : GridCertificateBlock screenB558500Parameters screenB558500Boundary07168 screenB558500Boundary08192 screenB558500Rows07168_08192 :=
  screenB558500Block07168_07680.append screenB558500Block07680_08192

end V8.RealModel.ScreenGrid
