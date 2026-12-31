import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows13824_13856 : List CellEndpoint := [
  ⟨3536422,3822182⟩,
  ⟨3536382,3822146⟩,
  ⟨3536342,3822111⟩,
  ⟨3536303,3822075⟩,
  ⟨3536263,3822039⟩,
  ⟨3536223,3822004⟩,
  ⟨3536184,3821968⟩,
  ⟨3536144,3821932⟩,
  ⟨3536104,3821897⟩,
  ⟨3536064,3821861⟩,
  ⟨3536025,3821825⟩,
  ⟨3535985,3821790⟩,
  ⟨3535945,3821754⟩,
  ⟨3535906,3821718⟩,
  ⟨3535866,3821683⟩,
  ⟨3535827,3821647⟩,
  ⟨3535787,3821612⟩,
  ⟨3535747,3821576⟩,
  ⟨3535708,3821540⟩,
  ⟨3535668,3821505⟩,
  ⟨3535628,3821469⟩,
  ⟨3535589,3821433⟩,
  ⟨3535549,3821398⟩,
  ⟨3535509,3821362⟩,
  ⟨3535470,3821327⟩,
  ⟨3535430,3821291⟩,
  ⟨3535390,3821255⟩,
  ⟨3535351,3821220⟩,
  ⟨3535311,3821184⟩,
  ⟨3535271,3821149⟩,
  ⟨3535232,3821113⟩,
  ⟨3535192,3821077⟩
]

theorem screenA482200Block13824_13856 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13824 screenA482200Boundary13856 screenA482200Rows13824_13856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13824 screenA482200Rows13824_13856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13856_13888 : List CellEndpoint := [
  ⟨3535153,3821042⟩,
  ⟨3535113,3821006⟩,
  ⟨3535073,3820971⟩,
  ⟨3535034,3820935⟩,
  ⟨3534994,3820899⟩,
  ⟨3534955,3820864⟩,
  ⟨3534915,3820828⟩,
  ⟨3534875,3820793⟩,
  ⟨3534836,3820757⟩,
  ⟨3534796,3820721⟩,
  ⟨3534757,3820686⟩,
  ⟨3534717,3820650⟩,
  ⟨3534677,3820615⟩,
  ⟨3534638,3820579⟩,
  ⟨3534598,3820544⟩,
  ⟨3534559,3820508⟩,
  ⟨3534519,3820473⟩,
  ⟨3534479,3820437⟩,
  ⟨3534440,3820401⟩,
  ⟨3534400,3820366⟩,
  ⟨3534361,3820330⟩,
  ⟨3534321,3820295⟩,
  ⟨3534281,3820259⟩,
  ⟨3534242,3820224⟩,
  ⟨3534202,3820188⟩,
  ⟨3534163,3820153⟩,
  ⟨3534123,3820117⟩,
  ⟨3534084,3820082⟩,
  ⟨3534044,3820046⟩,
  ⟨3534004,3820010⟩,
  ⟨3533965,3819975⟩,
  ⟨3533925,3819939⟩
]

theorem screenA482200Block13856_13888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13856 screenA482200Boundary13888 screenA482200Rows13856_13888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13856 screenA482200Rows13856_13888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13888_13920 : List CellEndpoint := [
  ⟨3533886,3819904⟩,
  ⟨3533846,3819868⟩,
  ⟨3533807,3819833⟩,
  ⟨3533767,3819797⟩,
  ⟨3533728,3819762⟩,
  ⟨3533688,3819726⟩,
  ⟨3533648,3819691⟩,
  ⟨3533609,3819655⟩,
  ⟨3533569,3819620⟩,
  ⟨3533530,3819584⟩,
  ⟨3533490,3819549⟩,
  ⟨3533451,3819513⟩,
  ⟨3533411,3819478⟩,
  ⟨3533372,3819442⟩,
  ⟨3533332,3819407⟩,
  ⟨3533293,3819371⟩,
  ⟨3533253,3819336⟩,
  ⟨3533214,3819300⟩,
  ⟨3533174,3819265⟩,
  ⟨3533135,3819229⟩,
  ⟨3533095,3819194⟩,
  ⟨3533056,3819158⟩,
  ⟨3533016,3819123⟩,
  ⟨3532977,3819088⟩,
  ⟨3532937,3819052⟩,
  ⟨3532898,3819017⟩,
  ⟨3532858,3818981⟩,
  ⟨3532819,3818946⟩,
  ⟨3532779,3818910⟩,
  ⟨3532740,3818875⟩,
  ⟨3532700,3818839⟩,
  ⟨3532661,3818804⟩
]

theorem screenA482200Block13888_13920 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13888 screenA482200Boundary13920 screenA482200Rows13888_13920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13888 screenA482200Rows13888_13920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13920_13952 : List CellEndpoint := [
  ⟨3532621,3818768⟩,
  ⟨3532582,3818733⟩,
  ⟨3532542,3818698⟩,
  ⟨3532503,3818662⟩,
  ⟨3532463,3818627⟩,
  ⟨3532424,3818591⟩,
  ⟨3532384,3818556⟩,
  ⟨3532345,3818520⟩,
  ⟨3532305,3818485⟩,
  ⟨3532266,3818449⟩,
  ⟨3532226,3818414⟩,
  ⟨3532187,3818379⟩,
  ⟨3532147,3818343⟩,
  ⟨3532108,3818308⟩,
  ⟨3532068,3818272⟩,
  ⟨3532029,3818237⟩,
  ⟨3531990,3818202⟩,
  ⟨3531950,3818166⟩,
  ⟨3531911,3818131⟩,
  ⟨3531871,3818095⟩,
  ⟨3531832,3818060⟩,
  ⟨3531792,3818024⟩,
  ⟨3531753,3817989⟩,
  ⟨3531713,3817954⟩,
  ⟨3531674,3817918⟩,
  ⟨3531635,3817883⟩,
  ⟨3531595,3817848⟩,
  ⟨3531556,3817812⟩,
  ⟨3531516,3817777⟩,
  ⟨3531477,3817741⟩,
  ⟨3531438,3817706⟩,
  ⟨3531398,3817671⟩
]

theorem screenA482200Block13920_13952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13920 screenA482200Boundary13952 screenA482200Rows13920_13952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13920 screenA482200Rows13920_13952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13952_13984 : List CellEndpoint := [
  ⟨3531359,3817635⟩,
  ⟨3531319,3817600⟩,
  ⟨3531280,3817564⟩,
  ⟨3531240,3817529⟩,
  ⟨3531201,3817494⟩,
  ⟨3531162,3817458⟩,
  ⟨3531122,3817423⟩,
  ⟨3531083,3817388⟩,
  ⟨3531043,3817352⟩,
  ⟨3531004,3817317⟩,
  ⟨3530965,3817282⟩,
  ⟨3530925,3817246⟩,
  ⟨3530886,3817211⟩,
  ⟨3530847,3817175⟩,
  ⟨3530807,3817140⟩,
  ⟨3530768,3817105⟩,
  ⟨3530728,3817069⟩,
  ⟨3530689,3817034⟩,
  ⟨3530650,3816999⟩,
  ⟨3530610,3816963⟩,
  ⟨3530571,3816928⟩,
  ⟨3530532,3816893⟩,
  ⟨3530492,3816857⟩,
  ⟨3530453,3816822⟩,
  ⟨3530413,3816787⟩,
  ⟨3530374,3816751⟩,
  ⟨3530335,3816716⟩,
  ⟨3530295,3816681⟩,
  ⟨3530256,3816646⟩,
  ⟨3530217,3816610⟩,
  ⟨3530177,3816575⟩,
  ⟨3530138,3816540⟩
]

theorem screenA482200Block13952_13984 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13952 screenA482200Boundary13984 screenA482200Rows13952_13984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13952 screenA482200Rows13952_13984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13984_14016 : List CellEndpoint := [
  ⟨3530099,3816504⟩,
  ⟨3530059,3816469⟩,
  ⟨3530020,3816434⟩,
  ⟨3529981,3816398⟩,
  ⟨3529941,3816363⟩,
  ⟨3529902,3816328⟩,
  ⟨3529863,3816293⟩,
  ⟨3529823,3816257⟩,
  ⟨3529784,3816222⟩,
  ⟨3529745,3816187⟩,
  ⟨3529705,3816151⟩,
  ⟨3529666,3816116⟩,
  ⟨3529627,3816081⟩,
  ⟨3529587,3816046⟩,
  ⟨3529548,3816010⟩,
  ⟨3529509,3815975⟩,
  ⟨3529469,3815940⟩,
  ⟨3529430,3815904⟩,
  ⟨3529391,3815869⟩,
  ⟨3529352,3815834⟩,
  ⟨3529312,3815799⟩,
  ⟨3529273,3815763⟩,
  ⟨3529234,3815728⟩,
  ⟨3529194,3815693⟩,
  ⟨3529155,3815658⟩,
  ⟨3529116,3815622⟩,
  ⟨3529077,3815587⟩,
  ⟨3529037,3815552⟩,
  ⟨3528998,3815517⟩,
  ⟨3528959,3815481⟩,
  ⟨3528919,3815446⟩,
  ⟨3528880,3815411⟩
]

theorem screenA482200Block13984_14016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13984 screenA482200Boundary14016 screenA482200Rows13984_14016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 13984 screenA482200Rows13984_14016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14016_14048 : List CellEndpoint := [
  ⟨3528841,3815376⟩,
  ⟨3528802,3815340⟩,
  ⟨3528762,3815305⟩,
  ⟨3528723,3815270⟩,
  ⟨3528684,3815235⟩,
  ⟨3528645,3815200⟩,
  ⟨3528605,3815164⟩,
  ⟨3528566,3815129⟩,
  ⟨3528527,3815094⟩,
  ⟨3528488,3815059⟩,
  ⟨3528448,3815023⟩,
  ⟨3528409,3814988⟩,
  ⟨3528370,3814953⟩,
  ⟨3528331,3814918⟩,
  ⟨3528291,3814883⟩,
  ⟨3528252,3814847⟩,
  ⟨3528213,3814812⟩,
  ⟨3528174,3814777⟩,
  ⟨3528134,3814742⟩,
  ⟨3528095,3814707⟩,
  ⟨3528056,3814671⟩,
  ⟨3528017,3814636⟩,
  ⟨3527978,3814601⟩,
  ⟨3527938,3814566⟩,
  ⟨3527899,3814531⟩,
  ⟨3527860,3814496⟩,
  ⟨3527821,3814460⟩,
  ⟨3527781,3814425⟩,
  ⟨3527742,3814390⟩,
  ⟨3527703,3814355⟩,
  ⟨3527664,3814320⟩,
  ⟨3527625,3814284⟩
]

theorem screenA482200Block14016_14048 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14016 screenA482200Boundary14048 screenA482200Rows14016_14048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14016 screenA482200Rows14016_14048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14048_14080 : List CellEndpoint := [
  ⟨3527585,3814249⟩,
  ⟨3527546,3814214⟩,
  ⟨3527507,3814179⟩,
  ⟨3527468,3814144⟩,
  ⟨3527429,3814109⟩,
  ⟨3527389,3814074⟩,
  ⟨3527350,3814038⟩,
  ⟨3527311,3814003⟩,
  ⟨3527272,3813968⟩,
  ⟨3527233,3813933⟩,
  ⟨3527193,3813898⟩,
  ⟨3527154,3813863⟩,
  ⟨3527115,3813828⟩,
  ⟨3527076,3813792⟩,
  ⟨3527037,3813757⟩,
  ⟨3526997,3813722⟩,
  ⟨3526958,3813687⟩,
  ⟨3526919,3813652⟩,
  ⟨3526880,3813617⟩,
  ⟨3526841,3813582⟩,
  ⟨3526802,3813547⟩,
  ⟨3526762,3813511⟩,
  ⟨3526723,3813476⟩,
  ⟨3526684,3813441⟩,
  ⟨3526645,3813406⟩,
  ⟨3526606,3813371⟩,
  ⟨3526567,3813336⟩,
  ⟨3526528,3813301⟩,
  ⟨3526488,3813266⟩,
  ⟨3526449,3813231⟩,
  ⟨3526410,3813195⟩,
  ⟨3526371,3813160⟩
]

theorem screenA482200Block14048_14080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14048 screenA482200Boundary14080 screenA482200Rows14048_14080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14048 screenA482200Rows14048_14080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14080_14112 : List CellEndpoint := [
  ⟨3526332,3813125⟩,
  ⟨3526293,3813090⟩,
  ⟨3526254,3813055⟩,
  ⟨3526214,3813020⟩,
  ⟨3526175,3812985⟩,
  ⟨3526136,3812950⟩,
  ⟨3526097,3812915⟩,
  ⟨3526058,3812880⟩,
  ⟨3526019,3812845⟩,
  ⟨3525980,3812809⟩,
  ⟨3525941,3812774⟩,
  ⟨3525902,3812739⟩,
  ⟨3525862,3812704⟩,
  ⟨3525823,3812669⟩,
  ⟨3525784,3812634⟩,
  ⟨3525745,3812599⟩,
  ⟨3525706,3812564⟩,
  ⟨3525667,3812529⟩,
  ⟨3525628,3812494⟩,
  ⟨3525589,3812459⟩,
  ⟨3525550,3812424⟩,
  ⟨3525510,3812389⟩,
  ⟨3525471,3812354⟩,
  ⟨3525432,3812319⟩,
  ⟨3525393,3812284⟩,
  ⟨3525354,3812249⟩,
  ⟨3525315,3812214⟩,
  ⟨3525276,3812179⟩,
  ⟨3525237,3812144⟩,
  ⟨3525198,3812108⟩,
  ⟨3525159,3812073⟩,
  ⟨3525120,3812038⟩
]

theorem screenA482200Block14080_14112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14080 screenA482200Boundary14112 screenA482200Rows14080_14112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14080 screenA482200Rows14080_14112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14112_14144 : List CellEndpoint := [
  ⟨3525081,3812003⟩,
  ⟨3525042,3811968⟩,
  ⟨3525003,3811933⟩,
  ⟨3524963,3811898⟩,
  ⟨3524924,3811863⟩,
  ⟨3524885,3811828⟩,
  ⟨3524846,3811793⟩,
  ⟨3524807,3811758⟩,
  ⟨3524768,3811723⟩,
  ⟨3524729,3811688⟩,
  ⟨3524690,3811653⟩,
  ⟨3524651,3811618⟩,
  ⟨3524612,3811583⟩,
  ⟨3524573,3811548⟩,
  ⟨3524534,3811513⟩,
  ⟨3524495,3811478⟩,
  ⟨3524456,3811443⟩,
  ⟨3524417,3811408⟩,
  ⟨3524378,3811373⟩,
  ⟨3524339,3811338⟩,
  ⟨3524300,3811303⟩,
  ⟨3524261,3811268⟩,
  ⟨3524222,3811233⟩,
  ⟨3524183,3811198⟩,
  ⟨3524144,3811164⟩,
  ⟨3524105,3811129⟩,
  ⟨3524066,3811094⟩,
  ⟨3524027,3811059⟩,
  ⟨3523988,3811024⟩,
  ⟨3523949,3810989⟩,
  ⟨3523910,3810954⟩,
  ⟨3523871,3810919⟩
]

theorem screenA482200Block14112_14144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14112 screenA482200Boundary14144 screenA482200Rows14112_14144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14112 screenA482200Rows14112_14144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14144_14176 : List CellEndpoint := [
  ⟨3523832,3810884⟩,
  ⟨3523793,3810849⟩,
  ⟨3523754,3810814⟩,
  ⟨3523715,3810779⟩,
  ⟨3523676,3810744⟩,
  ⟨3523637,3810709⟩,
  ⟨3523598,3810674⟩,
  ⟨3523559,3810639⟩,
  ⟨3523520,3810604⟩,
  ⟨3523481,3810569⟩,
  ⟨3523442,3810534⟩,
  ⟨3523403,3810499⟩,
  ⟨3523364,3810465⟩,
  ⟨3523325,3810430⟩,
  ⟨3523286,3810395⟩,
  ⟨3523247,3810360⟩,
  ⟨3523208,3810325⟩,
  ⟨3523169,3810290⟩,
  ⟨3523130,3810255⟩,
  ⟨3523091,3810220⟩,
  ⟨3523052,3810185⟩,
  ⟨3523013,3810150⟩,
  ⟨3522974,3810115⟩,
  ⟨3522935,3810081⟩,
  ⟨3522897,3810046⟩,
  ⟨3522858,3810011⟩,
  ⟨3522819,3809976⟩,
  ⟨3522780,3809941⟩,
  ⟨3522741,3809906⟩,
  ⟨3522702,3809871⟩,
  ⟨3522663,3809836⟩,
  ⟨3522624,3809801⟩
]

theorem screenA482200Block14144_14176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14144 screenA482200Boundary14176 screenA482200Rows14144_14176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14144 screenA482200Rows14144_14176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14176_14208 : List CellEndpoint := [
  ⟨3522585,3809766⟩,
  ⟨3522546,3809732⟩,
  ⟨3522507,3809697⟩,
  ⟨3522468,3809662⟩,
  ⟨3522429,3809627⟩,
  ⟨3522390,3809592⟩,
  ⟨3522352,3809557⟩,
  ⟨3522313,3809522⟩,
  ⟨3522274,3809488⟩,
  ⟨3522235,3809453⟩,
  ⟨3522196,3809418⟩,
  ⟨3522157,3809383⟩,
  ⟨3522118,3809348⟩,
  ⟨3522079,3809313⟩,
  ⟨3522040,3809278⟩,
  ⟨3522001,3809244⟩,
  ⟨3521962,3809209⟩,
  ⟨3521924,3809174⟩,
  ⟨3521885,3809139⟩,
  ⟨3521846,3809104⟩,
  ⟨3521807,3809069⟩,
  ⟨3521768,3809034⟩,
  ⟨3521729,3809000⟩,
  ⟨3521690,3808965⟩,
  ⟨3521651,3808930⟩,
  ⟨3521612,3808895⟩,
  ⟨3521574,3808860⟩,
  ⟨3521535,3808825⟩,
  ⟨3521496,3808791⟩,
  ⟨3521457,3808756⟩,
  ⟨3521418,3808721⟩,
  ⟨3521379,3808686⟩
]

theorem screenA482200Block14176_14208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14176 screenA482200Boundary14208 screenA482200Rows14176_14208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14176 screenA482200Rows14176_14208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14208_14240 : List CellEndpoint := [
  ⟨3521340,3808651⟩,
  ⟨3521302,3808617⟩,
  ⟨3521263,3808582⟩,
  ⟨3521224,3808547⟩,
  ⟨3521185,3808512⟩,
  ⟨3521146,3808477⟩,
  ⟨3521107,3808443⟩,
  ⟨3521068,3808408⟩,
  ⟨3521030,3808373⟩,
  ⟨3520991,3808338⟩,
  ⟨3520952,3808303⟩,
  ⟨3520913,3808269⟩,
  ⟨3520874,3808234⟩,
  ⟨3520835,3808199⟩,
  ⟨3520797,3808164⟩,
  ⟨3520758,3808129⟩,
  ⟨3520719,3808095⟩,
  ⟨3520680,3808060⟩,
  ⟨3520641,3808025⟩,
  ⟨3520602,3807990⟩,
  ⟨3520564,3807956⟩,
  ⟨3520525,3807921⟩,
  ⟨3520486,3807886⟩,
  ⟨3520447,3807851⟩,
  ⟨3520408,3807817⟩,
  ⟨3520370,3807782⟩,
  ⟨3520331,3807747⟩,
  ⟨3520292,3807712⟩,
  ⟨3520253,3807677⟩,
  ⟨3520214,3807643⟩,
  ⟨3520175,3807608⟩,
  ⟨3520137,3807573⟩
]

theorem screenA482200Block14208_14240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14208 screenA482200Boundary14240 screenA482200Rows14208_14240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14208 screenA482200Rows14208_14240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14240_14272 : List CellEndpoint := [
  ⟨3520098,3807538⟩,
  ⟨3520059,3807504⟩,
  ⟨3520020,3807469⟩,
  ⟨3519982,3807434⟩,
  ⟨3519943,3807400⟩,
  ⟨3519904,3807365⟩,
  ⟨3519865,3807330⟩,
  ⟨3519826,3807295⟩,
  ⟨3519788,3807261⟩,
  ⟨3519749,3807226⟩,
  ⟨3519710,3807191⟩,
  ⟨3519671,3807156⟩,
  ⟨3519633,3807122⟩,
  ⟨3519594,3807087⟩,
  ⟨3519555,3807052⟩,
  ⟨3519516,3807018⟩,
  ⟨3519477,3806983⟩,
  ⟨3519439,3806948⟩,
  ⟨3519400,3806913⟩,
  ⟨3519361,3806879⟩,
  ⟨3519322,3806844⟩,
  ⟨3519284,3806809⟩,
  ⟨3519245,3806775⟩,
  ⟨3519206,3806740⟩,
  ⟨3519167,3806705⟩,
  ⟨3519129,3806671⟩,
  ⟨3519090,3806636⟩,
  ⟨3519051,3806601⟩,
  ⟨3519013,3806567⟩,
  ⟨3518974,3806532⟩,
  ⟨3518935,3806497⟩,
  ⟨3518896,3806462⟩
]

theorem screenA482200Block14240_14272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14240 screenA482200Boundary14272 screenA482200Rows14240_14272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14240 screenA482200Rows14240_14272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14272_14304 : List CellEndpoint := [
  ⟨3518858,3806428⟩,
  ⟨3518819,3806393⟩,
  ⟨3518780,3806358⟩,
  ⟨3518741,3806324⟩,
  ⟨3518703,3806289⟩,
  ⟨3518664,3806254⟩,
  ⟨3518625,3806220⟩,
  ⟨3518587,3806185⟩,
  ⟨3518548,3806150⟩,
  ⟨3518509,3806116⟩,
  ⟨3518471,3806081⟩,
  ⟨3518432,3806047⟩,
  ⟨3518393,3806012⟩,
  ⟨3518354,3805977⟩,
  ⟨3518316,3805943⟩,
  ⟨3518277,3805908⟩,
  ⟨3518238,3805873⟩,
  ⟨3518200,3805839⟩,
  ⟨3518161,3805804⟩,
  ⟨3518122,3805769⟩,
  ⟨3518084,3805735⟩,
  ⟨3518045,3805700⟩,
  ⟨3518006,3805665⟩,
  ⟨3517968,3805631⟩,
  ⟨3517929,3805596⟩,
  ⟨3517890,3805562⟩,
  ⟨3517852,3805527⟩,
  ⟨3517813,3805492⟩,
  ⟨3517774,3805458⟩,
  ⟨3517736,3805423⟩,
  ⟨3517697,3805389⟩,
  ⟨3517658,3805354⟩
]

theorem screenA482200Block14272_14304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14272 screenA482200Boundary14304 screenA482200Rows14272_14304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14272 screenA482200Rows14272_14304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows14304_14336 : List CellEndpoint := [
  ⟨3517620,3805319⟩,
  ⟨3517581,3805285⟩,
  ⟨3517542,3805250⟩,
  ⟨3517504,3805215⟩,
  ⟨3517465,3805181⟩,
  ⟨3517426,3805146⟩,
  ⟨3517388,3805112⟩,
  ⟨3517349,3805077⟩,
  ⟨3517310,3805043⟩,
  ⟨3517272,3805008⟩,
  ⟨3517233,3804973⟩,
  ⟨3517195,3804939⟩,
  ⟨3517156,3804904⟩,
  ⟨3517117,3804870⟩,
  ⟨3517079,3804835⟩,
  ⟨3517040,3804800⟩,
  ⟨3517001,3804766⟩,
  ⟨3516963,3804731⟩,
  ⟨3516924,3804697⟩,
  ⟨3516886,3804662⟩,
  ⟨3516847,3804628⟩,
  ⟨3516808,3804593⟩,
  ⟨3516770,3804558⟩,
  ⟨3516731,3804524⟩,
  ⟨3516693,3804489⟩,
  ⟨3516654,3804455⟩,
  ⟨3516615,3804420⟩,
  ⟨3516577,3804386⟩,
  ⟨3516538,3804351⟩,
  ⟨3516500,3804317⟩,
  ⟨3516461,3804282⟩,
  ⟨3516422,3804248⟩
]

theorem screenA482200Block14304_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14304 screenA482200Boundary14336 screenA482200Rows14304_14336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 14304 screenA482200Rows14304_14336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows13824_13888 : List CellEndpoint := screenA482200Rows13824_13856++screenA482200Rows13856_13888
theorem screenA482200Block13824_13888 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13824 screenA482200Boundary13888 screenA482200Rows13824_13888 :=
  screenA482200Block13824_13856.append screenA482200Block13856_13888

def screenA482200Rows13888_13952 : List CellEndpoint := screenA482200Rows13888_13920++screenA482200Rows13920_13952
theorem screenA482200Block13888_13952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13888 screenA482200Boundary13952 screenA482200Rows13888_13952 :=
  screenA482200Block13888_13920.append screenA482200Block13920_13952

def screenA482200Rows13824_13952 : List CellEndpoint := screenA482200Rows13824_13888++screenA482200Rows13888_13952
theorem screenA482200Block13824_13952 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13824 screenA482200Boundary13952 screenA482200Rows13824_13952 :=
  screenA482200Block13824_13888.append screenA482200Block13888_13952

def screenA482200Rows13952_14016 : List CellEndpoint := screenA482200Rows13952_13984++screenA482200Rows13984_14016
theorem screenA482200Block13952_14016 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13952 screenA482200Boundary14016 screenA482200Rows13952_14016 :=
  screenA482200Block13952_13984.append screenA482200Block13984_14016

def screenA482200Rows14016_14080 : List CellEndpoint := screenA482200Rows14016_14048++screenA482200Rows14048_14080
theorem screenA482200Block14016_14080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14016 screenA482200Boundary14080 screenA482200Rows14016_14080 :=
  screenA482200Block14016_14048.append screenA482200Block14048_14080

def screenA482200Rows13952_14080 : List CellEndpoint := screenA482200Rows13952_14016++screenA482200Rows14016_14080
theorem screenA482200Block13952_14080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13952 screenA482200Boundary14080 screenA482200Rows13952_14080 :=
  screenA482200Block13952_14016.append screenA482200Block14016_14080

def screenA482200Rows13824_14080 : List CellEndpoint := screenA482200Rows13824_13952++screenA482200Rows13952_14080
theorem screenA482200Block13824_14080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13824 screenA482200Boundary14080 screenA482200Rows13824_14080 :=
  screenA482200Block13824_13952.append screenA482200Block13952_14080

def screenA482200Rows14080_14144 : List CellEndpoint := screenA482200Rows14080_14112++screenA482200Rows14112_14144
theorem screenA482200Block14080_14144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14080 screenA482200Boundary14144 screenA482200Rows14080_14144 :=
  screenA482200Block14080_14112.append screenA482200Block14112_14144

def screenA482200Rows14144_14208 : List CellEndpoint := screenA482200Rows14144_14176++screenA482200Rows14176_14208
theorem screenA482200Block14144_14208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14144 screenA482200Boundary14208 screenA482200Rows14144_14208 :=
  screenA482200Block14144_14176.append screenA482200Block14176_14208

def screenA482200Rows14080_14208 : List CellEndpoint := screenA482200Rows14080_14144++screenA482200Rows14144_14208
theorem screenA482200Block14080_14208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14080 screenA482200Boundary14208 screenA482200Rows14080_14208 :=
  screenA482200Block14080_14144.append screenA482200Block14144_14208

def screenA482200Rows14208_14272 : List CellEndpoint := screenA482200Rows14208_14240++screenA482200Rows14240_14272
theorem screenA482200Block14208_14272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14208 screenA482200Boundary14272 screenA482200Rows14208_14272 :=
  screenA482200Block14208_14240.append screenA482200Block14240_14272

def screenA482200Rows14272_14336 : List CellEndpoint := screenA482200Rows14272_14304++screenA482200Rows14304_14336
theorem screenA482200Block14272_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14272 screenA482200Boundary14336 screenA482200Rows14272_14336 :=
  screenA482200Block14272_14304.append screenA482200Block14304_14336

def screenA482200Rows14208_14336 : List CellEndpoint := screenA482200Rows14208_14272++screenA482200Rows14272_14336
theorem screenA482200Block14208_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14208 screenA482200Boundary14336 screenA482200Rows14208_14336 :=
  screenA482200Block14208_14272.append screenA482200Block14272_14336

def screenA482200Rows14080_14336 : List CellEndpoint := screenA482200Rows14080_14208++screenA482200Rows14208_14336
theorem screenA482200Block14080_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary14080 screenA482200Boundary14336 screenA482200Rows14080_14336 :=
  screenA482200Block14080_14208.append screenA482200Block14208_14336

def screenA482200Rows13824_14336 : List CellEndpoint := screenA482200Rows13824_14080++screenA482200Rows14080_14336
theorem screenA482200Block13824_14336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary13824 screenA482200Boundary14336 screenA482200Rows13824_14336 :=
  screenA482200Block13824_14080.append screenA482200Block14080_14336

end V8.RealModel.ScreenGrid
